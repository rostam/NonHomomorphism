//! Fast computation of `|G,H|_0` — the minimum number of edges that must be
//! removed from `G` before a homomorphism `G → H` exists.
//!
//! Strategy: for every mapping `f: V(G)→V(H)`, count edges `{u,v} ∈ E(G)` where
//! `{f(u),f(v)} ∉ E(H)`. The minimum over all `f` is `|G,H|_0`.
//!
//! Optimisations:
//!   • Bitmask adjacency (u64) – edge-lookup is a single bit-test.
//!   • Branch-and-bound: maintain a global best; prune when partial cost ≥ best.
//!   • Vertex ordering: process high-degree G-vertices first so conflicts appear early.
//!   • Rayon parallel search over first-level branches.
//!
//! The engine lives here so that the CLI experiments (`src/main.rs`), the table
//! generator (`src/bin/table.rs`) and the GUI (`nonhom_gui`) all share one
//! implementation.

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use rayon::prelude::*;

// ── Graph representation ────────────────────────────────────────────────────
// ── Graph representation ────────────────────────────────────────────────────

#[derive(Clone, Debug)]
pub struct Graph {
    pub n: usize,
    /// adj[u] is a bitmask of neighbours of u
    pub adj: Vec<u64>,
}

impl Graph {
    pub fn new(n: usize) -> Self {
        assert!(n <= 64, "bitmask graph supports at most 64 vertices");
        Graph { n, adj: vec![0u64; n] }
    }

    pub fn add_edge(&mut self, u: usize, v: usize) {
        self.adj[u] |= 1u64 << v;
        self.adj[v] |= 1u64 << u;
    }

    pub fn has_edge(&self, u: usize, v: usize) -> bool {
        self.adj[u] & (1u64 << v) != 0
    }

    pub fn degree(&self, u: usize) -> u32 {
        self.adj[u].count_ones()
    }

    pub fn edge_count(&self) -> usize {
        self.adj.iter().map(|&m| m.count_ones() as usize).sum::<usize>() / 2
    }
}

impl Graph {
    /// Every edge as an ordered pair `(u, v)` with `u < v`.
    pub fn edges(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(self.edge_count());
        for u in 0..self.n {
            let mut mask = self.adj[u] & !((1u64 << u) | ((1u64 << u) - 1));
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                out.push((u, v));
            }
        }
        out
    }

    pub fn remove_edge(&mut self, u: usize, v: usize) {
        self.adj[u] &= !(1u64 << v);
        self.adj[v] &= !(1u64 << u);
    }

    /// Adds the edge if absent, removes it if present. Self-loops are ignored.
    /// Returns true if the edge is present afterwards.
    pub fn toggle_edge(&mut self, u: usize, v: usize) -> bool {
        if u == v {
            return false;
        }
        if self.has_edge(u, v) {
            self.remove_edge(u, v);
            false
        } else {
            self.add_edge(u, v);
            true
        }
    }

    /// Greedy upper bound on the chromatic number, using a largest-degree-first
    /// order. Cheap, and only ever an over-estimate of χ(G).
    pub fn greedy_colouring_bound(&self) -> usize {
        let mut order: Vec<usize> = (0..self.n).collect();
        order.sort_by_key(|&v| std::cmp::Reverse(self.degree(v)));
        let mut colour = vec![usize::MAX; self.n];
        let mut used = 0usize;
        for &u in &order {
            let mut taken = 0u64;
            let mut mask = self.adj[u];
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                if colour[v] != usize::MAX {
                    taken |= 1u64 << colour[v];
                }
            }
            let c = (!taken).trailing_zeros() as usize;
            colour[u] = c;
            used = used.max(c + 1);
        }
        used
    }
}

// ── Graph6 decoding ─────────────────────────────────────────────────────────

/// Decodes a graph in [graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt) —
/// the encoding used by the `.g6` files in `SourceCode/`.
///
/// Only the plain (non-`:`/`;`-prefixed) form is supported, and the graph must
/// fit the 64-vertex bitmask limit.
pub fn from_graph6(line: &str) -> Result<Graph, String> {
    let s = line.trim();
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return Err("empty graph6 string".into());
    }
    if bytes[0] == b':' || bytes[0] == b';' || bytes[0] == b'&' {
        return Err("only plain graph6 is supported (not sparse6/digraph6)".into());
    }
    if let Some(&b) = bytes.iter().find(|&&b| !(63..=126).contains(&b)) {
        return Err(format!("invalid graph6 character: {:?}", b as char));
    }

    // Vertex count: one byte for n < 63, otherwise a 126-prefixed wider form.
    let (n, rest) = if bytes[0] == 126 {
        return Err("graph6 graphs with ≥ 63 vertices exceed the 64-vertex limit".into());
    } else {
        ((bytes[0] - 63) as usize, &bytes[1..])
    };
    if n > 64 {
        return Err(format!("{n} vertices exceeds the 64-vertex bitmask limit"));
    }

    let bits_needed = n * n.saturating_sub(1) / 2;
    let bits_available = rest.len() * 6;
    if bits_available < bits_needed {
        return Err(format!(
            "truncated graph6: need {bits_needed} bits for n={n}, got {bits_available}"
        ));
    }

    let mut g = Graph::new(n);
    // Bits enumerate the upper triangle column by column: (0,1),(0,2),(1,2),(0,3),…
    let mut bit = 0usize;
    for v in 1..n {
        for u in 0..v {
            let byte = rest[bit / 6] - 63;
            if byte & (1 << (5 - (bit % 6))) != 0 {
                g.add_edge(u, v);
            }
            bit += 1;
        }
    }
    Ok(g)
}

// ── Builder helpers ─────────────────────────────────────────────────────────

// ── Builder helpers ─────────────────────────────────────────────────────────

pub fn complete(n: usize) -> Graph {
    let mut g = Graph::new(n);
    for u in 0..n {
        for v in (u + 1)..n {
            g.add_edge(u, v);
        }
    }
    g
}

pub fn cycle(n: usize) -> Graph {
    let mut g = Graph::new(n);
    for i in 0..n {
        g.add_edge(i, (i + 1) % n);
    }
    g
}

pub fn petersen() -> Graph {
    let mut g = Graph::new(10);
    for i in 0..5 {
        g.add_edge(i, (i + 1) % 5);
        g.add_edge(i, i + 5);
        g.add_edge(i + 5, ((i + 2) % 5) + 5);
    }
    g
}

pub fn grid(rows: usize, cols: usize) -> Graph {
    let n = rows * cols;
    let mut g = Graph::new(n);
    for r in 0..rows {
        for c in 0..cols {
            let u = r * cols + c;
            if c + 1 < cols {
                g.add_edge(u, u + 1);
            }
            if r + 1 < rows {
                g.add_edge(u, u + cols);
            }
        }
    }
    g
}

pub fn circulant(n: usize, jumps: &[usize]) -> Graph {
    let mut g = Graph::new(n);
    for u in 0..n {
        for &j in jumps {
            let v = (u + j) % n;
            if v != u {
                g.add_edge(u, v);
            }
        }
    }
    g
}

pub fn bipartite_complete(a: usize, b: usize) -> Graph {
    let n = a + b;
    let mut g = Graph::new(n);
    for u in 0..a {
        for v in a..n {
            g.add_edge(u, v);
        }
    }
    g
}

/// Mycielski lifting: given G on n vertices produces a new graph on 2n+1 vertices.
/// Shadows u' of each u get the same neighbourhood as u in G; a new root connects
/// to every shadow. One application raises the chromatic number by 1 without
/// introducing new triangles.
pub fn mycielski_step(g: &Graph) -> Graph {
    let n = g.n;
    assert!(2 * n + 1 <= 64, "Mycielski graph would exceed 64 vertices");
    let mut h = Graph::new(2 * n + 1);
    for u in 0..n {
        let mut mask = g.adj[u];
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if v > u {
                h.add_edge(u, v);       // copy original edge
            }
            h.add_edge(n + u, v);       // shadow u' → neighbour v
        }
    }
    for i in 0..n {
        h.add_edge(2 * n, n + i);       // root → every shadow
    }
    h
}

/// Mycielski graph M(k): χ = k, triangle-free for k ≥ 2.
/// M(2)=K2, M(3)=C5, M(4)=Grötzsch (11 v), M(5)=23 v.
pub fn mycielski(k: usize) -> Graph {
    assert!(k >= 2);
    let mut g = complete(2);
    for _ in 2..k {
        g = mycielski_step(&g);
    }
    g
}

/// All k-subsets of {0..n-1} encoded as bitmasks.
pub fn k_subsets(n: usize, k: usize) -> Vec<u64> {
    let mut out = Vec::new();
    fn pick(pos: usize, n: usize, rem: usize, cur: u64, out: &mut Vec<u64>) {
        if rem == 0 { out.push(cur); return; }
        if pos + rem > n { return; }
        pick(pos + 1, n, rem - 1, cur | (1u64 << pos), out);
        pick(pos + 1, n, rem, cur, out);
    }
    pick(0, n, k, 0, &mut out);
    out
}

/// Kneser graph K(n,k): vertices = k-subsets of {0..n-1}, edges between disjoint pairs.
/// χ(K(n,k)) = n−2k+2  (Lovász).  K(5,2) = Petersen.
pub fn kneser(n: usize, k: usize) -> Graph {
    let subs = k_subsets(n, k);
    let m = subs.len();
    assert!(m <= 64, "Kneser graph has too many vertices");
    let mut g = Graph::new(m);
    for i in 0..m {
        for j in (i + 1)..m {
            if subs[i] & subs[j] == 0 {
                g.add_edge(i, j);
            }
        }
    }
    g
}

/// Generalized Petersen graph GP(n, k):
/// outer n-cycle, inner n-star with step k, spokes connecting them.
pub fn gen_petersen(n: usize, k: usize) -> Graph {
    assert!(2 * n <= 64);
    let mut g = Graph::new(2 * n);
    for i in 0..n {
        g.add_edge(i, (i + 1) % n);            // outer cycle
        g.add_edge(i, n + i);                  // spoke
        g.add_edge(n + i, n + (i + k) % n);   // inner star
    }
    g
}

/// Icosahedron: 12 vertices, 5-regular, 30 edges.
pub fn icosahedron() -> Graph {
    let mut g = Graph::new(12);
    let edges: &[(usize, usize)] = &[
        (0,1),(0,2),(0,3),(0,4),(0,5),
        (1,2),(2,3),(3,4),(4,5),(5,1),
        (1,6),(2,6),(2,7),(3,7),(3,8),(4,8),(4,9),(5,9),(5,10),(1,10),
        (6,7),(7,8),(8,9),(9,10),(10,6),
        (6,11),(7,11),(8,11),(9,11),(10,11),
    ];
    for &(u, v) in edges { g.add_edge(u, v); }
    g
}

/// Dodecahedron: 20 vertices, 3-regular, 30 edges.
pub fn dodecahedron() -> Graph {
    let mut g = Graph::new(20);
    let edges: &[(usize, usize)] = &[
        (0,1),(0,4),(0,5),
        (1,2),(1,6),
        (2,3),(2,7),
        (3,4),(3,8),
        (4,9),
        (5,10),(5,14),
        (6,10),(6,11),
        (7,11),(7,12),
        (8,12),(8,13),
        (9,13),(9,14),
        (10,15),(11,16),(12,17),(13,18),(14,19),
        (15,16),(15,19),
        (16,17),(17,18),(18,19),
    ];
    for &(u, v) in edges { g.add_edge(u, v); }
    g
}

/// Heawood graph: 14 vertices, 3-regular, bipartite, girth 6 — the (3,6)-cage.
/// Built from a 14-cycle plus 7 chords given by LCF [5,−5]^7.
pub fn heawood() -> Graph {
    let mut g = Graph::new(14);
    for i in 0..14 { g.add_edge(i, (i + 1) % 14); }
    for &(u, v) in &[(0,5),(1,10),(2,7),(3,12),(4,9),(6,11),(8,13)] {
        g.add_edge(u, v);
    }
    g
}

/// Paley graph P(13): 13 vertices, 6-regular, self-complementary, strongly regular (13,6,2,3).
/// {i,j} is an edge iff j−i is a quadratic residue mod 13.
pub fn paley_13() -> Graph {
    let qr: [bool; 13] = {
        let mut a = [false; 13];
        for x in 1usize..13 { a[(x * x) % 13] = true; }
        a
    };
    let mut g = Graph::new(13);
    for i in 0..13usize {
        for j in (i + 1)..13 {
            if qr[(j + 13 - i) % 13] { g.add_edge(i, j); }
        }
    }
    g
}

/// Petersen graph + four extra edges: {0,2},{1,3},{2,4},{0,3}.
/// The outer-pentagon subgraph becomes K5 − {1,4}, which has χ = 4,
/// so the whole graph is no longer 3-colourable.
pub fn petersen_plus_four_edges() -> Graph {
    let mut g = petersen();
    for (u, v) in [(0,2),(1,3),(2,4),(0,3)] {
        assert!(!g.has_edge(u, v));
        g.add_edge(u, v);
    }
    g
}

/// Petersen graph + three extra edges: {0,2}, {1,3}, {2,4} — the three
/// consecutive skip-1 non-edges on the outer pentagon.
pub fn petersen_plus_three_edges() -> Graph {
    let mut g = petersen();
    assert!(!g.has_edge(0, 2));
    assert!(!g.has_edge(1, 3));
    assert!(!g.has_edge(2, 4));
    g.add_edge(0, 2);
    g.add_edge(1, 3);
    g.add_edge(2, 4);
    g
}

/// Petersen graph + two extra edges.
/// We add {0,2} and {1,3}: both are skip-1 non-edges on the outer pentagon,
/// symmetric to each other under the outer-pentagon automorphism (rotation by 1).
pub fn petersen_plus_two_edges() -> Graph {
    let mut g = petersen();
    assert!(!g.has_edge(0, 2));
    assert!(!g.has_edge(1, 3));
    g.add_edge(0, 2);
    g.add_edge(1, 3);
    g
}

/// Petersen graph + one extra edge between two non-adjacent vertices.
/// All non-edges are automorphically equivalent (S5 acts transitively on them),
/// so any choice gives an isomorphic graph. Here we add edge 0–2 (vertices 0
/// and 2 are both on the outer pentagon but not adjacent; each has exactly one
/// common neighbour with the other, confirming they are genuinely non-adjacent).
pub fn petersen_plus_one_edge() -> Graph {
    let mut g = petersen();
    // Verify 0 and 2 are not adjacent before adding the edge
    assert!(!g.has_edge(0, 2), "0-2 is already an edge");
    g.add_edge(0, 2);
    g
}

/// Octahedron = K_{2,2,2}: 6 vertices, 4-regular, 12 edges, χ = 3.
pub fn octahedron() -> Graph {
    let mut g = Graph::new(6);
    for u in 0..6usize {
        for v in (u + 1)..6 {
            if u / 2 != v / 2 { g.add_edge(u, v); }
        }
    }
    g
}

/// Möbius–Kantor graph GP(8,3): 16 vertices, 3-regular, bipartite, girth 6.
pub fn mobius_kantor() -> Graph { gen_petersen(8, 3) }

/// Pappus graph: 18 vertices, 3-regular, bipartite, girth 6.
/// LCF notation [5,7,−7,7,−7,−5]^3.
pub fn pappus() -> Graph {
    let n = 18usize;
    let lcf = [5i64, 7, -7, 7, -7, -5];
    let mut g = Graph::new(n);
    for i in 0..n { g.add_edge(i, (i + 1) % n); }
    for i in 0..n {
        let offset = lcf[i % lcf.len()];
        let j = ((i as i64 + offset).rem_euclid(n as i64)) as usize;
        if j > i { g.add_edge(i, j); }
    }
    g
}

// ── Progress / cancellation handle ──────────────────────────────────────────

/// Shared, thread-safe view of a running search.
///
/// A caller on another thread can poll [`Progress::best`] and [`Progress::nodes`]
/// while the search runs, and stop it early with [`Progress::cancel`]. Cancelling
/// leaves the best solution found so far intact — it is an upper bound on
/// `|G,H|_0`, not necessarily the exact value.
#[derive(Debug)]
pub struct Progress {
    best: AtomicU32,
    nodes: AtomicU64,
    cancelled: AtomicBool,
    finished: AtomicBool,
    best_map: Mutex<(u32, Vec<usize>)>,
}

impl Default for Progress {
    fn default() -> Self {
        Self::new()
    }
}

impl Progress {
    pub fn new() -> Self {
        Progress {
            best: AtomicU32::new(u32::MAX),
            nodes: AtomicU64::new(0),
            cancelled: AtomicBool::new(false),
            finished: AtomicBool::new(false),
            best_map: Mutex::new((u32::MAX, Vec::new())),
        }
    }

    /// Best cost found so far, or `None` before the first complete mapping.
    pub fn best(&self) -> Option<u32> {
        match self.best.load(Ordering::Relaxed) {
            u32::MAX => None,
            v => Some(v),
        }
    }

    /// Search-tree nodes visited (updated in batches, so slightly behind).
    pub fn nodes(&self) -> u64 {
        self.nodes.load(Ordering::Relaxed)
    }

    /// Asks the search to stop as soon as it notices.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Relaxed)
    }

    /// True once the search has run to completion (or given up on cancellation).
    pub fn is_finished(&self) -> bool {
        self.finished.load(Ordering::Relaxed)
    }
}

/// The outcome of a search.
#[derive(Clone, Debug)]
pub struct Solution {
    /// `|G,H|_0` — or, if `exact` is false, the best upper bound reached.
    pub value: u32,
    /// `mapping[u]` is the H-vertex that G-vertex `u` is sent to.
    pub mapping: Vec<usize>,
    /// G-edges whose endpoints land on a non-edge of H — the edges to remove.
    pub broken: Vec<(usize, usize)>,
    /// False when the search was cancelled before exhausting the tree.
    pub exact: bool,
}

impl Solution {
    /// A homomorphism `G → H` exists exactly when no edge has to be removed.
    pub fn is_homomorphism(&self) -> bool {
        self.exact && self.value == 0
    }
}

/// The G-edges broken by `mapping` — those sent to a non-edge of H.
pub fn broken_edges(g: &Graph, h: &Graph, mapping: &[usize]) -> Vec<(usize, usize)> {
    g.edges()
        .into_iter()
        .filter(|&(u, v)| !h.has_edge(mapping[u], mapping[v]))
        .collect()
}

// ── Core branch-and-bound ────────────────────────────────────────────────────

/// Per-thread bookkeeping, kept off the shared atomics so the hot loop stays cheap.
struct Local {
    nodes: u64,
    stop: bool,
}

const POLL_MASK: u64 = 0xFFF; // sync with the shared atomics every 4096 nodes

struct Problem<'a> {
    g: &'a Graph,
    h: &'a Graph,
    g_order: Vec<usize>,
    prog: &'a Progress,
}

impl<'a> Problem<'a> {
    fn new(g: &'a Graph, h: &'a Graph, prog: &'a Progress) -> Self {
        let mut order: Vec<usize> = (0..g.n).collect();
        order.sort_by_key(|&v| std::cmp::Reverse(g.degree(v)));
        Problem { g, h, g_order: order, prog }
    }

    fn record(&self, mapping: &[usize], cost: u32) {
        let prev = self.prog.best.fetch_min(cost, Ordering::Relaxed);
        if cost < prev {
            let mut slot = self.prog.best_map.lock().unwrap();
            if cost < slot.0 {
                slot.0 = cost;
                slot.1.clear();
                slot.1.extend_from_slice(mapping);
            }
        }
    }

    fn search(&self, mapping: &mut Vec<usize>, cost: u32, depth: usize, local: &mut Local) {
        if local.stop {
            return;
        }
        local.nodes += 1;
        if local.nodes & POLL_MASK == 0 {
            self.prog.nodes.fetch_add(POLL_MASK + 1, Ordering::Relaxed);
            if self.prog.cancelled.load(Ordering::Relaxed) {
                local.stop = true;
                return;
            }
        }

        if depth == self.g.n {
            self.record(mapping, cost);
            return;
        }

        let u = self.g_order[depth];

        for hv in 0..self.h.n {
            // Count conflicts introduced by assigning u → hv
            let mut delta = 0u32;
            let mut nb_mask = self.g.adj[u];
            while nb_mask != 0 {
                let nb = nb_mask.trailing_zeros() as usize;
                nb_mask &= nb_mask - 1;
                let nb_img = mapping[nb];
                if nb_img != usize::MAX && !self.h.has_edge(hv, nb_img) {
                    delta += 1;
                }
            }

            let new_cost = cost + delta;
            if new_cost >= self.prog.best.load(Ordering::Relaxed) {
                continue;
            }

            mapping[u] = hv;
            self.search(mapping, new_cost, depth + 1, local);
            mapping[u] = usize::MAX;
            if local.stop {
                return;
            }
        }
    }
}

/// Computes `|G,H|_0`, reporting into (and watching for cancellation on) `prog`.
///
/// Safe to call from a worker thread while the UI polls `prog`.
pub fn solve(g: &Graph, h: &Graph, prog: &Progress) -> Solution {
    if h.n == 0 && g.n > 0 {
        // Degenerate: there is no function V(G)→V(H) at all. Report every edge
        // as broken rather than pretending a homomorphism exists.
        prog.best.store(g.edge_count() as u32, Ordering::Relaxed);
        prog.finished.store(true, Ordering::Relaxed);
        return Solution {
            value: g.edge_count() as u32,
            mapping: Vec::new(),
            broken: g.edges(),
            exact: true,
        };
    }
    if g.n == 0 || g.edge_count() == 0 {
        prog.best.store(0, Ordering::Relaxed);
        prog.finished.store(true, Ordering::Relaxed);
        return Solution {
            value: 0,
            mapping: vec![0; g.n],
            broken: Vec::new(),
            exact: true,
        };
    }

    // Every mapping breaks at most all of E(G), so this bound is always valid.
    prog.best.store(g.edge_count() as u32 + 1, Ordering::Relaxed);
    {
        let mut slot = prog.best_map.lock().unwrap();
        slot.0 = u32::MAX;
        slot.1.clear();
    }

    let prob = Problem::new(g, h, prog);
    let u0 = prob.g_order[0];

    // Parallelise over H-images of the first G-vertex.
    (0..h.n).into_par_iter().for_each(|hv| {
        let mut mapping = vec![usize::MAX; g.n];
        let mut local = Local { nodes: 0, stop: false };
        mapping[u0] = hv;
        prob.search(&mut mapping, 0, 1, &mut local);
        prog.nodes.fetch_add(local.nodes & POLL_MASK, Ordering::Relaxed);
    });

    let exact = !prog.is_cancelled();
    prog.finished.store(true, Ordering::Relaxed);

    let (cost, mapping) = {
        let slot = prog.best_map.lock().unwrap();
        (slot.0, slot.1.clone())
    };

    if mapping.is_empty() {
        // Cancelled before any complete mapping was found.
        return Solution {
            value: g.edge_count() as u32,
            mapping: vec![0; g.n],
            broken: Vec::new(),
            exact: false,
        };
    }

    let broken = broken_edges(g, h, &mapping);
    Solution { value: cost, mapping, broken, exact }
}

/// Computes `|G,H|_0`. Convenience wrapper around [`solve`] for batch/CLI use.
pub fn nonhom_param(g: &Graph, h: &Graph) -> u32 {
    solve(g, h, &Progress::new()).value
}

/// [`solve`] on a background thread: returns the shared progress handle plus a
/// join handle for the finished [`Solution`].
pub fn solve_in_background(
    g: Graph,
    h: Graph,
) -> (Arc<Progress>, std::thread::JoinHandle<Solution>) {
    let prog = Arc::new(Progress::new());
    let worker = Arc::clone(&prog);
    let handle = std::thread::spawn(move || solve(&g, &h, &worker));
    (prog, handle)
}
// ── Named graph catalogue ───────────────────────────────────────────────────

/// An edgeless graph on `n` vertices.
pub fn edgeless(n: usize) -> Graph {
    Graph::new(n)
}

/// A tunable parameter of a graph family (e.g. the `n` of `C_n`).
#[derive(Clone, Copy, Debug)]
pub struct ParamSpec {
    pub name: &'static str,
    pub min: usize,
    pub max: usize,
    pub default: usize,
}

/// How a family is best drawn. Purely presentational — consumed by the GUI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutKind {
    /// All vertices evenly spaced on one circle.
    Circle,
    /// Concentric rings: the first `outer` vertices outside, the rest inside.
    TwoRing { outer: usize },
    Grid { cols: usize },
    /// Two facing columns, the first `a` vertices on the left.
    Bipartite { a: usize },
    /// Force-directed relaxation, seeded on a circle.
    Spring,
}

/// A named family of graphs, with the parameters needed to instantiate it.
pub struct Family {
    /// Human-readable name for a picker, e.g. `"Kneser K(n,k)"`.
    pub name: &'static str,
    /// Short label template; `{0}`, `{1}` are replaced by the parameters.
    pub short: &'static str,
    /// One-line description shown as a tooltip.
    pub note: &'static str,
    pub params: &'static [ParamSpec],
    build: fn(&[usize]) -> Result<Graph, String>,
    layout: fn(&[usize]) -> LayoutKind,
}

impl Family {
    /// The default parameter vector for this family.
    pub fn defaults(&self) -> Vec<usize> {
        self.params.iter().map(|p| p.default).collect()
    }

    /// Instantiates the family, or explains why the parameters are unusable.
    pub fn build(&self, params: &[usize]) -> Result<Graph, String> {
        if params.len() != self.params.len() {
            return Err(format!(
                "{} takes {} parameter(s), got {}",
                self.name,
                self.params.len(),
                params.len()
            ));
        }
        (self.build)(params)
    }

    pub fn layout(&self, params: &[usize]) -> LayoutKind {
        (self.layout)(params)
    }

    /// `short` with `{i}` placeholders filled in, e.g. `GP(7,2)`.
    pub fn label(&self, params: &[usize]) -> String {
        let mut out = self.short.to_string();
        for (i, v) in params.iter().enumerate() {
            out = out.replace(&format!("{{{i}}}"), &v.to_string());
        }
        out
    }
}

/// Rejects sizes the 64-vertex bitmask cannot hold.
fn fits(n: usize, what: &str) -> Result<(), String> {
    if n > 64 {
        Err(format!("{what} would need {n} vertices; the bitmask limit is 64"))
    } else {
        Ok(())
    }
}

const P_N: ParamSpec = ParamSpec { name: "n", min: 1, max: 64, default: 5 };

/// Every graph family the GUI and the batch tools can construct.
pub fn catalog() -> &'static [Family] {
    static CATALOG: OnceLock<Vec<Family>> = OnceLock::new();
    CATALOG.get_or_init(|| {
        vec![
        Family {
            name: "Complete K_n",
            short: "K{0}",
            note: "Every pair adjacent; χ = n. |G,K_n|_0 = 0 iff G is n-colourable.",
            params: &[P_N],
            build: |p| {
                fits(p[0], "K_n")?;
                Ok(complete(p[0]))
            },
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Cycle C_n",
            short: "C{0}",
            note: "Odd cycles are the classic non-bipartite obstruction: |C_odd, K2|_0 = 1.",
            params: &[ParamSpec { name: "n", min: 3, max: 64, default: 5 }],
            build: |p| {
                fits(p[0], "C_n")?;
                Ok(cycle(p[0]))
            },
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Edgeless E_n",
            short: "E{0}",
            note: "No edges at all — maps to anything, so |E_n,H|_0 = 0.",
            params: &[P_N],
            build: |p| {
                fits(p[0], "E_n")?;
                Ok(edgeless(p[0]))
            },
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Petersen",
            short: "Petersen",
            note: "10 vertices, 3-regular, girth 5, χ = 3. The project's running example.",
            params: &[],
            build: |_| Ok(petersen()),
            layout: |_| LayoutKind::TwoRing { outer: 5 },
        },
        Family {
            name: "Petersen + k edges",
            short: "Petersen+{0}",
            note: "Adds up to 4 outer-pentagon chords; at k = 4 the graph stops being 3-colourable.",
            params: &[ParamSpec { name: "k", min: 0, max: 4, default: 1 }],
            build: |p| {
                Ok(match p[0] {
                    0 => petersen(),
                    1 => petersen_plus_one_edge(),
                    2 => petersen_plus_two_edges(),
                    3 => petersen_plus_three_edges(),
                    _ => petersen_plus_four_edges(),
                })
            },
            layout: |_| LayoutKind::TwoRing { outer: 5 },
        },
        Family {
            name: "Generalized Petersen GP(n,k)",
            short: "GP({0},{1})",
            note: "Outer n-cycle, inner n-star of step k, joined by spokes. GP(5,2) = Petersen.",
            params: &[
                ParamSpec { name: "n", min: 3, max: 32, default: 7 },
                ParamSpec { name: "k", min: 1, max: 15, default: 2 },
            ],
            build: |p| {
                let (n, k) = (p[0], p[1]);
                fits(2 * n, "GP(n,k)")?;
                if k == 0 || 2 * k >= 2 * n {
                    return Err("GP(n,k) needs 1 ≤ k < n".into());
                }
                if 2 * k == n {
                    return Err(format!(
                        "GP({n},{k}) is degenerate: the inner step k = n/2 doubles every edge"
                    ));
                }
                if k >= n {
                    return Err("GP(n,k) needs k < n".into());
                }
                Ok(gen_petersen(n, k))
            },
            layout: |p| LayoutKind::TwoRing { outer: p[0] },
        },
        Family {
            name: "Grid P_r × P_c",
            short: "Grid{0}x{1}",
            note: "Bipartite, so |Grid,K2|_0 = 0 for every size.",
            params: &[
                ParamSpec { name: "rows", min: 1, max: 32, default: 3 },
                ParamSpec { name: "cols", min: 1, max: 32, default: 4 },
            ],
            build: |p| {
                fits(p[0] * p[1], "the grid")?;
                Ok(grid(p[0], p[1]))
            },
            layout: |p| LayoutKind::Grid { cols: p[1] },
        },
        Family {
            name: "Complete bipartite K_{a,b}",
            short: "K({0},{1})",
            note: "Bipartite; χ = 2 whenever both sides are non-empty.",
            params: &[
                ParamSpec { name: "a", min: 1, max: 32, default: 3 },
                ParamSpec { name: "b", min: 1, max: 32, default: 3 },
            ],
            build: |p| {
                fits(p[0] + p[1], "K_{a,b}")?;
                Ok(bipartite_complete(p[0], p[1]))
            },
            layout: |p| LayoutKind::Bipartite { a: p[0] },
        },
        Family {
            name: "Circulant C_n(j₁,j₂)",
            short: "Circ{0}({1},{2})",
            note: "Vertex i joined to i ± jᵤ mod n. Set a jump to 0 to disable it.",
            params: &[
                ParamSpec { name: "n", min: 3, max: 64, default: 9 },
                ParamSpec { name: "j1", min: 0, max: 32, default: 1 },
                ParamSpec { name: "j2", min: 0, max: 32, default: 3 },
            ],
            build: |p| {
                fits(p[0], "the circulant")?;
                let jumps: Vec<usize> = p[1..].iter().copied().filter(|&j| j != 0).collect();
                if jumps.is_empty() {
                    return Err("at least one non-zero jump is needed".into());
                }
                Ok(circulant(p[0], &jumps))
            },
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Mycielski M(k)",
            short: "M{0}",
            note: "χ = k but triangle-free for k ≥ 2. M(4) is the Grötzsch graph (11 vertices).",
            params: &[ParamSpec { name: "k", min: 2, max: 6, default: 4 }],
            build: |p| {
                let k = p[0];
                if k < 2 {
                    return Err("Mycielski needs k ≥ 2".into());
                }
                // |V(M(k))| = 2·|V(M(k-1))| + 1, starting from |V(M(2))| = 2.
                let mut n = 2usize;
                for _ in 2..k {
                    n = 2 * n + 1;
                    fits(n, "M(k)")?;
                }
                Ok(mycielski(k))
            },
            layout: |_| LayoutKind::Spring,
        },
        Family {
            name: "Kneser K(n,k)",
            short: "Kneser({0},{1})",
            note: "k-subsets of [n], adjacent when disjoint. χ = n−2k+2 (Lovász); K(5,2) = Petersen.",
            params: &[
                ParamSpec { name: "n", min: 1, max: 20, default: 5 },
                ParamSpec { name: "k", min: 1, max: 9, default: 2 },
            ],
            build: |p| {
                let (n, k) = (p[0], p[1]);
                if k > n {
                    return Err("Kneser K(n,k) needs k ≤ n".into());
                }
                // C(n,k) vertices — compute without overflowing.
                let mut c: u128 = 1;
                for i in 0..k as u128 {
                    c = c * (n as u128 - i) / (i + 1);
                    if c > 64 {
                        return Err(format!("K({n},{k}) has C({n},{k}) > 64 vertices"));
                    }
                }
                fits(c as usize, "the Kneser graph")?;
                Ok(kneser(n, k))
            },
            layout: |_| LayoutKind::Spring,
        },
        Family {
            name: "Octahedron K_{2,2,2}",
            short: "Octahedron",
            note: "6 vertices, 4-regular, χ = 3.",
            params: &[],
            build: |_| Ok(octahedron()),
            layout: |_| LayoutKind::Spring,
        },
        Family {
            name: "Icosahedron",
            short: "Icosahedron",
            note: "12 vertices, 5-regular, 30 edges, χ = 4.",
            params: &[],
            build: |_| Ok(icosahedron()),
            layout: |_| LayoutKind::Spring,
        },
        Family {
            name: "Dodecahedron",
            short: "Dodecahedron",
            note: "20 vertices, 3-regular, 30 edges, χ = 3.",
            params: &[],
            build: |_| Ok(dodecahedron()),
            layout: |_| LayoutKind::Spring,
        },
        Family {
            name: "Heawood",
            short: "Heawood",
            note: "14 vertices, 3-regular, bipartite, girth 6 — the (3,6)-cage.",
            params: &[],
            build: |_| Ok(heawood()),
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Möbius–Kantor GP(8,3)",
            short: "MobiusKantor",
            note: "16 vertices, 3-regular, bipartite, girth 6.",
            params: &[],
            build: |_| Ok(mobius_kantor()),
            layout: |_| LayoutKind::TwoRing { outer: 8 },
        },
        Family {
            name: "Pappus",
            short: "Pappus",
            note: "18 vertices, 3-regular, bipartite, girth 6. LCF [5,7,−7,7,−7,−5]³.",
            params: &[],
            build: |_| Ok(pappus()),
            layout: |_| LayoutKind::Circle,
        },
        Family {
            name: "Paley P(13)",
            short: "Paley13",
            note: "13 vertices, 6-regular, self-complementary, strongly regular (13,6,2,3).",
            params: &[],
            build: |_| Ok(paley_13()),
            layout: |_| LayoutKind::Circle,
            },
        ]
    })
}

/// Looks a family up by its picker name.
pub fn family_by_name(name: &str) -> Option<&'static Family> {
    catalog().iter().find(|f| f.name == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── Graph primitive tests ────────────────────────────────────────────────

    #[test]
    fn graph_empty_has_no_edges() {
        let g = Graph::new(5);
        assert_eq!(g.edge_count(), 0);
        for u in 0..5 {
            assert_eq!(g.degree(u), 0);
            for v in 0..5 {
                assert!(!g.has_edge(u, v));
            }
        }
    }

    #[test]
    fn graph_add_edge_is_symmetric() {
        let mut g = Graph::new(4);
        g.add_edge(0, 3);
        assert!(g.has_edge(0, 3));
        assert!(g.has_edge(3, 0));
        assert!(!g.has_edge(0, 1));
    }

    #[test]
    fn graph_edge_count_and_degree() {
        let g = complete(4);
        assert_eq!(g.edge_count(), 6);
        for u in 0..4 {
            assert_eq!(g.degree(u), 3);
        }
    }

    #[test]
    fn graph_add_edge_idempotent() {
        let mut g = Graph::new(3);
        g.add_edge(0, 1);
        g.add_edge(0, 1);
        assert_eq!(g.edge_count(), 1);
    }

    // ── Builder tests ────────────────────────────────────────────────────────

    #[test]
    fn complete_graph_structure() {
        for n in 1..=6 {
            let g = complete(n);
            assert_eq!(g.n, n);
            assert_eq!(g.edge_count(), n * (n - 1) / 2);
            for u in 0..n {
                assert_eq!(g.degree(u) as usize, n - 1);
                for v in 0..n {
                    if u != v {
                        assert!(g.has_edge(u, v));
                    } else {
                        assert!(!g.has_edge(u, v));
                    }
                }
            }
        }
    }

    #[test]
    fn cycle_graph_structure() {
        for n in 3..=8 {
            let g = cycle(n);
            assert_eq!(g.n, n);
            assert_eq!(g.edge_count(), n);
            for u in 0..n {
                assert_eq!(g.degree(u), 2);
                assert!(g.has_edge(u, (u + 1) % n));
            }
        }
    }

    #[test]
    fn petersen_graph_structure() {
        let g = petersen();
        assert_eq!(g.n, 10);
        assert_eq!(g.edge_count(), 15);
        for u in 0..10 {
            assert_eq!(g.degree(u), 3);
        }
    }

    #[test]
    fn grid_structure() {
        let g = grid(3, 4);
        assert_eq!(g.n, 12);
        // 3 rows × 3 horizontal + 2 col-gaps × 4 vertical = 9 + 8
        assert_eq!(g.edge_count(), 17);
    }

    #[test]
    fn bipartite_complete_structure() {
        let g = bipartite_complete(3, 4);
        assert_eq!(g.n, 7);
        assert_eq!(g.edge_count(), 12);
        for u in 0..3 {
            for v in 0..3 {
                if u != v { assert!(!g.has_edge(u, v)); }
            }
        }
        for u in 3..7 {
            for v in 3..7 {
                if u != v { assert!(!g.has_edge(u, v)); }
            }
        }
        for u in 0..3 {
            for v in 3..7 {
                assert!(g.has_edge(u, v));
            }
        }
    }

    #[test]
    fn circulant_structure() {
        let g = circulant(6, &[1, 2]);
        assert_eq!(g.n, 6);
        for u in 0..6 {
            assert_eq!(g.degree(u), 4);
        }
    }

    // ── nonhom_param: known values ───────────────────────────────────────────

    #[test]
    fn same_graph_target_is_zero() {
        let k4 = complete(4);
        assert_eq!(nonhom_param(&k4, &k4), 0);
    }

    #[test]
    fn k1_target_removes_all_edges() {
        let k3 = complete(3);
        let k1 = complete(1);
        assert_eq!(nonhom_param(&k3, &k1), 3);
    }

    #[test]
    fn edgeless_source_is_zero() {
        let empty = Graph::new(4);
        assert_eq!(nonhom_param(&empty, &complete(3)), 0);
    }

    #[test]
    fn single_edge_to_k1_is_one() {
        assert_eq!(nonhom_param(&complete(2), &complete(1)), 1);
    }

    #[test]
    fn single_edge_to_k2_is_zero() {
        assert_eq!(nonhom_param(&complete(2), &complete(2)), 0);
    }

    #[test]
    fn c5_to_k2_is_one() {
        assert_eq!(nonhom_param(&cycle(5), &complete(2)), 1);
    }

    #[test]
    fn c7_to_k2_is_one() {
        assert_eq!(nonhom_param(&cycle(7), &complete(2)), 1);
    }

    #[test]
    fn even_cycles_to_k2_are_zero() {
        for n in [4, 6, 8, 10] {
            assert_eq!(nonhom_param(&cycle(n), &complete(2)), 0,
                "C{n} → K2 should be 0");
        }
    }

    #[test]
    fn petersen_to_k3_is_zero() {
        assert_eq!(nonhom_param(&petersen(), &complete(3)), 0);
    }

    #[test]
    fn petersen_to_k4_is_zero() {
        assert_eq!(nonhom_param(&petersen(), &complete(4)), 0);
    }

    #[test]
    fn petersen_to_k2_is_three() {
        assert_eq!(nonhom_param(&petersen(), &complete(2)), 3);
    }

    #[test]
    fn petersen_to_c5_is_two() {
        assert_eq!(nonhom_param(&petersen(), &cycle(5)), 2);
    }

    #[test]
    fn k4_to_k3_is_one() {
        assert_eq!(nonhom_param(&complete(4), &complete(3)), 1);
    }

    #[test]
    fn k5_to_k3_is_two() {
        assert_eq!(nonhom_param(&complete(5), &complete(3)), 2);
    }

    #[test]
    fn k5_to_k4_is_one() {
        assert_eq!(nonhom_param(&complete(5), &complete(4)), 1);
    }

    #[test]
    fn kn_to_k3_sequence() {
        let expected = [(4, 1u32), (5, 2), (6, 3), (7, 5), (8, 7), (9, 9), (10, 12)];
        for (n, exp) in expected {
            assert_eq!(nonhom_param(&complete(n), &complete(3)), exp,
                "|K{n},K3|_0 should be {exp}");
        }
    }

    #[test]
    fn cycles_to_k3_are_zero() {
        for n in [3, 5, 7, 9, 12, 15, 20] {
            assert_eq!(nonhom_param(&cycle(n), &complete(3)), 0,
                "C{n} → K3 should be 0");
        }
    }

    #[test]
    fn bipartite_complete_to_k2_is_zero() {
        for (a, b) in [(2, 3), (3, 4), (4, 5), (5, 6)] {
            assert_eq!(nonhom_param(&bipartite_complete(a, b), &complete(2)), 0,
                "K_{{{a},{b}}} → K2 should be 0");
        }
    }

    #[test]
    fn grids_to_k3_are_zero() {
        for r in [2, 3, 4, 5] {
            assert_eq!(nonhom_param(&grid(r, r), &complete(3)), 0,
                "Grid({r}×{r}) → K3 should be 0");
        }
    }

    #[test]
    fn petersen_to_kn_sequence() {
        assert_eq!(nonhom_param(&petersen(), &complete(2)), 3);
        assert_eq!(nonhom_param(&petersen(), &complete(3)), 0);
        assert_eq!(nonhom_param(&petersen(), &complete(4)), 0);
        assert_eq!(nonhom_param(&petersen(), &complete(5)), 0);
    }

    // ── Uncommon graph builder tests ─────────────────────────────────────────

    #[test]
    fn mycielski_m3_is_c5() {
        let m3 = mycielski(3);
        assert_eq!(m3.n, 5);
        assert_eq!(m3.edge_count(), 5);
        for u in 0..5 { assert_eq!(m3.degree(u), 2); }
    }

    #[test]
    fn mycielski_m4_grotzsch() {
        let m4 = mycielski(4);
        assert_eq!(m4.n, 11);
        assert_eq!(m4.edge_count(), 20);
    }

    #[test]
    fn mycielski_m5_structure() {
        let m5 = mycielski(5);
        assert_eq!(m5.n, 23);
        assert_eq!(m5.edge_count(), 71);
    }

    #[test]
    fn kneser_52_is_petersen() {
        let kn = kneser(5, 2);
        assert_eq!(kn.n, 10);
        assert_eq!(kn.edge_count(), 15);
        for u in 0..10 { assert_eq!(kn.degree(u), 3); }
    }

    #[test]
    fn kneser_62_structure() {
        let kn = kneser(6, 2);
        assert_eq!(kn.n, 15);
        assert_eq!(kn.edge_count(), 45); // each of 15 verts has degree 6 → 15*6/2
        for u in 0..15 { assert_eq!(kn.degree(u), 6); }
    }

    #[test]
    fn kneser_72_structure() {
        let kn = kneser(7, 2);
        assert_eq!(kn.n, 21);
        assert_eq!(kn.edge_count(), 105); // degree 10 each
        for u in 0..21 { assert_eq!(kn.degree(u), 10); }
    }

    #[test]
    fn gen_petersen_52_is_petersen() {
        let gp = gen_petersen(5, 2);
        assert_eq!(gp.n, 10);
        assert_eq!(gp.edge_count(), 15);
        for u in 0..10 { assert_eq!(gp.degree(u), 3); }
    }

    #[test]
    fn gen_petersen_structure() {
        // GP(n,k) always has 2n vertices, 3n edges, is 3-regular
        for (n, k) in [(6, 2), (8, 3), (10, 3), (12, 4)] {
            let g = gen_petersen(n, k);
            assert_eq!(g.n, 2 * n, "GP({n},{k}) vertex count");
            assert_eq!(g.edge_count(), 3 * n, "GP({n},{k}) edge count");
            for u in 0..2 * n { assert_eq!(g.degree(u), 3); }
        }
    }

    #[test]
    fn icosahedron_structure() {
        let g = icosahedron();
        assert_eq!(g.n, 12);
        assert_eq!(g.edge_count(), 30);
        for u in 0..12 { assert_eq!(g.degree(u), 5); }
    }

    #[test]
    fn dodecahedron_structure() {
        let g = dodecahedron();
        assert_eq!(g.n, 20);
        assert_eq!(g.edge_count(), 30);
        for u in 0..20 { assert_eq!(g.degree(u), 3); }
    }

    #[test]
    fn heawood_structure() {
        let g = heawood();
        assert_eq!(g.n, 14);
        assert_eq!(g.edge_count(), 21);
        for u in 0..14 { assert_eq!(g.degree(u), 3); }
    }

    #[test]
    fn paley_13_structure() {
        let g = paley_13();
        assert_eq!(g.n, 13);
        assert_eq!(g.edge_count(), 39); // 13 verts × 6-regular / 2
        for u in 0..13 { assert_eq!(g.degree(u), 6); }
    }

    #[test]
    fn octahedron_structure() {
        let g = octahedron();
        assert_eq!(g.n, 6);
        assert_eq!(g.edge_count(), 12);
        for u in 0..6 { assert_eq!(g.degree(u), 4); }
    }

    // ── nonhom_param for uncommon graphs — known / derivable values ──────────

    #[test]
    fn mycielski_chromatic_homomorphism() {
        // M(k) is k-chromatic, so M(k)→K_k has a homomorphism (= 0)
        // and M(k)→K_{k-1} does not (> 0)
        let m3 = mycielski(3); // χ=3
        assert_eq!(nonhom_param(&m3, &complete(3)), 0);
        assert_eq!(nonhom_param(&m3, &complete(2)), 1); // C5→K2 = 1
        let m4 = mycielski(4); // χ=4
        assert_eq!(nonhom_param(&m4, &complete(4)), 0);
        assert!(nonhom_param(&m4, &complete(3)) > 0); // 4-chromatic → not 3-colourable
    }

    #[test]
    fn kneser_chromatic_homomorphism() {
        // χ(K(n,2)) = n-2, so K(n,2)→K_{n-2} exists, K(n,2)→K_{n-3} does not
        let kn52 = kneser(5, 2); // χ=3
        assert_eq!(nonhom_param(&kn52, &complete(3)), 0);
        assert!(nonhom_param(&kn52, &complete(2)) > 0);

        let kn62 = kneser(6, 2); // χ=4
        assert_eq!(nonhom_param(&kn62, &complete(4)), 0);
        assert!(nonhom_param(&kn62, &complete(3)) > 0);
    }

    #[test]
    fn heawood_is_bipartite() {
        // Heawood is bipartite ⇒ |Heawood, K2|_0 = 0
        assert_eq!(nonhom_param(&heawood(), &complete(2)), 0);
        assert_eq!(nonhom_param(&heawood(), &complete(3)), 0);
    }

    #[test]
    fn mobius_kantor_is_bipartite() {
        assert_eq!(nonhom_param(&mobius_kantor(), &complete(2)), 0);
    }

    #[test]
    fn pappus_is_bipartite() {
        assert_eq!(nonhom_param(&pappus(), &complete(2)), 0);
    }

    #[test]
    fn octahedron_is_3_colourable() {
        // K_{2,2,2}: parts give a proper 3-colouring
        assert_eq!(nonhom_param(&octahedron(), &complete(3)), 0);
        // But it is not bipartite (contains odd cycles C3)
        assert!(nonhom_param(&octahedron(), &complete(2)) > 0);
    }

    #[test]
    fn gen_petersen_gp62_to_k3() {
        // GP(6,2) is 3-colourable
        assert_eq!(nonhom_param(&gen_petersen(6, 2), &complete(3)), 0);
    }

    #[test]
    fn petersen_plus_four_edges_suite() {
        let g  = petersen_plus_four_edges();
        let pet = petersen();
        let p1  = petersen_plus_one_edge();
        let p2  = petersen_plus_two_edges();
        let p3  = petersen_plus_three_edges();
        let k3  = complete(3);
        let c5  = cycle(5);

        assert_eq!(g.n, 10);
        assert_eq!(g.edge_count(), 19); // 15 + 4

        let v_pet = nonhom_param(&g, &pet); println!("|PetGraph+4, Petersen|_0   = {v_pet}");
        let v_k3  = nonhom_param(&g, &k3);  println!("|PetGraph+4, K3|_0         = {v_k3}");
        let v_c5  = nonhom_param(&g, &c5);  println!("|PetGraph+4, C5|_0         = {v_c5}");
        let v_p1  = nonhom_param(&g, &p1);  println!("|PetGraph+4, PetGraph+1|_0 = {v_p1}");
        let v_p2  = nonhom_param(&g, &p2);  println!("|PetGraph+4, PetGraph+2|_0 = {v_p2}");
        let v_p3  = nonhom_param(&g, &p3);  println!("|PetGraph+4, PetGraph+3|_0 = {v_p3}");

        // 3, not 4: removing an original Petersen edge (not just added ones) can
        // enable a non-automorphic hom to Petersen, so the bound is tighter than
        // "one removal per non-edge".
        assert_eq!(v_pet, 3);
        // Outer subgraph K5−{1,4} has χ=4 → not 3-colourable; removing one
        // added edge (e.g. {0,3}) recovers PetGraph+3 which is 3-colourable → = 1
        assert_eq!(v_k3, 1);
        assert_eq!(v_c5, 3);
        assert_eq!(v_p1, 1);
        assert_eq!(v_p2, 1);
        assert_eq!(v_p3, 1);
    }

    #[test]
    fn petersen_plus_three_edges_suite() {
        let g   = petersen_plus_three_edges();
        let pet = petersen();
        let p1  = petersen_plus_one_edge();
        let p2  = petersen_plus_two_edges();
        let k3  = complete(3);
        let c5  = cycle(5);

        assert_eq!(g.n, 10);
        assert_eq!(g.edge_count(), 18); // 15 + 3

        let v_pet = nonhom_param(&g, &pet); println!("|PetGraph+3, Petersen|_0  = {v_pet}");
        let v_k3  = nonhom_param(&g, &k3);  println!("|PetGraph+3, K3|_0        = {v_k3}");
        let v_c5  = nonhom_param(&g, &c5);  println!("|PetGraph+3, C5|_0        = {v_c5}");
        let v_p1  = nonhom_param(&g, &p1);  println!("|PetGraph+3, PetGraph+1|_0 = {v_p1}");
        let v_p2  = nonhom_param(&g, &p2);  println!("|PetGraph+3, PetGraph+2|_0 = {v_p2}");

        // Petersen is a core: all three non-edges must be removed
        assert_eq!(v_pet, 3);
        // Still 3-colourable (coloring assigns 2→3, 4→2, different colours)
        assert_eq!(v_k3, 0);
        // Adding edges to G can never lower |G,H|_0; Petersen → C5 = 2
        assert!(v_c5 >= 2);
        // Removing {1,3} and {2,4} recovers PetGraph+1 → upper bound 2
        assert!(v_p1 <= 2);
        // Removing {2,4} recovers PetGraph+2 → upper bound 1
        assert!(v_p2 <= 1);
    }

    #[test]
    fn petersen_plus_two_edges_structure() {
        let g = petersen_plus_two_edges();
        assert_eq!(g.n, 10);
        assert_eq!(g.edge_count(), 17); // 15 + 2
        assert!(g.has_edge(0, 2) && g.has_edge(2, 0));
        assert!(g.has_edge(1, 3) && g.has_edge(3, 1));
    }

    #[test]
    fn petersen_plus_two_edges_to_petersen() {
        // Both {0,2} and {1,3} are non-edges in Petersen. Petersen is a core →
        // any hom to Petersen is an automorphism → automorphisms preserve
        // non-edges → neither added edge can be satisfied → need to remove both.
        let g = petersen_plus_two_edges();
        let h = petersen();
        let val = nonhom_param(&g, &h);
        println!("|PetGraph+2, Petersen|_0 = {val}");
        assert_eq!(val, 2);
    }

    #[test]
    fn petersen_plus_two_edges_to_k3() {
        // Both added edges connect differently-coloured vertices in a valid
        // 3-colouring of Petersen (0→1, 1→2, 2→3, 3→1, ...) → still 3-colourable.
        let g = petersen_plus_two_edges();
        let val = nonhom_param(&g, &complete(3));
        println!("|PetGraph+2, K3|_0 = {val}");
        assert_eq!(val, 0);
    }

    #[test]
    fn petersen_plus_two_edges_to_c5() {
        // Petersen → C5 already needed 2 removals; adding edges can only
        // increase or keep the parameter.
        let g = petersen_plus_two_edges();
        let val = nonhom_param(&g, &cycle(5));
        println!("|PetGraph+2, C5|_0 = {val}");
        assert!(val >= 2);
    }

    #[test]
    fn petersen_plus_two_edges_to_pet_plus_one() {
        // PetGraphPlusOneEdge has edge {0,2} but not {1,3}.
        // Whether a hom exists that satisfies {1,3} depends on endomorphisms
        // of PetGraphPlusOneEdge — less obvious, let the algorithm decide.
        let g  = petersen_plus_two_edges();
        let h  = petersen_plus_one_edge();
        let val = nonhom_param(&g, &h);
        println!("|PetGraph+2, PetGraph+1|_0 = {val}");
        // At minimum: if no hom exists, we need ≥ 1 removal.
        // Upper bound: remove {1,3} → get PetGraph+{0,2} → identity is a hom → ≤ 1.
        assert!(val <= 1);
    }

    #[test]
    fn petersen_plus_one_edge_structure() {
        let g = petersen_plus_one_edge();
        assert_eq!(g.n, 10);
        assert_eq!(g.edge_count(), 16); // Petersen's 15 + 1
        assert!(g.has_edge(0, 2));
        assert!(g.has_edge(2, 0));
        // Original Petersen edges still present
        assert!(g.has_edge(0, 1));
        assert!(g.has_edge(0, 4));
        assert!(g.has_edge(0, 5));
    }

    #[test]
    fn petersen_plus_one_edge_to_petersen() {
        // Petersen is a core: every endomorphism is an automorphism,
        // and automorphisms preserve non-edges. Since 0 and 2 are
        // non-adjacent in Petersen, no endomorphism can map (0,2) to
        // an edge → no homomorphism PetPlus1 → Petersen exists.
        // Removing the added edge {0,2} recovers Petersen (identity hom) → answer = 1.
        let g = petersen_plus_one_edge();
        let h = petersen();
        let result = nonhom_param(&g, &h);
        println!("|PetGraphPlusOneEdge, PetGraph|_0 = {result}");
        assert_eq!(result, 1);
    }

    #[test]
    fn petersen_plus_one_edge_to_k3() {
        let g = petersen_plus_one_edge();
        let k3 = complete(3);
        let result = nonhom_param(&g, &k3);
        println!("|PetGraphPlusOneEdge, K3|_0 = {result}");
        // The Petersen graph has a 3-colouring where 0 and 2 get different
        // colours, so adding edge 0-2 leaves the graph 3-colourable.
        assert_eq!(result, 0);
    }

    #[test]
    fn kneser_21_equals_complete() {
        // K(n,1) = K_n (only 1-subsets, all disjoint → fully connected)
        for n in [3, 4, 5] {
            let kn1 = kneser(n, 1);
            let kn  = complete(n);
            assert_eq!(kn1.edge_count(), kn.edge_count());
        }
    }
}

#[cfg(test)]
mod frontend_api_tests {
    use super::*;

    // ── Graph editing helpers ───────────────────────────────────────────────

    #[test]
    fn edges_lists_each_edge_once_in_order() {
        let g = petersen();
        let edges = g.edges();
        assert_eq!(edges.len(), g.edge_count());
        assert!(edges.iter().all(|&(u, v)| u < v && g.has_edge(u, v)));
        let mut sorted = edges.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), edges.len(), "edges() must not repeat an edge");
    }

    #[test]
    fn toggle_edge_adds_then_removes() {
        let mut g = petersen();
        assert!(!g.has_edge(0, 2));
        assert!(g.toggle_edge(0, 2));
        assert!(g.has_edge(0, 2));
        assert_eq!(g.edge_count(), 16);
        assert!(!g.toggle_edge(0, 2));
        assert!(!g.has_edge(0, 2));
        assert_eq!(g.edge_count(), 15);
    }

    #[test]
    fn toggle_edge_ignores_self_loops() {
        let mut g = complete(4);
        assert!(!g.toggle_edge(2, 2));
        assert_eq!(g.edge_count(), 6);
    }

    #[test]
    fn remove_edge_is_symmetric() {
        let mut g = cycle(5);
        g.remove_edge(3, 4);
        assert!(!g.has_edge(3, 4));
        assert!(!g.has_edge(4, 3));
        assert_eq!(g.edge_count(), 4);
    }

    #[test]
    fn greedy_colouring_bound_is_sane() {
        assert_eq!(complete(4).greedy_colouring_bound(), 4);
        assert_eq!(bipartite_complete(3, 3).greedy_colouring_bound(), 2);
        assert_eq!(cycle(4).greedy_colouring_bound(), 2);
        assert_eq!(Graph::new(5).greedy_colouring_bound(), 1);
        // Never below the true chromatic number: Petersen needs at least 3.
        assert!(petersen().greedy_colouring_bound() >= 3);
    }

    // ── graph6 ──────────────────────────────────────────────────────────────

    #[test]
    fn graph6_decodes_known_strings() {
        // "C~" is K4: n = 4, then six 1-bits.
        let k4 = from_graph6("C~").unwrap();
        assert_eq!(k4.n, 4);
        assert_eq!(k4.edge_count(), 6);

        // "D??" is the edgeless graph on 5 vertices.
        let empty = from_graph6("D??").unwrap();
        assert_eq!(empty.n, 5);
        assert_eq!(empty.edge_count(), 0);

        // "Dhc" is the 5-cycle 0-1-2-3-4-0.
        let c5 = from_graph6("Dhc").unwrap();
        assert_eq!(c5.n, 5);
        let mut edges = c5.edges();
        edges.sort_unstable();
        assert_eq!(edges, vec![(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]);
    }

    #[test]
    fn graph6_rejects_malformed_input() {
        assert!(from_graph6("").is_err());
        assert!(from_graph6(":Fa@x^").is_err(), "sparse6 is not supported");
        assert!(from_graph6("C").is_err(), "missing edge bits");
        assert!(from_graph6("C\u{7f}").is_err(), "character out of range");
    }

    #[test]
    fn graph6_tolerates_surrounding_whitespace() {
        assert_eq!(from_graph6("  C~\n").unwrap().edge_count(), 6);
    }

    /// The `.g6` collections shipped with the project must all decode.
    #[test]
    fn graph6_reads_project_files() {
        for (file, n) in [("../SourceCode/n5.g6", 5), ("../SourceCode/n6.g6", 6)] {
            let Ok(text) = std::fs::read_to_string(file) else {
                continue; // file not present in this checkout — nothing to check
            };
            let mut count = 0;
            for line in text.lines().filter(|l| !l.trim().is_empty()) {
                let g = from_graph6(line).unwrap_or_else(|e| panic!("{file}: {line:?}: {e}"));
                assert_eq!(g.n, n, "{file}: {line:?}");
                count += 1;
            }
            assert!(count > 0, "{file} decoded no graphs");
        }
    }

    // ── solve(): value, mapping and broken edges ────────────────────────────

    #[test]
    fn solve_returns_a_proper_colouring_for_petersen_to_k3() {
        let (g, h) = (petersen(), complete(3));
        let solution = solve(&g, &h, &Progress::new());
        assert_eq!(solution.value, 0);
        assert!(solution.exact);
        assert!(solution.is_homomorphism());
        assert!(solution.broken.is_empty());
        assert_eq!(solution.mapping.len(), g.n);
        for (u, v) in g.edges() {
            assert_ne!(
                solution.mapping[u], solution.mapping[v],
                "edge {u}-{v} must not be monochromatic"
            );
        }
    }

    #[test]
    fn solve_reports_exactly_the_edges_it_counts() {
        for (g, h) in [
            (cycle(5), complete(2)),
            (cycle(7), complete(2)),
            (petersen(), cycle(5)),
            (complete(5), complete(3)),
        ] {
            let solution = solve(&g, &h, &Progress::new());
            assert_eq!(
                solution.broken.len() as u32,
                solution.value,
                "broken edge list must have exactly |G,H|_0 entries"
            );
            // Every reported edge really is an edge of G sent to a non-edge of H.
            for &(u, v) in &solution.broken {
                assert!(g.has_edge(u, v));
                assert!(!h.has_edge(solution.mapping[u], solution.mapping[v]));
            }
            // …and removing them really does leave a homomorphism.
            let mut trimmed = g.clone();
            for &(u, v) in &solution.broken {
                trimmed.remove_edge(u, v);
            }
            assert_eq!(nonhom_param(&trimmed, &h), 0);
        }
    }

    #[test]
    fn broken_edges_matches_an_arbitrary_mapping() {
        let g = cycle(4);
        let h = complete(2);
        // The constant map sends every edge to a non-edge (a loop) of H.
        assert_eq!(broken_edges(&g, &h, &[0, 0, 0, 0]).len(), 4);
        // The proper 2-colouring breaks nothing.
        assert!(broken_edges(&g, &h, &[0, 1, 0, 1]).is_empty());
    }

    #[test]
    fn solve_agrees_with_nonhom_param() {
        for (g, h) in [
            (petersen(), complete(3)),
            (cycle(7), complete(2)),
            (mycielski(4), complete(3)),
            (complete(5), complete(4)),
        ] {
            assert_eq!(solve(&g, &h, &Progress::new()).value, nonhom_param(&g, &h));
        }
    }

    #[test]
    fn empty_target_is_reported_as_unmappable() {
        let solution = solve(&cycle(5), &Graph::new(0), &Progress::new());
        assert_eq!(solution.value, 5);
        assert!(!solution.is_homomorphism());
    }

    // ── Progress and cancellation ───────────────────────────────────────────

    #[test]
    fn progress_tracks_a_finished_search() {
        let progress = Progress::new();
        assert_eq!(progress.best(), None);
        let solution = solve(&petersen(), &complete(3), &progress);
        assert!(progress.is_finished());
        assert!(!progress.is_cancelled());
        assert_eq!(progress.best(), Some(solution.value));
        assert!(progress.nodes() > 0);
    }

    #[test]
    fn cancelling_before_the_search_yields_an_inexact_answer() {
        let progress = Progress::new();
        progress.cancel();
        let solution = solve(&petersen(), &complete(3), &progress);
        assert!(!solution.exact);
        assert!(!solution.is_homomorphism(), "a bound must not claim exactness");
    }

    #[test]
    fn a_cancelled_search_still_terminates() {
        // Grötzsch → C5 is slow enough that cancellation has to do the stopping.
        let (progress, handle) = solve_in_background(mycielski(4), cycle(5));
        progress.cancel();
        let solution = handle.join().expect("worker thread must not panic");
        assert!(!solution.exact);
    }

    // ── Catalogue ───────────────────────────────────────────────────────────

    #[test]
    fn every_family_builds_at_its_defaults() {
        for family in catalog() {
            let params = family.defaults();
            let graph = family
                .build(&params)
                .unwrap_or_else(|e| panic!("{} failed at defaults: {e}", family.name));
            assert!(graph.n <= 64, "{}", family.name);
            assert!(!family.label(&params).is_empty(), "{}", family.name);
            assert!(!family.note.is_empty(), "{}", family.name);
            assert_eq!(params.len(), family.params.len(), "{}", family.name);
        }
    }

    #[test]
    fn families_agree_with_the_direct_builders() {
        let check = |name: &str, params: &[usize], expected: Graph| {
            let family = family_by_name(name).unwrap_or_else(|| panic!("missing family {name}"));
            let built = family.build(params).unwrap();
            assert_eq!(built.n, expected.n, "{name}");
            assert_eq!(built.edges(), expected.edges(), "{name}");
        };
        check("Complete K_n", &[5], complete(5));
        check("Cycle C_n", &[7], cycle(7));
        check("Petersen", &[], petersen());
        check("Generalized Petersen GP(n,k)", &[5, 2], gen_petersen(5, 2));
        check("Kneser K(n,k)", &[6, 2], kneser(6, 2));
        check("Mycielski M(k)", &[4], mycielski(4));
        check("Grid P_r × P_c", &[3, 4], grid(3, 4));
        check("Petersen + k edges", &[4], petersen_plus_four_edges());
        check("Edgeless E_n", &[6], Graph::new(6));
    }

    #[test]
    fn families_reject_parameters_they_cannot_build() {
        let kneser = family_by_name("Kneser K(n,k)").unwrap();
        assert!(kneser.build(&[20, 9]).is_err(), "C(20,9) exceeds 64 vertices");
        assert!(kneser.build(&[3, 5]).is_err(), "k must not exceed n");

        let gp = family_by_name("Generalized Petersen GP(n,k)").unwrap();
        assert!(gp.build(&[8, 4]).is_err(), "k = n/2 is degenerate");
        assert!(gp.build(&[5, 2]).is_ok());

        let mycielski = family_by_name("Mycielski M(k)").unwrap();
        assert!(mycielski.build(&[6]).is_ok(), "M(6) has 47 vertices and fits");
        assert!(mycielski.build(&[7]).is_err(), "M(7) has 95 vertices");

        let circulant = family_by_name("Circulant C_n(j₁,j₂)").unwrap();
        assert!(circulant.build(&[9, 0, 0]).is_err(), "needs one live jump");

        // Wrong parameter count is rejected rather than panicking on an index.
        assert!(family_by_name("Petersen").unwrap().build(&[3]).is_err());
        assert!(kneser.build(&[6]).is_err());
    }

    #[test]
    fn family_labels_substitute_parameters() {
        let gp = family_by_name("Generalized Petersen GP(n,k)").unwrap();
        assert_eq!(gp.label(&[7, 2]), "GP(7,2)");
        assert_eq!(family_by_name("Complete K_n").unwrap().label(&[3]), "K3");
        assert_eq!(family_by_name("Petersen").unwrap().label(&[]), "Petersen");
    }

    #[test]
    fn family_layouts_describe_the_graph_they_belong_to() {
        let gp = family_by_name("Generalized Petersen GP(n,k)").unwrap();
        assert_eq!(gp.layout(&[7, 2]), LayoutKind::TwoRing { outer: 7 });
        let grid = family_by_name("Grid P_r × P_c").unwrap();
        assert_eq!(grid.layout(&[3, 4]), LayoutKind::Grid { cols: 4 });
    }

    #[test]
    fn family_names_are_unique() {
        let mut names: Vec<&str> = catalog().iter().map(|f| f.name).collect();
        names.sort_unstable();
        let count = names.len();
        names.dedup();
        assert_eq!(names.len(), count, "catalogue names must be unique");
    }
}
