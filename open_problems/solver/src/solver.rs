use nonhom_param::Graph;

pub struct Rng(pub u64);
impl Rng { pub fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
           pub fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }

pub fn cost(g: &Graph, h: &Graph, m: &[usize]) -> u32 {
    g.edges().iter().filter(|&&(u, v)| !h.has_edge(m[u], m[v])).count() as u32
}

/// Min-conflicts local search: an upper bound on |G,H|.
pub fn local_search(g: &Graph, h: &Graph, restarts: usize, seed: u64) -> (u32, Vec<usize>) {
    let mut rng = Rng(seed | 1);
    let mut best = (u32::MAX, vec![]);
    for _ in 0..restarts {
        let mut m: Vec<usize> = (0..g.n).map(|_| rng.below(h.n)).collect();
        let mut c = cost(g, h, &m);
        let mut stall = 0;
        while stall < 40 * g.n && c > 0 {
            let u = rng.below(g.n);
            let cur = m[u];
            let bad = |x: usize, m: &Vec<usize>| -> u32 {
                let mut k = 0; let mut nb = g.adj[u];
                while nb != 0 { let w = nb.trailing_zeros() as usize; nb &= nb - 1; if !h.has_edge(x, m[w]) { k += 1; } } k };
            let b0 = bad(cur, &m);
            let (mut bx, mut bv) = (cur, b0);
            for x in 0..h.n { let b = bad(x, &m); if b < bv || (b == bv && rng.below(2) == 0) { bx = x; bv = b; } }
            m[u] = bx;
            if bv < b0 { c -= b0 - bv; stall = 0; } else { stall += 1; }
        }
        if c < best.0 { best = (c, m); if c == 0 { break; } }
    }
    best
}

/// Exact |G,H| by branch and bound. `h_vt`: H vertex-transitive, so fix the first vertex's image.
pub fn exact(g: &Graph, h: &Graph, h_vt: bool) -> (u32, Vec<usize>) {
    if g.edge_count() == 0 { return (0, vec![0; g.n]); }
    let (ub, ubm) = local_search(g, h, 20, 0x9E3779B97F4A7C15 ^ g.adj.iter().fold(7u64, |a: u64, &b| a.wrapping_mul(31) ^ b));
    if ub == 0 { return (0, ubm); }
    // BFS order starting from a max-degree vertex, per component
    let mut order = vec![]; let mut seen = 0u64;
    let mut starts: Vec<usize> = (0..g.n).collect();
    starts.sort_by_key(|&v| std::cmp::Reverse(g.degree(v)));
    let mut comp_first = vec![];
    for s in starts { if seen >> s & 1 == 1 { continue; } comp_first.push(order.len());
        seen |= 1 << s; order.push(s); let mut i = order.len() - 1;
        while i < order.len() { let u = order[i]; i += 1; let mut nb = g.adj[u] & !seen;
            // prefer neighbours with more already-seen neighbours: simple BFS is fine
            while nb != 0 { let w = nb.trailing_zeros() as usize; nb &= nb - 1; seen |= 1 << w; order.push(w); } } }
    let mut st = St { g, h, order: &order, first: &comp_first, h_vt, best: ub, best_map: ubm, map: vec![usize::MAX; g.n] };
    st.go(0, 0);
    (st.best, st.best_map)
}

struct St<'a> { g: &'a Graph, h: &'a Graph, order: &'a [usize], first: &'a [usize], h_vt: bool, best: u32, best_map: Vec<usize>, map: Vec<usize> }
impl<'a> St<'a> {
    fn go(&mut self, d: usize, c: u32) {
        if d == self.order.len() { self.best = c; self.best_map = self.map.clone(); return; }
        let u = self.order[d];
        let range = if self.h_vt && self.first.contains(&d) { 1 } else { self.h.n };
        for x in 0..range {
            let mut delta = 0; let mut nb = self.g.adj[u];
            while nb != 0 { let w = nb.trailing_zeros() as usize; nb &= nb - 1;
                let y = self.map[w]; if y != usize::MAX && !self.h.has_edge(x, y) { delta += 1; } }
            if c + delta >= self.best { continue; }
            self.map[u] = x; self.go(d + 1, c + delta); self.map[u] = usize::MAX;
            if self.best == 0 { return; }
        }
    }
}

pub fn line_graph(g: &Graph) -> Graph {
    let e = g.edges(); let mut l = Graph::new(e.len());
    for i in 0..e.len() { for j in i + 1..e.len() {
        let (a, b) = e[i]; let (c, d) = e[j];
        if a == c || a == d || b == c || b == d { l.add_edge(i, j); } } }
    l
}

pub fn tensor(g: &Graph, h: &Graph) -> Graph {
    let mut p = Graph::new(g.n * h.n);
    for (a, b) in g.edges() { for (c, d) in h.edges() {
        p.add_edge(a * h.n + c, b * h.n + d); p.add_edge(a * h.n + d, b * h.n + c); } }
    p
}
