//! A graph plus the drawing positions and editing state that belong to it.

use egui::{Pos2, pos2};
use nonhom_param::{Family, Graph, LayoutKind, catalog};

/// Fraction of the canvas kept free around the drawing.
const MARGIN: f32 = 0.09;

/// A graph as shown in one canvas: what it is, where its vertices sit, and what
/// the user has selected. Positions are normalised to the unit square, so the
/// canvas can be resized without recomputing a layout.
pub struct GraphView {
    pub family_idx: usize,
    pub params: Vec<usize>,
    pub graph: Graph,
    pub pos: Vec<Pos2>,
    pub label: String,
    /// Set when the chosen parameters do not describe a buildable graph.
    pub error: Option<String>,
    /// True once the user has hand-edited the graph away from its family.
    pub edited: bool,
    pub selected: Option<usize>,
    pub dragging: Option<usize>,
}

impl GraphView {
    /// A view of `catalog()[family_idx]` at its default parameters.
    pub fn from_family(family_idx: usize) -> Self {
        let family = &catalog()[family_idx];
        let mut view = GraphView {
            family_idx,
            params: family.defaults(),
            graph: Graph::new(0),
            pos: Vec::new(),
            label: String::new(),
            error: None,
            edited: false,
            selected: None,
            dragging: None,
        };
        view.rebuild();
        view
    }

    pub fn family(&self) -> &'static Family {
        &catalog()[self.family_idx]
    }

    /// Rebuilds the graph from the current family and parameters, discarding
    /// any hand edits and laying the vertices out afresh.
    pub fn rebuild(&mut self) {
        let family = self.family();
        match family.build(&self.params) {
            Ok(graph) => {
                self.label = family.label(&self.params);
                self.pos = layout(&graph, family.layout(&self.params));
                self.graph = graph;
                self.error = None;
                self.edited = false;
                self.selected = None;
                self.dragging = None;
            }
            Err(msg) => {
                self.error = Some(msg);
            }
        }
    }

    /// Switches to another family, resetting to that family's defaults.
    pub fn set_family(&mut self, family_idx: usize) {
        self.family_idx = family_idx;
        self.params = catalog()[family_idx].defaults();
        self.rebuild();
    }

    /// Installs a graph that did not come from the catalogue (a `.g6` import,
    /// say), laying it out with the force-directed embedder.
    pub fn set_custom(&mut self, graph: Graph, label: String) {
        self.pos = layout(&graph, LayoutKind::Spring);
        self.graph = graph;
        self.label = label;
        self.error = None;
        self.edited = true;
        self.selected = None;
        self.dragging = None;
    }

    /// Re-runs the layout for the current graph, keeping the graph itself.
    pub fn relayout(&mut self, kind: LayoutKind) {
        self.pos = layout(&self.graph, kind);
    }

    /// Adds or removes edge `{u,v}`, marking the graph as hand-edited.
    pub fn toggle_edge(&mut self, u: usize, v: usize) {
        if u != v {
            self.graph.toggle_edge(u, v);
            self.edited = true;
        }
    }

    /// Appends an isolated vertex at `at` (normalised coordinates).
    pub fn add_vertex(&mut self, at: Pos2) -> Result<(), String> {
        if self.graph.n >= 64 {
            return Err("the bitmask engine supports at most 64 vertices".into());
        }
        let mut graph = Graph::new(self.graph.n + 1);
        for (u, v) in self.graph.edges() {
            graph.add_edge(u, v);
        }
        self.graph = graph;
        self.pos.push(at);
        self.edited = true;
        Ok(())
    }

    /// Deletes vertex `v`, renumbering the vertices above it.
    pub fn remove_vertex(&mut self, v: usize) {
        if v >= self.graph.n {
            return;
        }
        let renumber = |x: usize| if x > v { x - 1 } else { x };
        let mut graph = Graph::new(self.graph.n - 1);
        for (a, b) in self.graph.edges() {
            if a != v && b != v {
                graph.add_edge(renumber(a), renumber(b));
            }
        }
        self.graph = graph;
        self.pos.remove(v);
        self.selected = None;
        self.dragging = None;
        self.edited = true;
    }

    /// The name to show for this graph, flagging hand edits.
    pub fn display_label(&self) -> String {
        if self.edited {
            format!("{} (edited)", self.label)
        } else {
            self.label.clone()
        }
    }

    /// Cheap content hash, used to notice when a result no longer matches the
    /// graph on screen.
    pub fn fingerprint(&self) -> u64 {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325 ^ self.graph.n as u64;
        for &mask in &self.graph.adj {
            hash ^= mask;
            hash = hash.wrapping_mul(0x100_0000_01b3);
        }
        hash
    }
}

// ── Layouts ─────────────────────────────────────────────────────────────────

/// Vertex positions in the unit square for the given layout style.
pub fn layout(graph: &Graph, kind: LayoutKind) -> Vec<Pos2> {
    let n = graph.n;
    if n == 0 {
        return Vec::new();
    }
    match kind {
        LayoutKind::Circle => circle(0..n, 0.5 - MARGIN, pos2(0.5, 0.5)),
        LayoutKind::TwoRing { outer } => two_ring(n, outer.min(n)),
        LayoutKind::Grid { cols } => grid(n, cols.max(1)),
        LayoutKind::Bipartite { a } => bipartite(n, a.min(n)),
        LayoutKind::Spring => spring(graph),
    }
}

/// Evenly spaces the given vertices on a circle, starting at twelve o'clock.
fn circle(range: std::ops::Range<usize>, radius: f32, centre: Pos2) -> Vec<Pos2> {
    let n = range.len();
    range
        .enumerate()
        .map(|(i, _)| {
            let angle = std::f32::consts::TAU * i as f32 / n as f32 - std::f32::consts::FRAC_PI_2;
            pos2(
                centre.x + radius * angle.cos(),
                centre.y + radius * angle.sin(),
            )
        })
        .collect()
}

/// Petersen-style drawing: the first `outer` vertices on a wide ring, the rest
/// on a narrow one, aligned spoke by spoke.
fn two_ring(n: usize, outer: usize) -> Vec<Pos2> {
    let centre = pos2(0.5, 0.5);
    let mut pos = circle(0..outer, 0.5 - MARGIN, centre);
    let inner = n - outer;
    if inner > 0 {
        pos.extend(circle(0..inner, (0.5 - MARGIN) * 0.52, centre));
    }
    pos
}

fn grid(n: usize, cols: usize) -> Vec<Pos2> {
    let rows = n.div_ceil(cols);
    let span = 1.0 - 2.0 * MARGIN;
    let step = |i: usize, count: usize| {
        if count <= 1 {
            0.5
        } else {
            MARGIN + span * i as f32 / (count - 1) as f32
        }
    };
    (0..n)
        .map(|v| pos2(step(v % cols, cols), step(v / cols, rows)))
        .collect()
}

/// Two facing columns: the first `a` vertices on the left, the rest on the right.
fn bipartite(n: usize, a: usize) -> Vec<Pos2> {
    let span = 1.0 - 2.0 * MARGIN;
    let column = |i: usize, count: usize, x: f32| {
        let y = if count <= 1 {
            0.5
        } else {
            MARGIN + span * i as f32 / (count - 1) as f32
        };
        pos2(x, y)
    };
    let b = n - a;
    (0..n)
        .map(|v| {
            if v < a {
                column(v, a, MARGIN)
            } else {
                column(v - a, b, 1.0 - MARGIN)
            }
        })
        .collect()
}

/// Fruchterman–Reingold force-directed layout, seeded on a circle so the result
/// is deterministic (no random restarts between runs).
fn spring(graph: &Graph) -> Vec<Pos2> {
    let n = graph.n;
    let mut pos = circle(0..n, 0.4, pos2(0.5, 0.5));
    if n < 3 {
        return pos;
    }
    let edges = graph.edges();
    let k = (1.0f32 / n as f32).sqrt();
    let mut temperature = 0.12f32;

    for _ in 0..400 {
        let mut disp = vec![egui::Vec2::ZERO; n];

        // Repulsion between every pair.
        for u in 0..n {
            for v in (u + 1)..n {
                let mut delta = pos[u] - pos[v];
                let mut dist = delta.length();
                if dist < 1e-4 {
                    // Nudge coincident vertices apart deterministically.
                    delta = egui::vec2(1e-3 * (u as f32 + 1.0), 1e-3 * (v as f32 + 1.0));
                    dist = delta.length();
                }
                let force = k * k / dist;
                let push = delta / dist * force;
                disp[u] += push;
                disp[v] -= push;
            }
        }

        // Attraction along edges.
        for &(u, v) in &edges {
            let delta = pos[u] - pos[v];
            let dist = delta.length().max(1e-4);
            let pull = delta / dist * (dist * dist / k);
            disp[u] -= pull;
            disp[v] += pull;
        }

        for v in 0..n {
            let step = disp[v].length().max(1e-9);
            pos[v] += disp[v] / step * step.min(temperature);
        }
        temperature *= 0.985;
    }

    normalise(&mut pos);
    pos
}

/// Rescales a layout so its bounding box fills the unit square inside the margin,
/// preserving the aspect ratio.
fn normalise(pos: &mut [Pos2]) {
    let (mut min, mut max) = (pos2(f32::MAX, f32::MAX), pos2(f32::MIN, f32::MIN));
    for p in pos.iter() {
        min.x = min.x.min(p.x);
        min.y = min.y.min(p.y);
        max.x = max.x.max(p.x);
        max.y = max.y.max(p.y);
    }
    let extent = (max - min).max_elem().max(1e-6);
    let span = 1.0 - 2.0 * MARGIN;
    let scale = span / extent;
    // Centre the (possibly non-square) drawing inside the unit square.
    let offset_x = MARGIN + (span - (max.x - min.x) * scale) * 0.5;
    let offset_y = MARGIN + (span - (max.y - min.y) * scale) * 0.5;
    for p in pos.iter_mut() {
        p.x = offset_x + (p.x - min.x) * scale;
        p.y = offset_y + (p.y - min.y) * scale;
    }
}
