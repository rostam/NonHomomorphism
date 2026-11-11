//! Canvas rendering and mouse editing for a [`GraphView`].

use std::collections::{HashMap, HashSet};

use egui::{Align2, Color32, FontId, Pos2, Rect, Sense, Shape, Stroke, Ui, pos2};

use crate::view::GraphView;

/// Distinguishable colours for H-vertices; G-vertices inherit the colour of
/// their image, so a homomorphism reads as a proper colouring of G.
pub const PALETTE: [Color32; 12] = [
    Color32::from_rgb(0xE7, 0x4C, 0x3C),
    Color32::from_rgb(0x34, 0x98, 0xDB),
    Color32::from_rgb(0x2E, 0xCC, 0x71),
    Color32::from_rgb(0xF1, 0xC4, 0x0F),
    Color32::from_rgb(0x9B, 0x59, 0xB6),
    Color32::from_rgb(0xE6, 0x7E, 0x22),
    Color32::from_rgb(0x1A, 0xBC, 0x9C),
    Color32::from_rgb(0xE9, 0x1E, 0x63),
    Color32::from_rgb(0x79, 0x55, 0x48),
    Color32::from_rgb(0x60, 0x7D, 0x8B),
    Color32::from_rgb(0x8B, 0xC3, 0x4A),
    Color32::from_rgb(0xFF, 0x70, 0xA6),
];

pub const BROKEN: Color32 = Color32::from_rgb(0xFF, 0x3B, 0x30);
const UNCOLOURED: Color32 = Color32::from_rgb(0x90, 0x96, 0x9E);
const EDGE: Color32 = Color32::from_rgb(0x6E, 0x76, 0x80);

pub fn palette(i: usize) -> Color32 {
    PALETTE[i % PALETTE.len()]
}

/// Everything the canvas needs beyond the graph itself.
#[derive(Default)]
pub struct CanvasStyle<'a> {
    /// Per-vertex fill; falls back to a neutral grey when absent or too short.
    pub vertex_fill: Option<&'a [Color32]>,
    /// Edges to draw as broken (red, dashed).
    pub broken: Option<&'a HashSet<(usize, usize)>>,
    /// How many G-edges land on each edge of this graph (H-side only).
    pub loads: Option<&'a HashMap<(usize, usize), u32>>,
    pub show_labels: bool,
    /// Whether clicks and drags may change the graph.
    pub editable: bool,
}

/// What the user did to the graph on this frame.
#[derive(Default, PartialEq, Eq)]
pub struct CanvasAction {
    /// The edge set changed, so any displayed result is stale.
    pub structure_changed: bool,
}

/// Draws `view` into the remaining space of `ui` and handles editing.
pub fn graph_canvas(ui: &mut Ui, view: &mut GraphView, style: &CanvasStyle) -> CanvasAction {
    let mut action = CanvasAction::default();
    let size = ui.available_size();
    let (rect, response) = ui.allocate_exact_size(size, Sense::click_and_drag());
    let painter = ui.painter_at(rect);

    let visuals = ui.visuals();
    painter.rect_filled(rect, 4.0, visuals.extreme_bg_color);

    let n = view.graph.n;
    if n == 0 {
        painter.text(
            rect.center(),
            Align2::CENTER_CENTER,
            "no vertices",
            FontId::proportional(13.0),
            visuals.weak_text_color(),
        );
        return action;
    }

    let to_screen = |p: Pos2| {
        pos2(
            rect.left() + p.x * rect.width(),
            rect.top() + p.y * rect.height(),
        )
    };
    let to_norm = |p: Pos2| {
        pos2(
            ((p.x - rect.left()) / rect.width()).clamp(0.02, 0.98),
            ((p.y - rect.top()) / rect.height()).clamp(0.02, 0.98),
        )
    };

    let min_side = rect.width().min(rect.height());
    let radius = (min_side / (2.5 * (n as f32).sqrt() + 8.0)).clamp(3.5, 15.0);
    let fill_of = |v: usize| -> Color32 {
        match style.vertex_fill {
            Some(fills) if v < fills.len() => fills[v],
            _ => UNCOLOURED,
        }
    };

    // ── Interaction ─────────────────────────────────────────────────────────
    let pointer = response.interact_pointer_pos();
    // Resolved up front so the mutable edits below don't overlap this borrow.
    let pointer_hit = pointer.and_then(|p| hit_test(&view.pos, rect, radius, p));
    let hovered = response
        .hover_pos()
        .and_then(|p| hit_test(&view.pos, rect, radius, p));

    if style.editable {
        if response.drag_started() {
            view.dragging = pointer_hit;
        }
        if response.dragged()
            && let (Some(v), Some(p)) = (view.dragging, pointer)
        {
            view.pos[v] = to_norm(p);
        }
        if response.drag_stopped() {
            view.dragging = None;
        }
        if response.clicked() {
            match pointer_hit {
                Some(v) => match view.selected {
                    Some(u) if u != v => {
                        view.toggle_edge(u, v);
                        view.selected = None;
                        action.structure_changed = true;
                    }
                    Some(_) => view.selected = None, // clicking the selection clears it
                    None => view.selected = Some(v),
                },
                None => view.selected = None,
            }
        }
    }

    // ── Edges ───────────────────────────────────────────────────────────────
    for (u, v) in view.graph.edges() {
        let (a, b) = (to_screen(view.pos[u]), to_screen(view.pos[v]));
        let is_broken = style.broken.is_some_and(|set| set.contains(&(u, v)));
        let load = style.loads.and_then(|m| m.get(&(u, v)).copied());

        if is_broken {
            let stroke = Stroke::new(2.6, BROKEN);
            painter.extend(Shape::dashed_line(&[a, b], stroke, 6.0, 4.0));
        } else {
            // Edges carrying more G-edges are drawn heavier.
            let width = 1.4 + load.unwrap_or(0) as f32 * 0.55;
            painter.line_segment([a, b], Stroke::new(width.min(7.0), EDGE));
        }

        if style.show_labels
            && let Some(load) = load.filter(|&l| l > 0)
        {
            painter.text(
                a.lerp(b, 0.5),
                Align2::CENTER_CENTER,
                load.to_string(),
                FontId::monospace(10.0),
                visuals.strong_text_color(),
            );
        }
    }

    // ── Vertices ────────────────────────────────────────────────────────────
    for v in 0..n {
        let centre = to_screen(view.pos[v]);
        let selected = view.selected == Some(v);
        let outline = if selected {
            Stroke::new(3.0, Color32::from_rgb(0xFF, 0xD5, 0x4F))
        } else if hovered == Some(v) {
            Stroke::new(2.0, visuals.strong_text_color())
        } else {
            Stroke::new(1.0, visuals.window_stroke.color)
        };
        painter.circle(centre, radius, fill_of(v), outline);

        if style.show_labels && radius >= 7.0 {
            painter.text(
                centre,
                Align2::CENTER_CENTER,
                v.to_string(),
                FontId::monospace((radius * 1.05).min(12.0)),
                Color32::from_rgb(0x1A, 0x1A, 0x1A),
            );
        }
    }

    // A line from the selected vertex to the cursor, previewing the edge edit.
    if style.editable
        && let (Some(u), Some(p)) = (view.selected, response.hover_pos())
    {
        painter.line_segment(
            [to_screen(view.pos[u]), p],
            Stroke::new(1.5, Color32::from_rgb(0xFF, 0xD5, 0x4F).gamma_multiply(0.7)),
        );
    }

    action
}

/// The vertex nearest to `p` within grabbing distance, if any.
fn hit_test(pos: &[Pos2], rect: Rect, radius: f32, p: Pos2) -> Option<usize> {
    pos.iter()
        .enumerate()
        .map(|(v, q)| {
            let screen = pos2(
                rect.left() + q.x * rect.width(),
                rect.top() + q.y * rect.height(),
            );
            (v, (screen - p).length())
        })
        .filter(|&(_, d)| d <= radius + 4.0)
        .min_by(|a, b| a.1.total_cmp(&b.1))
        .map(|(v, _)| v)
}

/// Draws a small legend strip mapping each H-vertex to its colour.
pub fn colour_legend(ui: &mut Ui, h_vertices: usize) {
    ui.horizontal_wrapped(|ui| {
        for v in 0..h_vertices {
            let (rect, _) = ui.allocate_exact_size(egui::vec2(14.0, 14.0), Sense::hover());
            ui.painter().circle_filled(rect.center(), 6.0, palette(v));
            ui.label(egui::RichText::new(v.to_string()).monospace().small());
        }
    });
}
