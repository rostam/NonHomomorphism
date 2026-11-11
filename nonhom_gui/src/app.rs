//! The explorer window: pick or draw G and H, compute `|G,H|_0`, read the
//! optimal mapping off the picture, and batch whole tables.

use std::collections::{HashMap, HashSet};
use std::time::Duration;

use egui::{Color32, RichText, Ui};
use nonhom_param::{
    Graph, Solution, catalog, complete, cycle, from_graph6, icosahedron, kneser, mycielski,
    octahedron, petersen,
};

use crate::draw::{self, CanvasStyle, palette};
use crate::job::{BatchJob, SolveJob};
use crate::view::GraphView;

#[derive(PartialEq, Eq, Clone, Copy)]
enum Tab {
    Explore,
    Table,
}

/// Which canvas an import or edit applies to.
#[derive(PartialEq, Eq, Clone, Copy)]
enum Side {
    G,
    H,
}

pub struct App {
    g: GraphView,
    h: GraphView,
    tab: Tab,

    // Single-pair search
    job: Option<SolveJob>,
    result: Option<Solution>,
    /// Fingerprints of the graphs the result belongs to, to spot stale results.
    result_key: Option<(u64, u64)>,
    result_secs: f64,
    status: String,

    // Display options
    show_labels: bool,

    // graph6 import
    g6_input: String,
    g6_side: Side,

    batch: BatchTab,
}

#[derive(Default)]
struct BatchTab {
    sources: Vec<(String, Graph)>,
    targets: Vec<(String, Graph)>,
    limit_secs: f64,
    job: Option<BatchJob>,
}

impl App {
    pub fn new(cc: &eframe::CreationContext<'_>) -> Self {
        cc.egui_ctx.set_visuals(egui::Visuals::dark());

        // Petersen → K3 is the project's canonical first example.
        let g_idx = index_of("Petersen").unwrap_or(0);
        let h_idx = index_of("Complete K_n").unwrap_or(0);
        let mut h = GraphView::from_family(h_idx);
        h.params = vec![3];
        h.rebuild();

        App {
            g: GraphView::from_family(g_idx),
            h,
            tab: Tab::Explore,
            job: None,
            result: None,
            result_key: None,
            result_secs: 0.0,
            status: "Pick G and H, then compute |G,H|₀.".into(),
            show_labels: true,
            g6_input: String::new(),
            g6_side: Side::G,
            batch: BatchTab {
                limit_secs: 10.0,
                ..Default::default()
            },
        }
    }

    /// True when `result` still describes the graphs currently on screen.
    fn result_is_current(&self) -> bool {
        self.result_key == Some((self.g.fingerprint(), self.h.fingerprint()))
    }

    fn current_result(&self) -> Option<&Solution> {
        self.result.as_ref().filter(|_| self.result_is_current())
    }

    fn start_search(&mut self) {
        if self.h.graph.n == 0 {
            self.status = "H has no vertices — nothing to map into.".into();
            return;
        }
        self.result_key = Some((self.g.fingerprint(), self.h.fingerprint()));
        self.result = None;
        self.job = Some(SolveJob::start(
            self.g.graph.clone(),
            self.h.graph.clone(),
            self.g.display_label(),
            self.h.display_label(),
        ));
        self.status = "Searching…".into();
    }

    /// Collects a finished search, if there is one.
    fn poll_job(&mut self) {
        let Some(job) = self.job.as_mut() else { return };
        if let Some(solution) = job.poll() {
            let job = self.job.take().unwrap();
            self.result_secs = job.elapsed().as_secs_f64();
            self.status = if solution.exact {
                format!(
                    "|{},{}|₀ = {} in {:.3}s",
                    job.g_label, job.h_label, solution.value, self.result_secs
                )
            } else {
                format!(
                    "Cancelled — best bound |{},{}|₀ ≤ {} after {:.3}s",
                    job.g_label, job.h_label, solution.value, self.result_secs
                )
            };
            self.result = Some(solution);
        }
    }

    /// How many G-edges each H-edge carries, under the current mapping. The
    /// maximum is the concentration of this particular mapping.
    fn edge_loads(&self) -> HashMap<(usize, usize), u32> {
        let mut loads = HashMap::new();
        let Some(solution) = self.current_result() else {
            return loads;
        };
        if solution.mapping.len() != self.g.graph.n {
            return loads;
        }
        for (u, v) in self.g.graph.edges() {
            let (a, b) = (solution.mapping[u], solution.mapping[v]);
            if self.h.graph.has_edge(a, b) {
                let key = (a.min(b), a.max(b));
                *loads.entry(key).or_insert(0) += 1;
            }
        }
        loads
    }
}

/// Index of a catalogue family by name.
fn index_of(name: &str) -> Option<usize> {
    catalog().iter().position(|f| f.name == name)
}

impl eframe::App for App {
    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        self.poll_job();
        if let Some(batch) = self.batch.job.as_mut() {
            batch.poll();
        }
        // Keep the live "best so far" readouts ticking while work is running.
        let busy = self.job.is_some() || self.batch.job.as_ref().is_some_and(|b| !b.finished);
        if busy {
            ctx.request_repaint_after(Duration::from_millis(100));
        }

        egui::TopBottomPanel::top("tabs").show(ctx, |ui| {
            ui.horizontal(|ui| {
                ui.heading("Non-Homomorphism Explorer");
                ui.separator();
                ui.selectable_value(&mut self.tab, Tab::Explore, "Explore");
                ui.selectable_value(&mut self.tab, Tab::Table, "Table");
                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    ui.label(
                        RichText::new(
                            "|G,H|₀ = min edges to delete from G for a homomorphism G -> H",
                        )
                        .weak()
                        .small(),
                    );
                });
            });
        });

        egui::TopBottomPanel::bottom("status").show(ctx, |ui| {
            ui.horizontal(|ui| {
                ui.label(RichText::new(&self.status).small());
            });
        });

        match self.tab {
            Tab::Explore => self.explore_tab(ctx),
            Tab::Table => self.table_tab(ctx),
        }
    }
}

// ── Explore tab ─────────────────────────────────────────────────────────────

impl App {
    fn explore_tab(&mut self, ctx: &egui::Context) {
        egui::SidePanel::left("controls")
            .resizable(true)
            .default_width(330.0)
            .show(ctx, |ui| {
                egui::ScrollArea::vertical().show(ui, |ui| {
                    self.controls(ui);
                });
            });

        egui::CentralPanel::default().show(ctx, |ui| {
            let loads = self.edge_loads();
            let broken: HashSet<(usize, usize)> = self
                .current_result()
                .map(|s| s.broken.iter().copied().collect())
                .unwrap_or_default();

            // G-vertices take the colour of their image in H.
            let g_fill: Vec<Color32> = match self.current_result() {
                Some(s) if s.mapping.len() == self.g.graph.n => {
                    s.mapping.iter().map(|&t| palette(t)).collect()
                }
                _ => Vec::new(),
            };
            let h_fill: Vec<Color32> = (0..self.h.graph.n).map(palette).collect();

            let available = ui.available_size();
            let half = egui::vec2(available.x / 2.0 - 6.0, available.y);
            let show_labels = self.show_labels;

            ui.horizontal(|ui| {
                ui.allocate_ui(half, |ui| {
                    ui.vertical(|ui| {
                        ui.label(RichText::new(format!("G — {}", self.g.display_label())).strong());
                        let style = CanvasStyle {
                            vertex_fill: (!g_fill.is_empty()).then_some(&g_fill[..]),
                            broken: Some(&broken),
                            loads: None,
                            show_labels,
                            editable: true,
                        };
                        if draw::graph_canvas(ui, &mut self.g, &style).structure_changed {
                            self.status = "G edited — result is stale, recompute.".into();
                        }
                    });
                });
                ui.separator();
                ui.allocate_ui(half, |ui| {
                    ui.vertical(|ui| {
                        ui.label(RichText::new(format!("H — {}", self.h.display_label())).strong());
                        let style = CanvasStyle {
                            vertex_fill: Some(&h_fill[..]),
                            broken: None,
                            loads: Some(&loads),
                            show_labels,
                            editable: true,
                        };
                        if draw::graph_canvas(ui, &mut self.h, &style).structure_changed {
                            self.status = "H edited — result is stale, recompute.".into();
                        }
                    });
                });
            });
        });
    }

    fn controls(&mut self, ui: &mut Ui) {
        ui.add_space(4.0);
        graph_picker(ui, "Source G", &mut self.g);
        ui.add_space(6.0);
        graph_picker(ui, "Target H", &mut self.h);

        ui.separator();

        // ── Run controls ────────────────────────────────────────────────────
        ui.horizontal(|ui| {
            let running = self.job.is_some();
            if ui
                .add_enabled(!running, egui::Button::new("Compute |G,H|₀"))
                .clicked()
            {
                self.start_search();
            }
            if ui
                .add_enabled(running, egui::Button::new("Cancel"))
                .clicked()
                && let Some(job) = &self.job
            {
                job.cancel();
            }
        });

        if let Some(job) = &self.job {
            ui.horizontal(|ui| {
                ui.spinner();
                let best = job
                    .prog
                    .best()
                    .map(|b| b.to_string())
                    .unwrap_or_else(|| "—".into());
                ui.label(
                    RichText::new(format!(
                        "best ≤ {}   {:.1}s   {} nodes",
                        best,
                        job.elapsed().as_secs_f64(),
                        format_count(job.prog.nodes())
                    ))
                    .monospace()
                    .small(),
                );
            });
        }

        ui.add_space(4.0);
        self.result_card(ui);

        ui.separator();
        ui.collapsing("Display & editing", |ui| {
            ui.checkbox(&mut self.show_labels, "Show vertex / load labels");
            ui.label(
                RichText::new(
                    "Click a vertex, then another, to add or remove that edge. \
                     Drag vertices to rearrange. Editing marks the graph as edited; \
                     'Reset' restores the family.",
                )
                .small()
                .weak(),
            );
            ui.horizontal(|ui| {
                if ui.button("Add vertex to G").clicked() {
                    let _ = self.g.add_vertex(egui::pos2(0.5, 0.5));
                }
                if ui
                    .add_enabled(
                        self.g.selected.is_some(),
                        egui::Button::new("Delete selected"),
                    )
                    .clicked()
                    && let Some(v) = self.g.selected
                {
                    self.g.remove_vertex(v);
                }
            });
            ui.horizontal(|ui| {
                if ui.button("Add vertex to H").clicked() {
                    let _ = self.h.add_vertex(egui::pos2(0.5, 0.5));
                }
                if ui
                    .add_enabled(
                        self.h.selected.is_some(),
                        egui::Button::new("Delete selected"),
                    )
                    .clicked()
                    && let Some(v) = self.h.selected
                {
                    self.h.remove_vertex(v);
                }
            });
        });

        ui.collapsing("Import graph6", |ui| {
            ui.label(
                RichText::new("Paste one line of a .g6 file (e.g. from SourceCode/n6.g6).")
                    .small()
                    .weak(),
            );
            ui.text_edit_singleline(&mut self.g6_input);
            ui.horizontal(|ui| {
                ui.radio_value(&mut self.g6_side, Side::G, "into G");
                ui.radio_value(&mut self.g6_side, Side::H, "into H");
                if ui.button("Load").clicked() {
                    match from_graph6(&self.g6_input) {
                        Ok(graph) => {
                            let label = format!("g6:{}", self.g6_input.trim());
                            let view = match self.g6_side {
                                Side::G => &mut self.g,
                                Side::H => &mut self.h,
                            };
                            view.set_custom(graph, label);
                            self.status = "Loaded graph6 string.".into();
                        }
                        Err(msg) => self.status = format!("graph6 error: {msg}"),
                    }
                }
            });
        });
    }

    fn result_card(&mut self, ui: &mut Ui) {
        let Some(solution) = self.result.clone() else {
            return;
        };
        let stale = !self.result_is_current();

        egui::Frame::group(ui.style()).show(ui, |ui| {
            if stale {
                ui.label(
                    RichText::new("graphs changed since this result")
                        .color(Color32::from_rgb(0xFF, 0xC1, 0x07))
                        .small(),
                );
            }

            let headline = if solution.exact {
                format!("|G,H|₀ = {}", solution.value)
            } else {
                format!("|G,H|₀ ≤ {} (cancelled)", solution.value)
            };
            ui.label(RichText::new(headline).heading());

            let verdict = if solution.is_homomorphism() {
                RichText::new("a homomorphism G -> H exists").color(draw::PALETTE[2])
            } else if solution.exact {
                RichText::new(format!(
                    "no homomorphism: {} edge{} must go",
                    solution.value,
                    if solution.value == 1 { "" } else { "s" }
                ))
                .color(draw::BROKEN)
            } else {
                RichText::new("search incomplete — value is an upper bound").weak()
            };
            ui.label(verdict);

            ui.label(
                RichText::new(format!(
                    "{:.3}s   |E(G)| = {}   greedy χ(G) ≤ {}   |V(H)| = {}",
                    self.result_secs,
                    self.g.graph.edge_count(),
                    self.g.graph.greedy_colouring_bound(),
                    self.h.graph.n
                ))
                .small()
                .weak(),
            );

            // Concentration of this mapping: the busiest H-edge.
            if !stale {
                let loads = self.edge_loads();
                if let Some(max_load) = loads.values().copied().max() {
                    let note = if solution.is_homomorphism() {
                        "  (an upper bound for γ(G,H))"
                    } else {
                        ""
                    };
                    ui.label(
                        RichText::new(format!(
                            "busiest H-edge carries {max_load} G-edge{}{note}",
                            if max_load == 1 { "" } else { "s" }
                        ))
                        .small(),
                    );
                }
            }

            ui.horizontal(|ui| {
                if ui.button("Copy mapping").clicked() {
                    ui.ctx().copy_text(mapping_text(&solution));
                }
                if !solution.broken.is_empty() && ui.button("Copy removed edges").clicked() {
                    ui.ctx().copy_text(
                        solution
                            .broken
                            .iter()
                            .map(|(u, v)| format!("{u}-{v}"))
                            .collect::<Vec<_>>()
                            .join(", "),
                    );
                }
            });

            ui.collapsing("Mapping f: V(G) -> V(H)", |ui| {
                egui::ScrollArea::vertical()
                    .max_height(200.0)
                    .show(ui, |ui| {
                        egui::Grid::new("mapping_grid")
                            .striped(true)
                            .show(ui, |ui| {
                                for (u, &t) in solution.mapping.iter().enumerate() {
                                    ui.label(RichText::new(format!("{u}")).monospace());
                                    ui.label("->");
                                    ui.colored_label(
                                        palette(t),
                                        RichText::new(format!("{t}")).monospace(),
                                    );
                                    ui.end_row();
                                }
                            });
                    });
            });

            if !solution.broken.is_empty() {
                ui.collapsing(
                    format!("Edges to remove ({})", solution.broken.len()),
                    |ui| {
                        ui.label(
                            RichText::new(
                                solution
                                    .broken
                                    .iter()
                                    .map(|(u, v)| format!("{u}–{v}"))
                                    .collect::<Vec<_>>()
                                    .join("   "),
                            )
                            .monospace()
                            .small(),
                        );
                    },
                );
            }

            ui.collapsing("Colour legend (H-vertices)", |ui| {
                draw::colour_legend(ui, self.h.graph.n);
            });
        });
    }
}

/// Family combo + parameter spinners + rebuild controls for one graph.
fn graph_picker(ui: &mut Ui, title: &str, view: &mut GraphView) {
    ui.label(RichText::new(title).strong());

    let mut chosen = view.family_idx;
    egui::ComboBox::from_id_salt(title)
        .selected_text(catalog()[view.family_idx].name)
        .width(280.0)
        .show_ui(ui, |ui| {
            for (i, family) in catalog().iter().enumerate() {
                ui.selectable_value(&mut chosen, i, family.name)
                    .on_hover_text(family.note);
            }
        });
    if chosen != view.family_idx {
        view.set_family(chosen);
    }

    let specs = view.family().params;
    if !specs.is_empty() {
        let mut changed = false;
        ui.horizontal(|ui| {
            for (i, spec) in specs.iter().enumerate() {
                ui.label(spec.name);
                let response = ui.add(
                    egui::DragValue::new(&mut view.params[i])
                        .range(spec.min..=spec.max)
                        .speed(0.15),
                );
                changed |= response.changed();
            }
        });
        if changed {
            view.rebuild();
        }
    }

    ui.horizontal(|ui| {
        if ui
            .button("Reset")
            .on_hover_text("Rebuild from the family")
            .clicked()
        {
            view.rebuild();
        }
        if ui.button("Re-layout").clicked() {
            let kind = view.family().layout(&view.params);
            // Hand-edited graphs no longer match the family's structural layout.
            let kind = if view.edited {
                nonhom_param::LayoutKind::Spring
            } else {
                kind
            };
            view.relayout(kind);
        }
        ui.label(
            RichText::new(format!("{} v, {} e", view.graph.n, view.graph.edge_count()))
                .small()
                .weak(),
        );
    });

    if let Some(err) = &view.error {
        ui.label(RichText::new(err).color(draw::BROKEN).small());
    }
}

fn mapping_text(solution: &Solution) -> String {
    solution
        .mapping
        .iter()
        .enumerate()
        .map(|(u, t)| format!("{u} -> {t}"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn format_count(n: u64) -> String {
    match n {
        0..=9_999 => n.to_string(),
        10_000..=9_999_999 => format!("{:.1}k", n as f64 / 1e3),
        _ => format!("{:.2}M", n as f64 / 1e6),
    }
}

// ── Table tab ───────────────────────────────────────────────────────────────

impl App {
    fn table_tab(&mut self, ctx: &egui::Context) {
        egui::SidePanel::left("batch_controls")
            .resizable(true)
            .default_width(330.0)
            .show(ctx, |ui| {
                egui::ScrollArea::vertical().show(ui, |ui| {
                    ui.add_space(4.0);
                    ui.label(RichText::new("Sources (rows)").strong());
                    list_editor(ui, "src", &mut self.batch.sources);
                    if ui.button("+ current G").clicked() {
                        self.batch
                            .sources
                            .push((self.g.display_label(), self.g.graph.clone()));
                    }

                    ui.add_space(8.0);
                    ui.label(RichText::new("Targets (columns)").strong());
                    list_editor(ui, "tgt", &mut self.batch.targets);
                    if ui.button("+ current H").clicked() {
                        self.batch
                            .targets
                            .push((self.h.display_label(), self.h.graph.clone()));
                    }

                    ui.add_space(8.0);
                    ui.horizontal(|ui| {
                        if ui.button("Load README set").clicked() {
                            self.batch.sources = readme_sources();
                            self.batch.targets = readme_targets();
                        }
                        if ui.button("Clear").clicked() {
                            self.batch.sources.clear();
                            self.batch.targets.clear();
                        }
                    });

                    ui.add_space(8.0);
                    ui.horizontal(|ui| {
                        ui.label("Per-cell limit");
                        ui.add(
                            egui::DragValue::new(&mut self.batch.limit_secs)
                                .range(0.0..=600.0)
                                .suffix(" s")
                                .speed(0.5),
                        )
                        .on_hover_text("0 = no limit. Cut-short cells are shown as ≤ bound.");
                    });

                    let running = self.batch.job.as_ref().is_some_and(|job| !job.finished);
                    ui.horizontal(|ui| {
                        let can_run = !running
                            && !self.batch.sources.is_empty()
                            && !self.batch.targets.is_empty();
                        if ui
                            .add_enabled(can_run, egui::Button::new("Compute table"))
                            .clicked()
                        {
                            self.batch.job = Some(BatchJob::start(
                                self.batch.sources.clone(),
                                self.batch.targets.clone(),
                                self.batch.limit_secs,
                            ));
                            self.status = "Computing table…".into();
                        }
                        if ui
                            .add_enabled(running, egui::Button::new("Cancel"))
                            .clicked()
                            && let Some(job) = &self.batch.job
                        {
                            job.cancel();
                        }
                    });

                    if let Some(job) = &self.batch.job {
                        let fraction = if job.total == 0 {
                            0.0
                        } else {
                            job.done as f32 / job.total as f32
                        };
                        ui.add(
                            egui::ProgressBar::new(fraction)
                                .text(format!("{} / {}", job.done, job.total)),
                        );
                        ui.horizontal(|ui| {
                            if ui.button("Copy Markdown").clicked() {
                                ui.ctx().copy_text(job.to_markdown());
                            }
                            if ui.button("Copy CSV").clicked() {
                                ui.ctx().copy_text(job.to_csv());
                            }
                        });
                    }
                });
            });

        egui::CentralPanel::default().show(ctx, |ui| {
            let Some(job) = &self.batch.job else {
                ui.centered_and_justified(|ui| {
                    ui.label(
                        RichText::new(
                            "Add sources and targets on the left, then compute the |G,H|₀ table.",
                        )
                        .weak(),
                    );
                });
                return;
            };

            egui::ScrollArea::both().show(ui, |ui| {
                egui::Grid::new("batch_table")
                    .striped(true)
                    .spacing(egui::vec2(14.0, 4.0))
                    .show(ui, |ui| {
                        ui.label(RichText::new("G \\ H").strong().monospace());
                        for col in &job.cols {
                            ui.label(RichText::new(col).strong().monospace());
                        }
                        ui.end_row();

                        for (r, row) in job.rows.iter().enumerate() {
                            ui.label(RichText::new(row).monospace());
                            for c in 0..job.cols.len() {
                                match job.cells[r][c] {
                                    Some(cell) => {
                                        let text = if cell.exact {
                                            RichText::new(cell.value.to_string()).monospace()
                                        } else {
                                            RichText::new(format!("≤ {}", cell.value))
                                                .monospace()
                                                .color(Color32::from_rgb(0xFF, 0xC1, 0x07))
                                        };
                                        ui.label(text).on_hover_text(format!("{:.3}s", cell.secs));
                                    }
                                    None => {
                                        ui.label(RichText::new("—").monospace().weak());
                                    }
                                }
                            }
                            ui.end_row();
                        }
                    });
            });
        });
    }
}

/// A removable list of named graphs.
fn list_editor(ui: &mut Ui, id: &str, entries: &mut Vec<(String, Graph)>) {
    let mut remove = None;
    for (i, (label, graph)) in entries.iter().enumerate() {
        ui.horizontal(|ui| {
            if ui
                .small_button("x")
                .on_hover_text("Remove from the list")
                .clicked()
            {
                remove = Some(i);
            }
            ui.label(
                RichText::new(format!("{label}  ({}v, {}e)", graph.n, graph.edge_count()))
                    .monospace()
                    .small(),
            );
        });
    }
    if let Some(i) = remove {
        entries.remove(i);
    }
    if entries.is_empty() {
        ui.label(RichText::new("(empty)").weak().small());
    }
    ui.push_id(id, |_| {});
}

/// The source graphs of the README's `|G,H|_0` table.
fn readme_sources() -> Vec<(String, Graph)> {
    vec![
        ("C5".into(), cycle(5)),
        ("C7".into(), cycle(7)),
        ("Petersen".into(), petersen()),
        ("Octahedron".into(), octahedron()),
        ("Grötzsch".into(), mycielski(4)),
        ("Kneser(6,2)".into(), kneser(6, 2)),
        ("Icosahedron".into(), icosahedron()),
    ]
}

fn readme_targets() -> Vec<(String, Graph)> {
    vec![
        ("K2".into(), complete(2)),
        ("K3".into(), complete(3)),
        ("K4".into(), complete(4)),
        ("K5".into(), complete(5)),
        ("C5".into(), cycle(5)),
        ("Petersen".into(), petersen()),
    ]
}
