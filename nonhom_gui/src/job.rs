//! Running the solver off the UI thread.
//!
//! The branch-and-bound search can run for minutes, so it never runs inside
//! `update()`. Both job types below own a worker thread, expose the best value
//! found so far, and can be cancelled from the UI.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use nonhom_param::{Graph, Progress, Solution, solve_in_background};

/// How often a batch worker checks its cell's clock and the cancel flag.
const POLL: Duration = Duration::from_millis(25);

// ── Single G → H search ─────────────────────────────────────────────────────

pub struct SolveJob {
    pub prog: Arc<Progress>,
    pub started: Instant,
    pub g_label: String,
    pub h_label: String,
    handle: Option<JoinHandle<Solution>>,
}

impl SolveJob {
    pub fn start(g: Graph, h: Graph, g_label: String, h_label: String) -> Self {
        let (prog, handle) = solve_in_background(g, h);
        SolveJob {
            prog,
            started: Instant::now(),
            g_label,
            h_label,
            handle: Some(handle),
        }
    }

    /// Returns the solution once the worker has finished; `None` while it runs.
    pub fn poll(&mut self) -> Option<Solution> {
        let done = self.handle.as_ref().is_some_and(|h| h.is_finished());
        if !done {
            return None;
        }
        self.handle.take().and_then(|h| h.join().ok())
    }

    pub fn cancel(&self) {
        self.prog.cancel();
    }

    pub fn elapsed(&self) -> Duration {
        self.started.elapsed()
    }
}

// ── Batch |G,H| table ───────────────────────────────────────────────────────

/// One computed cell of the table.
#[derive(Clone, Copy, Debug)]
pub struct Cell {
    pub value: u32,
    /// False when the per-cell time limit cut the search short, making `value`
    /// an upper bound rather than the exact parameter.
    pub exact: bool,
    pub secs: f64,
}

enum BatchMsg {
    Cell { row: usize, col: usize, cell: Cell },
    Finished,
}

/// A whole `|G,H|_0` table computed one cell at a time on a worker thread.
pub struct BatchJob {
    rx: mpsc::Receiver<BatchMsg>,
    cancel: Arc<AtomicBool>,
    pub rows: Vec<String>,
    pub cols: Vec<String>,
    pub cells: Vec<Vec<Option<Cell>>>,
    pub done: usize,
    pub total: usize,
    pub finished: bool,
    handle: Option<JoinHandle<()>>,
}

impl BatchJob {
    /// Starts computing `sources × targets`, giving each cell at most
    /// `limit_secs` (0 = no limit).
    pub fn start(
        sources: Vec<(String, Graph)>,
        targets: Vec<(String, Graph)>,
        limit_secs: f64,
    ) -> Self {
        let rows: Vec<String> = sources.iter().map(|(l, _)| l.clone()).collect();
        let cols: Vec<String> = targets.iter().map(|(l, _)| l.clone()).collect();
        let total = rows.len() * cols.len();
        let cells = vec![vec![None; cols.len()]; rows.len()];

        let (tx, rx) = mpsc::channel();
        let cancel = Arc::new(AtomicBool::new(false));
        let worker_cancel = Arc::clone(&cancel);

        let handle = std::thread::spawn(move || {
            'outer: for (row, (_, g)) in sources.iter().enumerate() {
                for (col, (_, h)) in targets.iter().enumerate() {
                    if worker_cancel.load(Ordering::Relaxed) {
                        break 'outer;
                    }
                    let cell = run_cell(g.clone(), h.clone(), limit_secs, &worker_cancel);
                    if tx.send(BatchMsg::Cell { row, col, cell }).is_err() {
                        break 'outer; // UI dropped the job
                    }
                }
            }
            let _ = tx.send(BatchMsg::Finished);
        });

        BatchJob {
            rx,
            cancel,
            rows,
            cols,
            cells,
            done: 0,
            total,
            finished: false,
            handle: Some(handle),
        }
    }

    /// Drains everything the worker has produced since the last frame.
    pub fn poll(&mut self) {
        while let Ok(msg) = self.rx.try_recv() {
            match msg {
                BatchMsg::Cell { row, col, cell } => {
                    self.cells[row][col] = Some(cell);
                    self.done += 1;
                }
                BatchMsg::Finished => {
                    self.finished = true;
                    if let Some(handle) = self.handle.take() {
                        let _ = handle.join();
                    }
                }
            }
        }
    }

    pub fn cancel(&self) {
        self.cancel.store(true, Ordering::Relaxed);
    }

    /// The table as a GitHub-flavoured Markdown table, matching the README style.
    pub fn to_markdown(&self) -> String {
        let mut out = String::from("| G \\ H |");
        for col in &self.cols {
            out.push_str(&format!(" {col} |"));
        }
        out.push_str("\n|---|");
        out.push_str(&"---|".repeat(self.cols.len()));
        out.push('\n');
        for (r, row) in self.rows.iter().enumerate() {
            out.push_str(&format!("| {row} |"));
            for c in 0..self.cols.len() {
                out.push_str(&format!(" {} |", cell_text(self.cells[r][c])));
            }
            out.push('\n');
        }
        out
    }

    pub fn to_csv(&self) -> String {
        let mut out = String::from("G\\H");
        for col in &self.cols {
            out.push_str(&format!(",{col}"));
        }
        out.push('\n');
        for (r, row) in self.rows.iter().enumerate() {
            out.push_str(row);
            for c in 0..self.cols.len() {
                out.push_str(&format!(",{}", cell_text(self.cells[r][c])));
            }
            out.push('\n');
        }
        out
    }
}

impl Drop for BatchJob {
    fn drop(&mut self) {
        // Don't leave a worker running against a table nobody is looking at.
        self.cancel();
    }
}

/// `≤ v` marks a cell whose search was cut short — the value is only a bound.
fn cell_text(cell: Option<Cell>) -> String {
    match cell {
        Some(c) if c.exact => c.value.to_string(),
        Some(c) => format!("≤ {}", c.value),
        None => "—".to_string(),
    }
}

/// Solves one cell, enforcing the per-cell time limit and the global cancel flag.
fn run_cell(g: Graph, h: Graph, limit_secs: f64, cancel: &AtomicBool) -> Cell {
    let started = Instant::now();
    let (prog, handle) = solve_in_background(g, h);

    while !handle.is_finished() {
        if cancel.load(Ordering::Relaxed) {
            prog.cancel();
        }
        if limit_secs > 0.0 && started.elapsed().as_secs_f64() > limit_secs {
            prog.cancel();
        }
        std::thread::sleep(POLL);
    }

    let secs = started.elapsed().as_secs_f64();
    match handle.join() {
        Ok(solution) => Cell {
            value: solution.value,
            exact: solution.exact,
            secs,
        },
        Err(_) => Cell {
            value: 0,
            exact: false,
            secs,
        },
    }
}
