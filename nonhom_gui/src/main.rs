//! Desktop front-end for the non-homomorphism parameter `|G,H|_0`.
//!
//! Run with: `cargo run --release`

// Don't pop up a console window alongside the GUI on Windows release builds.
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

mod app;
mod draw;
mod job;
mod view;

fn main() -> eframe::Result<()> {
    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_inner_size([1280.0, 820.0])
            .with_min_inner_size([900.0, 600.0])
            .with_title("Non-Homomorphism Explorer"),
        ..Default::default()
    };

    eframe::run_native(
        "Non-Homomorphism Explorer",
        options,
        Box::new(|cc| Ok(Box::new(app::App::new(cc)))),
    )
}
