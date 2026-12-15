// Cargo build script for the Specie desktop wallet shell.
// Runs the Tauri build step, which generates the context embedded by the application.

fn main() {
    tauri_build::build()
}
