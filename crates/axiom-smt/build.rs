//! Passes the linker script that places the primary SAT propagation function to every binary.

use std::env;
use std::path::Path;

const SCRIPT: &str = "hot-text.ld";

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed={SCRIPT}");
    let linux = env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux");
    // GNU ld and LLD merge an `INSERT` script into their default layout; gold and mold fail the link on it.
    if linux {
        let manifest = env::var("CARGO_MANIFEST_DIR").expect("Cargo sets the manifest directory");
        println!(
            "cargo::rustc-link-arg-bins=-Wl,-T,{}",
            Path::new(&manifest).join(SCRIPT).display()
        );
    }
}
