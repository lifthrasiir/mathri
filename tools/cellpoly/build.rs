// The oracle reads mathri's reference tables through tests/reftab.h itself, so that the
// approximation the tables are stored against is never written twice.
fn main() {
    println!("cargo:rerun-if-changed=shim.c");
    println!("cargo:rerun-if-changed=../../tests/reftab.h");
    println!("cargo:rerun-if-changed=../../tests/xzdec.h");
    cc::Build::new()
        .file("shim.c")
        .include("../../tests")
        .flag("-ffp-contract=off")
        .opt_level(2)
        .compile("reftab_shim");
}
