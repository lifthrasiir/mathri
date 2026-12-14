//! The family `log`: logf, log2f. Not written yet.
//!
//! To add a function: implement [`Func`] for it here (the contract is in src/func.rs; exp2f in
//! src/funcs/exp2.rs is an example), and return it from `new` for its name. Build it alone with
//! `cargo build --no-default-features --features log` (run.sh: `CELLPOLY_FEATURES=log`).

use crate::func::Func;

/// The function `name` of this family (logf, log2f), or None if it is not written yet.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        _ => None,
    }
}
