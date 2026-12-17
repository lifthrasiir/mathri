//! The functions, one file per family, each behind the cargo feature of its name (all in
//! `default`). A family's file exports `new(name) -> Option<Box<dyn Func>>`, which gives the
//! function `name` of the family, or None while it is not written. This file maps every name to
//! its family once and for all, so that adding a function touches only its family's file, and a
//! build with `--no-default-features --features FAMILY` compiles only that family.

use crate::func::Func;

#[cfg(feature = "asinh")]
mod asinh;
#[cfg(feature = "atan")]
mod atan;
#[cfg(feature = "exp")]
mod exp;
#[cfg(feature = "exp2")]
mod exp2;
#[cfg(feature = "exp10")]
mod exp10;
#[cfg(feature = "log")]
mod log;
#[cfg(feature = "pi")]
mod pi;
#[cfg(feature = "sinh")]
mod sinh;
#[cfg(feature = "trig")]
mod trig;

/// The family (and cargo feature) of each function.
pub const FAMILIES: &[(&str, &[&str])] = &[
    ("exp2", &["exp2f"]),
    ("exp", &["expf"]),
    ("exp10", &["exp10f"]),
    ("log", &["logf", "log2f"]),
    ("sinh", &["sinhf", "coshf", "tanhf"]),
    ("trig", &["sinf", "cosf", "tanf"]),
    ("pi", &["sinpif", "cospif", "tanpif"]),
    ("atan", &["atanf", "asinf", "acosf"]),
    ("asinh", &["asinhf", "acoshf", "atanhf"]),
];

/// The function of this name, or why there is none.
pub fn by_name(name: &str) -> Result<Box<dyn Func>, String> {
    let Some(&(family, _)) = FAMILIES.iter().find(|(_, names)| names.contains(&name)) else {
        return Err(format!("no function {name}"));
    };
    let f: Option<Box<dyn Func>> = match family {
        #[cfg(feature = "exp2")]
        "exp2" => exp2::new(name),
        #[cfg(feature = "exp")]
        "exp" => exp::new(name),
        #[cfg(feature = "exp10")]
        "exp10" => exp10::new(name),
        #[cfg(feature = "log")]
        "log" => log::new(name),
        #[cfg(feature = "sinh")]
        "sinh" => sinh::new(name),
        #[cfg(feature = "trig")]
        "trig" => trig::new(name),
        #[cfg(feature = "pi")]
        "pi" => pi::new(name),
        #[cfg(feature = "atan")]
        "atan" => atan::new(name),
        #[cfg(feature = "asinh")]
        "asinh" => asinh::new(name),
        _ => {
            return Err(format!(
                "{name}: this build leaves out its family (cargo feature `{family}`)"
            ));
        }
    };
    f.ok_or_else(|| format!("{name}: not written yet (src/funcs/{family}.rs)"))
}
