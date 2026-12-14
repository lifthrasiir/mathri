//! What a function supplies to the generator: the trait [`Func`], and the helpers its
//! implementations share. The functions themselves live in `src/funcs/` (one file per family).
//!
//! A function's program, on the inputs of [`Func::ranges`] that are not [`Func::special`], is, in
//! the caller's rounding mode m (any of FloatLib's six, [`MODES`](crate::fp::MODES)):
//!
//!     red = reduce(x, m)          the reduced argument r (binary64) and whatever else the
//!                                 compensation needs; may depend on m, and need not be exact
//!     q   = poly(c, r, m)         the polynomial in binary64, in mode m (Horner's scheme by default)
//!     y   = finish(x, red, q, m)  the output compensation in binary64, in mode m
//!     return (float)y             the hardware's conversion, in mode m
//!
//! and every other input is a special case of the C. With `P` the real value of the polynomial
//! (`Σ ck·r^ek` with the binary64 coefficients and the binary64 r), the program's real result is
//! `Q = real(x, red, P)`, and its binary64 `y` is within the error model of `Q`:
//! `|y - Q| ≤ rel·|Q| + abs` ([`Eps`]; proved in Lean for the kernel). The generator finds the
//! coefficients such that every `y` the model allows lies in the open cell of f(x) between
//! consecutive binary32 values and midpoints (the 25-bit grid), for every input and every
//! reduction some mode takes. Then the program is correctly rounded in all six modes, with a proof
//! that needs no evaluation of the program per input (docs/cellpoly.md, "The criterion"). The
//! inputs too close to the grid for that ("hard" inputs) get exact rows from the program's own
//! arithmetic instead, or become exceptions that the C returns from a table.

// The helpers serve every family; a build with one family uses only some of them.
#![allow(dead_code)]

use crate::fp::{DD, Mode, add, mul};

/// One reduction of an input in one mode: the reduced argument and what the output compensation
/// needs. Two modes that give equal `Red`s count as one reduction (one row per input); give
/// different `Red`s when the compensation differs.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Red {
    /// The reduced argument at which the program evaluates the polynomial, the binary64 that the
    /// program computes in this mode (exactly that value: rows are keyed by it).
    pub r: f64,
    /// An integer for the compensation (exp2f: `k` of `x = k/64 + r`; a quadrant, a table index…).
    pub k: i64,
    /// A binary64 for the compensation, if the integer is not enough (e.g. the low part of a
    /// reduction that is not exact); 0 if unused.
    pub aux: f64,
}

impl Red {
    pub fn new(r: f64, k: i64) -> Red {
        Red { r, k, aux: 0.0 }
    }
}

/// The error model of the program's binary64 result `y` against its real result `Q`, in any mode:
/// `|y - Q| ≤ rel·|Q| + abs`. It is the kernel's error bound of the Lean proof (for exp2f,
/// `Mathri.Exp2.e2CPKer_spec`: `rel = 2^-51`, `abs = 0`), so it must cover the rounding errors of
/// the polynomial's evaluation and of the compensation in every mode, but not the error of the
/// polynomial against f, nor that of an inexact reduction: those are what the rows constrain.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Eps {
    pub rel: f64,
    pub abs: f64,
}

/// The real output compensation in the affine form `Q = s·(a + P)`, with `s ≠ 0` a binary64 and
/// `a` a double-double (exp2f: `s = te`, `a = 1`; a logarithm: `s = 1`, `a = k·ln 2 + log T[j]`;
/// `π/2 - P`: `s = -1`, `a = -π/2`). `s < 0` makes the compensation decreasing in P.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Affine {
    pub s: f64,
    pub a: DD,
}

impl Affine {
    /// `s·(a + p)`, in double-double.
    pub fn apply(self, p: DD) -> DD {
        // in this order, so that exp2f's rows stay what they were before the trait was general
        self.a
            .mul_d(self.s)
            .add(DD::new(self.s).mul_d(p.hi))
            .add(DD::new(self.s).mul_d(p.lo))
    }

    /// The interval of real `P` for which every `y` within `eps` of `Q = s·(a + P)` lies in the
    /// open `cell` `(lo, hi)` (whose ends have one sign): `Q - rel·|Q| - abs ≥ lo` and
    /// `Q + rel·|Q| + abs ≤ hi`. Empty (`lo > hi`) if the cell is too narrow.
    pub fn bounds(self, eps: Eps, (lo, hi): (f64, f64)) -> (DD, DD) {
        let (dlo, dhi) = if lo + hi > 0.0 {
            (1.0 - eps.rel, 1.0 + eps.rel)
        } else {
            (1.0 + eps.rel, 1.0 - eps.rel)
        };
        let shift = |v: f64, e: f64| {
            if e == 0.0 {
                DD::new(v)
            } else {
                DD::new(v).add(DD::new(e))
            }
        };
        let p_lo = shift(lo, eps.abs).div_d(self.s).div_d(dlo).sub(self.a);
        let p_hi = shift(hi, -eps.abs).div_d(self.s).div_d(dhi).sub(self.a);
        if self.s > 0.0 {
            (p_lo, p_hi)
        } else {
            (p_hi, p_lo)
        }
    }
}

/// The powers of r that the polynomial has: `first, first + step, …, deg` (the degree `--deg`),
/// one free coefficient each, which the linear program finds. exp2f: `first = 1, step = 1`
/// (`r·(c1 + r·(c2 + …))`); an odd function: `first = 1, step = 2` (`r·(c1 + r²·(c3 + …))`), or
/// `first = 3, step = 2` with the `r` term put into the compensation (`y = r + q`); a constant
/// term: `first = 0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Powers {
    pub first: u32,
    pub step: u32,
}

impl Powers {
    /// The exponents up to degree `deg`; `deg - first` must be a multiple of `step`.
    pub fn exps(self, deg: usize) -> Vec<u32> {
        let deg = deg as u32;
        assert!(
            self.step >= 1 && deg >= self.first && (deg - self.first) % self.step == 0,
            "degree {deg} is not first + k·step for {self:?}"
        );
        (self.first..=deg).step_by(self.step as usize).collect()
    }
}

/// The contract of a function. The methods with `x` and `red` describe the input `x` at the
/// reduction `red = reduce(x, m)` of some mode; the generator calls them for every distinct
/// reduction of x over the six modes.
pub trait Func: Sync {
    /// The name of the binary32 function (`exp2f`), which is also that of its reference table.
    fn name(&self) -> &'static str;

    /// The half-open ranges `[lo, hi)` of input words that the polynomial serves (words in
    /// unsigned order, so the negative inputs are a range of their own). Every word in them must
    /// be in the reference table. Everything else is a special case of the C, and not checked.
    fn ranges(&self) -> &'static [(u32, u32)];

    /// Inputs inside `ranges` that the C handles apart (e.g. where f(x) is exact: the criterion
    /// cannot hold there, as f(x) is on the grid, and the polynomial would have to hit it).
    /// They are neither sampled nor checked.
    fn special(&self, _x: f32) -> bool {
        false
    }

    /// The reduction of `x` in mode `m`, as the program computes it in that mode, with all its
    /// roundings ([`crate::fp`] has the binary64 operations in each mode). `red.r` must lie within
    /// [`radius`](Func::radius).
    fn reduce(&self, x: f32, m: Mode) -> Red;

    /// The radius R of the reduced domain, `|r| ≤ R`. The LP scales the coefficient of `r^e` by
    /// `R^-e`; a polynomial with a constant term or an asymmetric domain still uses one R.
    fn radius(&self) -> f64;

    /// The powers of r in the polynomial (default `r·(c1 + r·(c2 + …))`).
    fn powers(&self) -> Powers {
        Powers { first: 1, step: 1 }
    }

    /// A starting point for the coefficients up to degree `deg`, one per exponent of
    /// `powers().exps(deg)` (e.g. Taylor's). The LP moves them by small corrections only, so it
    /// should be within about 2^-20 of a solution.
    fn start(&self, deg: usize) -> Vec<f64>;

    /// The polynomial in binary64 in mode `m`, as the program evaluates it, with the coefficients
    /// `c` of `powers()`. The default is [`horner`]; [`horner_c`] prints the same in C. Override it
    /// (and the C) for another scheme; its real value is always [`poly_dd`].
    fn poly(&self, c: &[f64], r: f64, m: Mode) -> f64 {
        horner(self.powers(), c, r, m)
    }

    /// The output compensation in binary64 in mode `m`: the program's `y` from the polynomial's
    /// value `q`. It must be monotone in `q` for fixed `x` and `red`, increasing or decreasing as
    /// [`increasing`](Func::increasing) says (the exact rows of the hard inputs bisect on q).
    fn finish(&self, x: f32, red: Red, q: f64, m: Mode) -> f64;

    /// The real compensation `Q = s·(a + P)` at this input (see [`Affine`]). It gives the defaults
    /// of `real`, `bounds` and `increasing`; a compensation that is not affine in P (e.g.
    /// `-1/P`) overrides those three instead and leaves this one out.
    fn affine(&self, _x: f32, _red: Red) -> Affine {
        unimplemented!(
            "{}: give `affine`, or override `real`, `bounds` and `increasing`",
            self.name()
        )
    }

    /// The program's real result `Q` from the real value `p` of the polynomial (exactly what `finish`
    /// computes, without its roundings), in double-double. Monotone in p as `increasing` says.
    fn real(&self, x: f32, red: Red, p: DD) -> DD {
        self.affine(x, red).apply(p)
    }

    /// Whether `finish` and `real` increase with q and p at this input (`s > 0` by default).
    fn increasing(&self, x: f32, red: Red) -> bool {
        self.affine(x, red).s > 0.0
    }

    /// The error model of the program at this input, in every mode (see [`Eps`]). It must be the
    /// kernel's error bound that the Lean proof establishes, as the criterion is exactly what the
    /// proof checks per input: every `y` with `|y - Q| ≤ rel·|Q| + abs` lies in the cell.
    fn eps(&self, x: f32, red: Red) -> Eps;

    /// The interval `[lo, hi]` (double-double) of real `P(r)` for which every `y` that `eps`
    /// allows around `Q = real(x, red, P)` lies in the open `cell` of f(x). The rows of the LP.
    /// Default: [`Affine::bounds`].
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        self.affine(x, red).bounds(self.eps(x, red), cell)
    }

    /// The real P that makes `real(x, red, P) = f(x)` exactly, in double-double (within about
    /// 2^-100 relative): what the polynomial approximates at this input, tables' errors and an
    /// inexact reduction included. Used to tell hard inputs (with `real`, it gives f(x)), to
    /// decide the exceptions, and for the report.
    fn target(&self, x: f32, red: Red) -> DD;

    /// What the polynomial approximates at r without the tables' errors (exp2f: `2^r - 1`): only
    /// for the report of the polynomial's error, which the proof bounds.
    fn ideal(&self, r: f64) -> DD;

    /// Inputs whose f(x) lies within `hard_factor` times the error model (`rel·|f(x)| + abs`) of
    /// the grid are hard: they get exact rows per mode instead of the criterion's
    /// (`CELLPOLY_HARD` overrides it).
    fn hard_factor(&self) -> f64 {
        4.0
    }

    /// The unit U of the LP: the corrections to the coefficients are in units of `U/R^e`, and an
    /// exception is a hard input whose exact interval holds the target within `U/2` of an end.
    /// About the absolute accuracy P must reach, i.e. `rel·|a + P|` of the criterion.
    fn unit(&self) -> f64 {
        1.0 / (1u64 << 50) as f64
    }

    /// The C program with these coefficients (of `powers()`), the exceptions `exc` (input word,
    /// and a binary64 in the interior of the cell of f(x) to return, which rounds right in every
    /// mode; sorted by word), and `header` (a comment to put first).
    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String;
}

/// `r^e` in binary64 in mode `m`, by products from the left: `((r·r)·r)…`.
#[inline]
pub fn rpow(r: f64, e: u32, m: Mode) -> f64 {
    let mut p = r;
    for _ in 1..e {
        p = mul(p, r, m);
    }
    p
}

/// Horner's scheme in binary64 in mode `m`, no FMA: with `rs = r^step` and `rf = r^first` (by
/// [`rpow`]), `rf·(c1 + rs·(c2 + … + rs·cn))`, each product and sum rounded in m; no `rf` if
/// `first = 0`.
#[inline]
pub fn horner(pw: Powers, c: &[f64], r: f64, m: Mode) -> f64 {
    let n = c.len();
    let rs = rpow(r, pw.step, m);
    let mut t = c[n - 1];
    for k in (0..n - 1).rev() {
        t = add(c[k], mul(rs, t, m), m);
    }
    match pw.first {
        0 => t,
        f if f == pw.step => mul(rs, t, m),
        f => mul(rpow(r, f, m), t, m),
    }
}

/// The real value of the polynomial, `Σ ck·r^ek`, in double-double (within about 2^-100
/// relative): what the LP's rows constrain.
pub fn poly_dd(pw: Powers, c: &[f64], r: f64) -> DD {
    let n = c.len();
    let mut t = DD::new(c[n - 1]);
    for k in (0..n - 1).rev() {
        for _ in 0..pw.step {
            t = t.mul_d(r);
        }
        t = t.add(DD::new(c[k]));
    }
    for _ in 0..pw.first {
        t = t.mul_d(r);
    }
    t
}

/// The C of [`horner`] on the binary64 variable `r`, assigning `double q`, as statements indented
/// by two spaces. `r^step` is a variable `r2` (`r3`, …) when step > 1.
pub fn horner_c(pw: Powers, c: &[f64], r: &str) -> String {
    let prod = |e: u32| vec![r; e as usize].join(" * ");
    let mut s = String::new();
    let rs = if pw.step == 1 {
        r.to_string()
    } else {
        let v = format!("{r}{}", pw.step);
        s += &format!("  double {v} = {};\n", prod(pw.step));
        v
    };
    let n = c.len();
    if pw.first == pw.step {
        s += &format!("  double q = {rs} * {};\n", hexf(c[n - 1]));
        for k in (0..n - 1).rev() {
            s += &format!("  q = {rs} * ({} + q);\n", hexf(c[k]));
        }
    } else {
        s += &format!("  double q = {};\n", hexf(c[n - 1]));
        for k in (0..n - 1).rev() {
            s += &format!("  q = {} + {rs} * q;\n", hexf(c[k]));
        }
        if pw.first > 0 {
            s += &format!("  q = ({}) * q;\n", prod(pw.first));
        }
    }
    s
}

/// The binary64 of 2^n, for -1022 ≤ n ≤ 1023.
pub fn pow2(n: i32) -> f64 {
    f64::from_bits(((1023 + n) as u64) << 52)
}

/// C99's `%a` for a binary64 (normal, or zero).
pub fn hexf(x: f64) -> String {
    if x == 0.0 {
        return if x.is_sign_negative() {
            "-0x0p+0".into()
        } else {
            "0x0p+0".into()
        };
    }
    let b = x.to_bits();
    let sign = if b >> 63 != 0 { "-" } else { "" };
    let e = ((b >> 52) & 0x7ff) as i32;
    assert!(e != 0 && e != 0x7ff, "hexf: {x} is not a normal number");
    let mut m = format!("{:013x}", b & ((1u64 << 52) - 1));
    while m.ends_with('0') {
        m.pop();
    }
    let dot = if m.is_empty() {
        String::new()
    } else {
        format!(".{m}")
    };
    format!("{sign}0x1{dot}p{:+}", e - 1023)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::MODES;

    #[test]
    fn hex() {
        assert_eq!(hexf(1.0), "0x1p+0");
        assert_eq!(hexf(-0.75), "-0x1.8p-1");
        assert_eq!(hexf(std::f64::consts::LN_2), "0x1.62e42fefa39efp-1");
    }

    /// Horner's scheme against the real polynomial, for the forms of the doc.
    #[test]
    fn horner_forms() {
        let c = [0.5, -0.25, 0.125];
        let r: f64 = 0.01;
        for (pw, want) in [
            (
                Powers { first: 1, step: 1 },
                0.5 * r - 0.25 * r * r + 0.125 * r * r * r,
            ),
            (Powers { first: 0, step: 1 }, 0.5 - 0.25 * r + 0.125 * r * r),
            (
                Powers { first: 1, step: 2 },
                0.5 * r - 0.25 * r.powi(3) + 0.125 * r.powi(5),
            ),
            (
                Powers { first: 3, step: 2 },
                0.5 * r.powi(3) - 0.25 * r.powi(5) + 0.125 * r.powi(7),
            ),
            (
                Powers { first: 0, step: 2 },
                0.5 - 0.25 * r * r + 0.125 * r.powi(4),
            ),
        ] {
            let p = poly_dd(pw, &c, r).to_f64();
            assert!((p - want).abs() <= 1e-15 * want.abs(), "{pw:?}: {p} {want}");
            for m in MODES {
                let q = horner(pw, &c, r, m);
                assert!((q - p).abs() <= 1e-15 * p.abs(), "{pw:?} {m:?}: {q} {p}");
            }
        }
        assert_eq!(Powers { first: 1, step: 2 }.exps(7), vec![1, 3, 5, 7]);
        assert_eq!(Powers { first: 0, step: 1 }.exps(2), vec![0, 1, 2]);
    }

    #[test]
    fn horner_text() {
        let c = [1.0, 0.5];
        assert_eq!(
            horner_c(Powers { first: 1, step: 1 }, &c, "r"),
            "  double q = r * 0x1p-1;\n  q = r * (0x1p+0 + q);\n"
        );
        assert_eq!(
            horner_c(Powers { first: 3, step: 2 }, &c, "r"),
            "  double r2 = r * r;\n  double q = 0x1p-1;\n  q = 0x1p+0 + r2 * q;\n  q = (r * r * r) * q;\n"
        );
    }

    /// The affine bounds: the ends of the interval put `Q·(1 ± rel) ± abs` on the cell's ends,
    /// for either sign of the cell and of s.
    #[test]
    fn affine_bounds() {
        let eps = Eps {
            rel: 2f64.powi(-40),
            abs: 2f64.powi(-60),
        };
        for (s, cell) in [
            (3.0, (1.0, 1.0 + 2f64.powi(-24))),
            (-3.0, (1.0, 1.0 + 2f64.powi(-24))),
            (3.0, (-1.0 - 2f64.powi(-24), -1.0)),
            (-3.0, (-1.0 - 2f64.powi(-24), -1.0)),
        ] {
            let af = Affine {
                s,
                a: DD::new(0.25),
            };
            let (lo, hi) = af.bounds(eps, cell);
            assert!(lo.lt(hi));
            let (qa, qb) = (af.apply(lo).to_f64(), af.apply(hi).to_f64());
            let (qlo, qhi) = if qa < qb { (qa, qb) } else { (qb, qa) };
            let lo_end = qlo - eps.rel * qlo.abs() - eps.abs;
            let hi_end = qhi + eps.rel * qhi.abs() + eps.abs;
            assert!((lo_end - cell.0).abs() < 1e-15, "{s} {cell:?}: {lo_end}");
            assert!((hi_end - cell.1).abs() < 1e-15, "{s} {cell:?}: {hi_end}");
        }
    }
}
