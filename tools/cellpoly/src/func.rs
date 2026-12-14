//! The functions: range reduction, output compensation and the C they print.
//!
//! A function's program on the inputs `ranges()` is
//!
//!     red = reduce(x)                     exact, the same in every rounding mode
//!     v   = c0 + r·(c1 + r·(c2 + …))      Horner's scheme in binary64, in the caller's mode
//!     y   = compensate(red, v)            in binary64, in the caller's mode
//!     return (float)y                     the hardware's conversion, in the caller's mode
//!
//! and every other input is a special case of the C. The generator finds `c1, …, cd` (with `c0`
//! fixed) so that this is the correctly rounded result in all four modes.

use crate::fp::{DD, Mode, add, mul};
use num_bigint::BigUint;

#[derive(Clone, Copy, Debug)]
pub struct Red {
    /// The reduced argument.
    pub r: f64,
    /// What the output compensation needs (for exp2f, `k` of `x = k/64 + r`).
    pub k: i32,
}

pub trait Func: Sync {
    /// The name of the binary32 function, and of its reference table.
    fn name(&self) -> &'static str;
    /// The half-open ranges of input words that the polynomial serves.
    fn ranges(&self) -> &'static [(u32, u32)];
    fn reduce(&self, x: f32) -> Red;
    fn compensate(&self, red: Red, v: f64, m: Mode) -> f64;
    /// The radius of the reduced domain: |r| < radius.
    fn radius(&self) -> f64;
    /// The fixed constant term.
    fn c0(&self) -> f64;
    /// A starting point for c1, …, cd.
    fn start(&self, deg: usize) -> Vec<f64>;
    /// A C program with these coefficients.
    fn emit_c(&self, coeffs: &[f64], header: &str) -> String;
}

/// `c0 + r·(c1 + r·(c2 + …))` in binary64 in mode `m`, as the C evaluates it (no FMA).
#[inline]
pub fn horner(c0: f64, c: &[f64], r: f64, m: Mode) -> f64 {
    let d = c.len();
    let mut p = c[d - 1];
    for k in (0..d - 1).rev() {
        p = add(mul(p, r, m), c[k], m);
    }
    add(mul(p, r, m), c0, m)
}

/// The same polynomial in double-double: its real value within about 2^-100 relative.
pub fn horner_dd(c0: f64, c: &[f64], r: f64) -> DD {
    let d = c.len();
    let mut p = DD::new(c[d - 1]);
    for k in (0..d - 1).rev() {
        p = p.mul_d(r).add(DD::new(c[k]));
    }
    p.mul_d(r).add(DD::new(c0))
}

/// `2^x` in binary32.
pub struct Exp2f {
    /// `T[j]`: 2^(j/64) rounded to nearest binary64.
    t: [f64; 64],
}

impl Exp2f {
    pub fn new() -> Exp2f {
        let mut t = [0f64; 64];
        for (j, tj) in t.iter_mut().enumerate() {
            *tj = exp2_64th(j as u32);
        }
        Exp2f { t }
    }
}

/// 2^(j/64) rounded to nearest binary64, decided exactly: with `t = M·2^-52` in `[1, 2)`, the
/// midpoint `(2M + 1)·2^-53` lies below 2^(j/64) exactly when `(2M + 1)^64 < 2^(j + 53·64)`
/// (2^(j/64) is irrational for 0 < j < 64, so it is never a midpoint).
fn exp2_64th(j: u32) -> f64 {
    if j == 0 {
        return 1.0;
    }
    let pow = BigUint::from(1u32) << (j as usize + 53 * 64);
    let below = |m: u64| BigUint::from(2 * m + 1).pow(64) < pow; // midpoint above M is below 2^(j/64)
    let mut m = (2f64.powf(j as f64 / 64.0) * 2f64.powi(52)) as u64;
    while below(m) {
        m += 1;
    }
    while !below(m - 1) {
        m -= 1;
    }
    m as f64 * 2f64.powi(-52)
}

/// The binary64 of 2^n, for -1022 ≤ n ≤ 1023.
fn pow2(n: i32) -> f64 {
    f64::from_bits(((1023 + n) as u64) << 52)
}

impl Func for Exp2f {
    fn name(&self) -> &'static str {
        "exp2f"
    }

    /// `-150 < x < 128`: below, 2^x lies under half the least subnormal (or is its midpoint at
    /// -150, which a tiny binary64 rounds to the same results in every mode); above, it overflows.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x0000_0000, 0x4300_0000), (0x8000_0000, 0xc316_0000)]
    }

    /// `k = trunc(64x)` (a conversion that truncates in every mode) and `r = x - k/64`, exact in
    /// every mode: `|r| < 1/64`, and for `k ≠ 0` x and k/64 lie within a factor 2 (Sterbenz).
    fn reduce(&self, x: f32) -> Red {
        let xd = x as f64;
        let k = (xd * 64.0) as i32;
        let r = xd - k as f64 * 0.015625;
        Red { r, k }
    }

    /// `y = T[k mod 64]·v·2^⌊k/64⌋`: one product in the caller's mode, then an exact scaling
    /// (2^x ≥ 2^-150 here, far from binary64's subnormals).
    fn compensate(&self, red: Red, v: f64, m: Mode) -> f64 {
        let j = (red.k & 63) as usize;
        let n = red.k >> 6;
        mul(self.t[j], v, m) * pow2(n)
    }

    fn radius(&self) -> f64 {
        0.015625
    }

    fn c0(&self) -> f64 {
        1.0
    }

    /// Taylor's coefficients of 2^r, (ln 2)^k / k!.
    fn start(&self, deg: usize) -> Vec<f64> {
        let ln2 = std::f64::consts::LN_2;
        let mut c = Vec::with_capacity(deg);
        let mut t = 1.0;
        for k in 1..=deg {
            t *= ln2 / k as f64;
            c.push(t);
        }
        c
    }

    fn emit_c(&self, coeffs: &[f64], header: &str) -> String {
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* T[j] = 2^(j/64), rounded to nearest. */\n";
        s += "static const double mathri_cellpoly_exp2f_T[64] = {\n";
        for row in self.t.chunks(3) {
            s += "   ";
            for t in row {
                s += &format!(" {},", hexf(*t));
            }
            s += "\n";
        }
        s += "};\n\n";
        s += "float mathri_cellpoly_exp2f(float x) {\n";
        s += "  /* NaN, x >= 128 (+inf exact, otherwise an overflow in the caller's mode) */\n";
        s += "  if (!(x < 128.0f)) {\n";
        s += "    if (x != x || x == (float)INFINITY) return x + x;\n";
        s += "    volatile double big = 0x1p200;\n";
        s += "    return (float)big;\n";
        s += "  }\n";
        s += "  /* x <= -150: -inf exact, otherwise 2^x < 2^-150 (or = at -150), which rounds as 2^-200 */\n";
        s += "  if (x <= -150.0f) {\n";
        s += "    if (x == -(float)INFINITY) return 0.0f;\n";
        s += "    volatile double tiny = 0x1p-200;\n";
        s += "    return (float)tiny;\n";
        s += "  }\n";
        s += "  double xd = x;\n";
        s += "  int k = (int)(xd * 64.0);       /* truncation, the same in every mode */\n";
        s += "  double r = xd - k * 0.015625;   /* exact in every mode, |r| < 1/64 */\n";
        let d = coeffs.len();
        s += &format!("  double p = {};\n", hexf(coeffs[d - 1]));
        for k in (0..d - 1).rev() {
            s += &format!("  p = p * r + {};\n", hexf(coeffs[k]));
        }
        s += &format!("  p = p * r + {};\n", hexf(self.c0()));
        s += "  double y = mathri_cellpoly_exp2f_T[k & 63] * p;\n";
        s += "  uint64_t sb = (uint64_t)(1023 + (k >> 6)) << 52; /* 2^floor(k/64), k >> 6 arithmetic */\n";
        s += "  double sc;\n";
        s += "  memcpy(&sc, &sb, 8);\n";
        s += "  return (float)(y * sc);\n";
        s += "}\n";
        s
    }
}

/// C99's `%a` for a finite nonzero binary64 (normal).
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

    #[test]
    fn table() {
        // 2^(1/2) and 2^(1/64), rounded to nearest
        assert_eq!(exp2_64th(32), std::f64::consts::SQRT_2);
        assert_eq!(hexf(exp2_64th(1)), "0x1.02c9a3e778061p+0");
    }

    #[test]
    fn hex() {
        assert_eq!(hexf(1.0), "0x1p+0");
        assert_eq!(hexf(-0.75), "-0x1.8p-1");
        assert_eq!(hexf(std::f64::consts::LN_2), "0x1.62e42fefa39efp-1");
    }

    #[test]
    fn reduction() {
        let f = Exp2f::new();
        for &x in &[
            0.0f32, -0.0, 1.0, -1.0, 0.01, -0.01, 127.99, -149.99, 1e-30, -1e-30,
        ] {
            let red = f.reduce(x);
            assert!(red.r.abs() < 0.015625);
            assert_eq!(red.k as f64 / 64.0 + red.r, x as f64);
        }
    }
}
