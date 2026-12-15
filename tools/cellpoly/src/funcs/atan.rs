//! The family `atan`: atanf, asinf and acosf.
//!
//! `atanf`, in the caller's mode m, with `a = |x|` (docs/atanf.md, "CellPoly"):
//!
//!     |x| < 2^-12:   (float)(x·(1 - 2^-26))          exact, strictly inside the cell of atan x
//!     i  = clamp(bits(a)/2^19 - 1935, 0, 193)        0: a < 2^-6; 193: a ≥ 64; else binade and
//!                                                    top 4 bits of a ∈ [2^-6, 64)
//!     h  = (a - c_i)/(1 + a·c_i)   (i < 193)         a - c_i and a·c_i exact, two roundings
//!     h  = -1/a                    (i = 193)          one rounding
//!     q  = h²·(c2 + h²·(c4 + h²·c6))                 Horner's scheme
//!     y  = T_i + (h + h·q)                           T_i = RN(atan c_i), T_193 = RN(π/2)
//!     return (float)(±y)                             the sign of x
//!
//! `c_0 = 0`, `c_i = 2^e·(1 + (2j + 1)/32 + 2^-28)` for the binade `2^e` and the top four bits `j`
//! of the significand: 29 significant bits, so `a·c_i` (24 + 29 bits) and `a - c_i` are exact, and
//! `a ≠ c_i`, so `h ≠ 0`. `|h| ≤ 1/64` everywhere. The compensation is `Q = T + h·(1 + P(h))`,
//! `P(h) = c2·h² + c4·h⁴ + c6·h⁶ ≈ atan(h)/h - 1`, i.e. `s = ±h`, `a = T/h + 1`: the polynomial's
//! absolute error is relative to `h`, which is at most `Q` (and about `Q` below 2^-6).
//!
//! `asinf` and `acosf` run the same kernel on a binary64 `t` (docs/atanf.md, "CellPoly"), with
//! `a = |x|`, all in the caller's mode m:
//!
//!     s  = √(1 - a·a)                                a·a exact; two roundings
//!     t  = a/s (asin),  t = s/a (acos)               one more
//!     i  = clamp(bits64(t)/2^48 - 16271, 0, 193)     the same slots as atanf's
//!     h  = (t - c_i)/(1 + t·c_i), or -1/t            t - c_i exact (Sterbenz), three roundings
//!     y  = ±(T_i + (h + h·q))                        asin: the sign of x
//!     y  = T_i + (h + h·q),  x > 0                   acos
//!     y  = Tn_i - (h + h·q), x < 0                   acos, Tn_i = RN(π - atan c_i)
//!
//! asin x = atan(x/√(1 - x²)) and acos x = atan(√(1 - x²)/x) (x > 0), π - atan(√(1 - x²)/|x|)
//! (x < 0). `t` is not exact, so `y` depends on the mode through it: the rows of each mode are
//! the program's own, and the axiom's margin is `2^-49` (`t`'s error is up to `2.5·2^-52`
//! relative in the directed modes). Specials: asin: `|x| < 2^-12` gives `x·(1 + 2^-26)`, `±1`
//! gives `±RN(π/2)`; acos: `±0` gives `RN(π/2)`, `1` gives `+0`, `-1` gives `RN(π)`; outside
//! `[-1, 1]` a NaN.

use crate::fp::{DD, Mode, add, mul, sub, two_prod};
use crate::func::{Affine, Eps, Func, Powers, Red, hexf, horner_c};

/// The function `name` of this family (atanf, asinf, acosf), or None if it is not written yet.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "atanf" => Some(Box::new(Atanf::new())),
        "asinf" => Some(Box::new(Arcf::new(false))),
        "acosf" => Some(Box::new(Arcf::new(true))),
        _ => None,
    }
}

/// π in double-double.
pub const PI: DD = DD {
    hi: 3.141592653589793,
    lo: 1.2246467991473532e-16,
};

/// π/2 in double-double: `0x1.921fb54442d18p0 + 0x1.1a62633145c07p-54`.
pub const PI2: DD = DD {
    hi: 1.5707963267948966,
    lo: 6.123233995736766e-17,
};

/// The rounding in mode `m` of a value whose rounding to nearest is `s` and whose error against it
/// has the sign `e` (never a tie: quotients and square roots of binary64 values are no midpoints).
fn dir(s: f64, e: f64, m: Mode) -> f64 {
    let up = match m {
        Mode::RN | Mode::RA => return s,
        Mode::RD => false,
        Mode::RU => true,
        Mode::RZ => s < 0.0,
        Mode::AW => s > 0.0,
    };
    if up && e > 0.0 {
        s.next_up()
    } else if !up && e < 0.0 {
        s.next_down()
    } else {
        s
    }
}

/// `a / b` rounded in mode `m` (no underflow): the remainder `a - q·b` is exact by FMA.
pub fn div(a: f64, b: f64, m: Mode) -> f64 {
    let q = a / b;
    let r = (-q).mul_add(b, a);
    dir(q, if b > 0.0 { r } else { -r }, m)
}

/// `√a` rounded in mode `m`: `a - s²` is exact by FMA.
pub fn sqrt(a: f64, m: Mode) -> f64 {
    let s = a.sqrt();
    dir(s, (-s).mul_add(s, a), m)
}

/// `x / y` in double-double, within about 2^-104 relative.
pub fn dd_div(x: DD, y: DD) -> DD {
    let q1 = x.hi / y.hi;
    let r = x.sub(y.mul_d(q1));
    let q2 = r.hi / y.hi;
    DD::new(q1).add(DD::new(q2))
}

/// atan z for |z| ≤ 1/32, in double-double, by its Taylor series (to 2^-110).
pub fn atan_small_dd(z: DD) -> DD {
    let z2 = z.mul(z);
    let mut sum = DD::new(0.0);
    let mut p = z;
    for n in 0..24 {
        let t = p.div_d((2 * n + 1) as f64);
        sum = if n % 2 == 0 { sum.add(t) } else { sum.sub(t) };
        p = p.mul(z2);
        if p.hi.abs() < 1e-40 {
            break;
        }
    }
    sum
}

/// atan c for a binary64 `c ≥ 0`, in double-double: Euler's series
/// `atan x = x/(1+x²)·Σ (2n)!!/(2n+1)!!·(x²/(1+x²))^n` for x ≤ 1, `π/2 - atan(1/c)` above.
pub fn atan_dd(c: f64) -> DD {
    if c > 1.0 {
        let inv = DD::new(1.0).div_d(c);
        return PI2.sub(atan_euler(inv));
    }
    atan_euler(DD::new(c))
}

fn atan_euler(x: DD) -> DD {
    let x2 = x.mul(x);
    let d = DD::new(1.0).add(x2);
    let y = dd_div(x2, d);
    let mut sum = DD::new(0.0);
    let mut term = DD::new(1.0);
    for n in 0..400 {
        sum = sum.add(term);
        term = term.mul(y).mul_d((2 * n + 2) as f64).div_d((2 * n + 3) as f64);
        if term.hi < 1e-40 {
            break;
        }
    }
    dd_div(x, d).mul(sum)
}

/// Number of entries: 0 (`c = 0`), 1..=192 (12 binades, 16 each), 193 (`c = ∞`).
pub const NT: usize = 194;
/// The word of `2^-6` shifted right by 19, less one: the index is `bits(a)/2^19 - BASE`.
pub const BASE: i64 = 1935;

/// `c_i` (0 at the ends).
pub fn atan_c(i: usize) -> f64 {
    if i == 0 || i == NT - 1 {
        return 0.0;
    }
    let e = ((i - 1) / 16) as i32 - 6;
    let j = ((i - 1) % 16) as f64;
    (1.0 + (2.0 * j + 1.0) / 32.0 + 2f64.powi(-28)) * 2f64.powi(e)
}

/// The table index of a = |x| (a binary32 ≥ 0).
pub fn atan_index(a: f32) -> usize {
    let i = (a.to_bits() >> 19) as i64 - BASE;
    i.clamp(0, NT as i64 - 1) as usize
}

/// The error model: `|y - Q| ≤ REL·|Q| + ABS·|h|` (`ABS` only where the reduction rounds).
pub const REL: f64 = 17.0 / 72057594037927936.0; // 17·2^-56
pub const ABS: f64 = 1.0 / 562949953421312.0; // 2^-49
/// How far from `atan(h)/h - 1` the rows let P go (and the LP's unit): 2^-56.
pub const BAND: f64 = 1.0 / 72057594037927936.0;

/// `atanf`.
pub struct Atanf {
    c: [f64; NT],
    t: [f64; NT],
    t_dd: [DD; NT],
}

impl Atanf {
    pub fn new() -> Atanf {
        let mut c = [0f64; NT];
        let mut t = [0f64; NT];
        let mut t_dd = [DD::new(0.0); NT];
        for i in 0..NT {
            c[i] = atan_c(i);
            t_dd[i] = if i == NT - 1 { PI2 } else { atan_dd(c[i]) };
            t[i] = t_dd[i].to_f64();
        }
        Atanf { c, t, t_dd }
    }

    /// The reduction of a = |x| in mode m: (h, i).
    fn red_abs(&self, a: f32, m: Mode) -> (f64, usize) {
        let i = atan_index(a);
        let ad = a as f64;
        let h = if i == NT - 1 {
            div(-1.0, ad, m)
        } else {
            let c = self.c[i];
            div(sub(ad, c, m), add(1.0, mul(ad, c, m), m), m)
        };
        (h, i)
    }

    /// The exact reduced argument of a = |x| in double-double.
    fn h_exact(&self, a: f32, i: usize) -> DD {
        let ad = a as f64;
        if i == NT - 1 {
            return DD::new(-1.0).div_d(ad);
        }
        let c = self.c[i];
        let num = ad - c; // exact
        let (p, pe) = two_prod(ad, c);
        let den = DD::new(1.0).add(DD { hi: p, lo: pe });
        dd_div(DD::new(num), den)
    }
}

fn sgn(x: f32) -> f64 {
    if x.is_sign_negative() { -1.0 } else { 1.0 }
}

impl Func for Atanf {
    fn name(&self) -> &'static str {
        "atanf"
    }

    /// `2^-12 ≤ |x| < ∞`, both signs.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3980_0000, 0x7f80_0000), (0xb980_0000, 0xff80_0000)]
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let (h, i) = self.red_abs(x.abs(), m);
        Red::new(h, i as i64)
    }

    fn radius(&self) -> f64 {
        0.015625
    }

    fn powers(&self) -> Powers {
        Powers { first: 2, step: 2 }
    }

    /// Taylor's coefficients of atan(h)/h - 1.
    fn start(&self, deg: usize) -> Vec<f64> {
        (1..=deg / 2)
            .map(|k| {
                let v = 1.0 / (2 * k + 1) as f64;
                if k % 2 == 1 { -v } else { v }
            })
            .collect()
    }

    /// `±(T + (h + h·q))`.
    fn finish(&self, x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let h = red.r;
        let y = add(self.t[red.k as usize], add(h, mul(h, q, m), m), m);
        sgn(x) * y
    }

    /// `Q = ±(T + h·(1 + P)) = (±h)·(T/h + 1 + P)`.
    fn affine(&self, x: f32, red: Red) -> Affine {
        let h = red.r;
        Affine {
            s: sgn(x) * h,
            a: DD::new(self.t[red.k as usize]).div_d(h).add(DD::new(1.0)),
        }
    }

    fn eps(&self, _x: f32, red: Red) -> Eps {
        Eps {
            rel: REL,
            abs: if red.k == 0 { 0.0 } else { ABS * red.r.abs() },
        }
    }

    /// The criterion's interval, cut to within `BAND` of `atan(h)/h - 1` where that leaves some of
    /// it: in these units most rows are wide (`|h|` is far below `|Q|` off the first entry), and
    /// the band keeps P near the function, as the proof's bound on `|P - ideal|` needs.
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let id = self.ideal(red.r);
        let (blo, bhi) = (id.sub(DD::new(BAND)), id.add(DD::new(BAND)));
        let (l2, h2) = (if lo.lt(blo) { blo } else { lo }, if bhi.lt(hi) { bhi } else { hi });
        if l2.lt(h2) { (l2, h2) } else { (lo, hi) }
    }

    /// Hard below 2.5 times the error model: within the axiom's margin `2^-50·f(x)`.
    fn hard_factor(&self) -> f64 {
        2.5
    }

    fn unit(&self) -> f64 {
        BAND
    }

    /// `(atan|x| - T)/h - 1`.
    fn target(&self, x: f32, red: Red) -> DD {
        let i = red.k as usize;
        let a = x.abs();
        let f = self.t_dd[i].add(atan_small_dd(self.h_exact(a, i)));
        f.sub(DD::new(self.t[i])).div_d(red.r).sub(DD::new(1.0))
    }

    fn ideal(&self, r: f64) -> DD {
        atan_small_dd(DD::new(r)).div_d(r).sub(DD::new(1.0))
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* c_i: 0, then 2^e·(1 + (2j + 1)/32 + 2^-28) for the binade 2^e of |x| and the top four bits j of\n * its significand, e = -6..5; T_i = RN(atan c_i), and T_193 = RN(pi/2). */\n";
        for (name, v) in [("C", &self.c), ("T", &self.t)] {
            s += &format!("static const double mathri_cellpoly_atanf_{name}[{NT}] = {{\n");
            for row in v.chunks(3) {
                s += "   ";
                for t in row {
                    s += &format!(" {},", hexf(*t));
                }
                s += "\n";
            }
            s += "};\n\n";
        }
        if !exc.is_empty() {
            s += "/* The exceptions: inputs and a binary64 inside the cell of atan(x) on the 25-bit grid. */\n";
            s += &format!(
                "static const uint32_t mathri_cellpoly_atanf_EX[{}] = {{",
                exc.len()
            );
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!(
                "static const double mathri_cellpoly_atanf_EZ[{}] = {{",
                exc.len()
            );
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += "float mathri_cellpoly_atanf(float x) {\n";
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        s += "  /* |x| < 2^-12: x(1 - 2^-26), exact, inside the cell of atan(x) (and ±0 at ±0) */\n";
        s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.ffffff8p-1);\n";
        s += "  if (ax >= 0x7f800000) {\n";
        s += "    if (ax == 0x7f800000) {\n";
        s += "      volatile double p = 0x1.921fb54442d18p+0; /* RN(pi/2), inside the cell of pi/2 */\n";
        s += "      return (float)(ux >> 31 ? -p : p);\n";
        s += "    }\n";
        s += "    return x + x;\n";
        s += "  }\n";
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += "    if (ux == mathri_cellpoly_atanf_EX[i]) return (float)mathri_cellpoly_atanf_EZ[i];\n";
        }
        s += "  uint32_t ua = ax;\n";
        s += "  float af;\n";
        s += "  memcpy(&af, &ua, 4);\n";
        s += "  double a = af;\n";
        s += &format!("  int i = (int)(ax >> 19) - {BASE};\n");
        s += "  i = i < 0 ? 0 : i;\n";
        s += &format!("  i = i > {} ? {} : i;\n", NT - 1, NT - 1);
        s += "  double c = mathri_cellpoly_atanf_C[i];\n";
        s += &format!("  int big = i == {};\n", NT - 1);
        s += "  double num = a - c, nb = -1.0;           /* exact */\n";
        s += "  double den = 1.0 + a * c;                /* a·c exact */\n";
        s += "  num = big ? nb : num;\n";
        s += "  den = big ? a : den;\n";
        s += "  double r = num / den;                    /* |r| <= 1/64 */\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  double y = mathri_cellpoly_atanf_T[i] + (r + r * q);\n";
        s += "  return (float)(ux >> 31 ? -y : y);\n";
        s += "}\n";
        s
    }
}

/// The index of a binary64 `t ≥ 0` in atanf's slots: `bits(t)/2^48 - 16271`, clamped.
pub const BASE64: i64 = 16271;

pub fn atan_index64(t: f64) -> usize {
    let i = (t.to_bits() >> 48) as i64 - BASE64;
    i.clamp(0, NT as i64 - 1) as usize
}

/// `√d` in double-double, for a double-double `d > 0`.
fn dd_sqrt(d: DD) -> DD {
    let s0 = d.hi.sqrt();
    let (p, pe) = two_prod(s0, s0);
    let r = d.sub(DD { hi: p, lo: pe });
    DD::new(s0).add(DD::new(r.hi / (2.0 * s0)))
}

/// `asinf` (`acos = false`) and `acosf` (`acos = true`).
pub struct Arcf {
    acos: bool,
    c: [f64; NT],
    t: [f64; NT],
    t_dd: [DD; NT],
    /// `RN(π - atan c_i)` (acos, x < 0).
    tn: [f64; NT],
}

impl Arcf {
    pub fn new(acos: bool) -> Arcf {
        let a = Atanf::new();
        let mut tn = [0f64; NT];
        for i in 0..NT {
            tn[i] = PI.sub(a.t_dd[i]).to_f64();
        }
        Arcf {
            acos,
            c: a.c,
            t: a.t,
            t_dd: a.t_dd,
            tn,
        }
    }

    fn fname(&self) -> &'static str {
        if self.acos { "acosf" } else { "asinf" }
    }

    /// `t` in mode m, from a = |x|.
    fn t_of(&self, a: f32, m: Mode) -> f64 {
        let ad = a as f64;
        let d = sub(1.0, ad * ad, m);
        let s = sqrt(d, m);
        if self.acos { div(s, ad, m) } else { div(ad, s, m) }
    }

    /// The exact `t` in double-double.
    fn t_exact(&self, a: f32) -> DD {
        let ad = a as f64;
        let (p, pe) = two_prod(ad, ad);
        let s = dd_sqrt(DD::new(1.0).sub(DD { hi: p, lo: pe }));
        if self.acos {
            dd_div(s, DD::new(ad))
        } else {
            dd_div(DD::new(ad), s)
        }
    }

    /// `(h, i)` from t in mode m.
    fn red_t(&self, t: f64, m: Mode) -> (f64, usize) {
        let i = atan_index64(t);
        let h = if i == NT - 1 {
            div(-1.0, t, m)
        } else {
            let c = self.c[i];
            div(sub(t, c, m), add(1.0, mul(t, c, m), m), m)
        };
        (h, i)
    }

    /// `h` exact for the exact t, at the slot i, in double-double.
    fn h_exact(&self, t: DD, i: usize) -> DD {
        if i == NT - 1 {
            return dd_div(DD::new(-1.0), t);
        }
        let c = self.c[i];
        dd_div(t.sub(DD::new(c)), DD::new(1.0).add(t.mul_d(c)))
    }

    /// acos with x < 0: `y = Tn - (h + h·q)`.
    fn neg_branch(&self, x: f32) -> bool {
        self.acos && x.is_sign_negative()
    }
}

impl Func for Arcf {
    fn name(&self) -> &'static str {
        self.fname()
    }

    /// asin: `2^-12 ≤ |x| < 1`; acos: `0 < |x| < 1`.
    fn ranges(&self) -> &'static [(u32, u32)] {
        if self.acos {
            &[(0x0000_0001, 0x3f80_0000), (0x8000_0001, 0xbf80_0000)]
        } else {
            &[(0x3980_0000, 0x3f80_0000), (0xb980_0000, 0xbf80_0000)]
        }
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let t = self.t_of(x.abs(), m);
        let (h, i) = self.red_t(t, m);
        assert!(h != 0.0, "{}: h = 0 at {x:e}", self.fname());
        Red::new(h, i as i64)
    }

    fn radius(&self) -> f64 {
        0.015625
    }

    fn powers(&self) -> Powers {
        Powers { first: 2, step: 2 }
    }

    fn start(&self, deg: usize) -> Vec<f64> {
        Atanf::new().start(deg)
    }

    /// asin: `±(T + (h + h·q))`; acos: `T + (h + h·q)` or `Tn + (-(h + h·q))`.
    fn finish(&self, x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let h = red.r;
        let i = red.k as usize;
        let v = add(h, mul(h, q, m), m);
        if self.acos {
            if x.is_sign_negative() { add(self.tn[i], -v, m) } else { add(self.t[i], v, m) }
        } else {
            sgn(x) * add(self.t[i], v, m)
        }
    }

    /// asin: `Q = (±h)·(T/h + 1 + P)`; acos, x < 0: `Q = Tn - h(1 + P) = (-h)·(-Tn/h + 1 + P)`.
    fn affine(&self, x: f32, red: Red) -> Affine {
        let h = red.r;
        let i = red.k as usize;
        if self.neg_branch(x) {
            Affine {
                s: -h,
                a: DD::new(-self.tn[i]).div_d(h).add(DD::new(1.0)),
            }
        } else {
            let s = if self.acos { h } else { sgn(x) * h };
            Affine {
                s,
                a: DD::new(self.t[i]).div_d(h).add(DD::new(1.0)),
            }
        }
    }

    fn eps(&self, _x: f32, red: Red) -> Eps {
        Eps {
            rel: REL,
            abs: if red.k == 0 { 0.0 } else { ABS * red.r.abs() },
        }
    }

    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let id = self.ideal(red.r);
        let (blo, bhi) = (id.sub(DD::new(BAND)), id.add(DD::new(BAND)));
        let (l2, h2) = (if lo.lt(blo) { blo } else { lo }, if bhi.lt(hi) { bhi } else { hi });
        if l2.lt(h2) { (l2, h2) } else { (lo, hi) }
    }

    /// Hard below 8 times the error model: within the axiom's margin `2^-49·f(x)`.
    fn hard_factor(&self) -> f64 {
        8.0
    }

    fn unit(&self) -> f64 {
        BAND
    }

    /// `(atan t - T)/h - 1`, or `(Tn - (π - atan t))/h - 1`, with the exact t.
    fn target(&self, x: f32, red: Red) -> DD {
        let i = red.k as usize;
        let te = self.t_exact(x.abs());
        let at = self.t_dd[i].add(atan_small_dd(self.h_exact(te, i)));
        // atan t - T_i (or Tn_i - (π - atan t) = atan t - (π - Tn_i)), the small difference first
        let d = if self.neg_branch(x) {
            at.sub(PI.sub(DD::new(self.tn[i])))
        } else {
            at.sub(DD::new(self.t[i]))
        };
        d.div_d(red.r).sub(DD::new(1.0))
    }

    fn ideal(&self, r: f64) -> DD {
        atan_small_dd(DD::new(r)).div_d(r).sub(DD::new(1.0))
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let f = self.fname();
        let mut s = String::new();
        s += header;
        s += "#include <math.h>\n#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* atanf's slots: c_i = 0, then 2^e·(1 + (2j + 1)/32 + 2^-28) for e = -6..5 and the top four\n * bits j of the significand; T_i = RN(atan c_i), T_193 = RN(pi/2)";
        s += if self.acos { "; Tn_i = RN(pi - atan c_i). */\n" } else { ". */\n" };
        let mut tabs = vec![("C", &self.c), ("T", &self.t)];
        if self.acos {
            tabs.push(("Tn", &self.tn));
        }
        for (name, v) in tabs {
            s += &format!("static const double mathri_cellpoly_{f}_{name}[{NT}] = {{\n");
            for row in v.chunks(3) {
                s += "   ";
                for t in row {
                    s += &format!(" {},", hexf(*t));
                }
                s += "\n";
            }
            s += "};\n\n";
        }
        if !exc.is_empty() {
            s += &format!("/* The exceptions: inputs and a binary64 inside the cell of {}(x) on the 25-bit grid. */\n", &f[..4]);
            s += &format!("static const uint32_t mathri_cellpoly_{f}_EX[{}] = {{", exc.len());
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!("static const double mathri_cellpoly_{f}_EZ[{}] = {{", exc.len());
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += &format!("float mathri_cellpoly_{f}(float x) {{\n");
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        if self.acos {
            s += "  if (ax >= 0x3f800000) {\n";
            s += "    if (ux == 0x3f800000) return 0.0f;\n";
            s += "    if (ux == 0xbf800000) {\n";
            s += "      volatile double p = 0x1.921fb54442d18p+1; /* RN(pi), inside the cell of pi */\n";
            s += "      return (float)p;\n";
            s += "    }\n";
            s += "    return (x - x) / (x - x);\n";
            s += "  }\n";
            s += "  if (ax == 0) {\n";
            s += "    volatile double p = 0x1.921fb54442d18p+0; /* RN(pi/2), inside the cell of pi/2 */\n";
            s += "    return (float)p;\n";
            s += "  }\n";
        } else {
            s += "  /* |x| < 2^-12: x(1 + 2^-26), exact, inside the cell of asin(x) (and ±0 at ±0) */\n";
            s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.0000004p+0);\n";
            s += "  if (ax >= 0x3f800000) {\n";
            s += "    if (ax == 0x3f800000) {\n";
            s += "      volatile double p = 0x1.921fb54442d18p+0; /* RN(pi/2), inside the cell of pi/2 */\n";
            s += "      return (float)(ux >> 31 ? -p : p);\n";
            s += "    }\n";
            s += "    return (x - x) / (x - x);\n";
            s += "  }\n";
        }
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += &format!("    if (ux == mathri_cellpoly_{f}_EX[i]) return (float)mathri_cellpoly_{f}_EZ[i];\n");
        }
        s += "  uint32_t ua = ax;\n";
        s += "  float af;\n";
        s += "  memcpy(&af, &ua, 4);\n";
        s += "  double a = af;\n";
        s += "  double s = sqrt(1.0 - a * a);            /* a·a exact */\n";
        s += if self.acos { "  double t = s / a;\n" } else { "  double t = a / s;\n" };
        s += "  uint64_t ut;\n";
        s += "  memcpy(&ut, &t, 8);\n";
        s += &format!("  int i = (int)(ut >> 48) - {BASE64};\n");
        s += "  i = i < 0 ? 0 : i;\n";
        s += &format!("  i = i > {} ? {} : i;\n", NT - 1, NT - 1);
        s += &format!("  double c = mathri_cellpoly_{f}_C[i];\n");
        s += &format!("  int big = i == {};\n", NT - 1);
        s += "  double num = t - c, nb = -1.0;           /* exact */\n";
        s += "  double den = 1.0 + t * c;\n";
        s += "  num = big ? nb : num;\n";
        s += "  den = big ? t : den;\n";
        s += "  double r = num / den;                    /* |r| <= 1/64 */\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  double v = r + r * q;\n";
        if self.acos {
            s += "  int neg = ux >> 31;\n";
            s += &format!("  double tt = neg ? mathri_cellpoly_{f}_Tn[i] : mathri_cellpoly_{f}_T[i];\n");
            s += "  v = neg ? -v : v;\n";
            s += "  return (float)(tt + v);\n";
        } else {
            s += &format!("  double y = mathri_cellpoly_{f}_T[i] + v;\n");
            s += "  return (float)(ux >> 31 ? -y : y);\n";
        }
        s += "}\n";
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::MODES;

    #[test]
    fn tables() {
        // atan 1 = π/4, atan(√3) = π/3 within DD
        let q = atan_dd(1.0).sub(PI2.mul_d(0.5));
        assert!(q.to_f64().abs() < 1e-31, "{q:?}");
        let s3 = 3f64.sqrt();
        let v = atan_dd(s3).sub(PI2.mul_d(2.0 / 3.0));
        assert!(v.to_f64().abs() < 1e-15);
        // the small series against Euler's
        for z in [0.01, -0.015, 0.001] {
            let d = atan_small_dd(DD::new(z)).sub(if z < 0.0 {
                atan_dd(-z).neg()
            } else {
                atan_dd(z)
            });
            assert!(d.to_f64().abs() < 1e-32, "{z} {d:?}");
        }
    }

    #[test]
    fn arc_reduction() {
        for acos in [false, true] {
            let f = Arcf::new(acos);
            let mut seed = 0x2345_6789_abcd_ef12u64;
            for _ in 0..100_000 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let w = 0x3980_0000 + (seed as u32) % (0x3f80_0000 - 0x3980_0000);
                let a = f32::from_bits(w);
                for m in MODES {
                    let t = f.t_of(a, m);
                    let (h, i) = f.red_t(t, m);
                    if i > 0 && i < NT - 1 {
                        assert_eq!(t - f.c[i], sub(t, f.c[i], Mode::RD));
                    }
                    assert!(h.abs() <= 1.0 / 64.0 + 1e-9, "{a} {m:?} {h}");
                    // t within 3·2^-52 of the exact one, the target near the ideal
                    let te = f.t_exact(a);
                    assert!(DD::new(t).sub(te).to_f64().abs() <= 3.0 * 2f64.powi(-52) * te.hi);
                    let red = Red::new(h, i as i64);
                    let x = if seed & 1 == 0 { a } else { -a };
                    let p = f.target(x, red);
                    // Q(target) = f(x)
                    let q = f.real(x, red, p).to_f64();
                    let fx = if acos { (x as f64).acos() } else { (x as f64).asin() };
                    assert!((q - fx).abs() <= 1e-15 * fx.abs(), "{x} {m:?} {q} {fx}");
                }
            }
        }
    }

    #[test]
    fn reduction() {
        let f = Atanf::new();
        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200_000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let w = 0x3980_0000 + (seed as u32) % (0x7f80_0000 - 0x3980_0000);
            let a = f32::from_bits(w);
            let i = atan_index(a);
            let ad = a as f64;
            if i > 0 && i < NT - 1 {
                // exact steps
                assert_eq!(ad - f.c[i], sub(ad, f.c[i], Mode::RD));
                assert_eq!(ad * f.c[i], mul(ad, f.c[i], Mode::RU));
                assert!(ad != f.c[i]);
            }
            for m in MODES {
                let (h, _) = f.red_abs(a, m);
                assert!(h.abs() <= 1.0 / 64.0, "{a} {m:?} {h}");
                let he = f.h_exact(a, i);
                assert!((DD::new(h).sub(he).to_f64()).abs() <= 2f64.powi(-51) * he.hi.abs());
            }
        }
    }
}
