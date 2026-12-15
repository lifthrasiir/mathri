//! The family `pi`: `sinpif`, `cospif`, `tanpif` (docs/pif.md, "CellPoly").
//!
//! The programs, in the caller's mode m, on `a = |x|` (binary64, exact):
//!
//!     s = a + 1.5·2^52, u = a - (s - 1.5·2^52)   k = s - 1.5·2^52 = ⌊a⌋ or ⌈a⌉, u exact, |u| < 1
//!     sinpif: r = 1/2 - |1/2 - |u||, sign = sign(x) ^ (k odd) ^ sign(u)   sin(πa) = ±sin(πr)
//!     cospif: v = 1/2 - |u|, r = |v|, sign = (k odd) ^ sign(v)            cos(πa) = ±sin(πr)
//!     q = c0 + r²·(c2 + … + r²·c2n)                  Horner's scheme in binary64, r² exact
//!     y = ±(r·q)                                      the sign put in exactly
//!
//! and for `tanpif`, on the halves:
//!
//!     s = 2a + 1.5·2^52, u = a - (s - 1.5·2^52)/2    k = ⌊2a⌋ or ⌈2a⌉, |u| < 1/2
//!     w = |u|, v = 1/2 - w, r = min(w, v)             tan(πa) = ±tan(πr) or ±1/tan(πr)
//!     recip = (k odd) ^ (w > v), sign = sign(x) ^ (k odd) ^ sign(u)
//!     q as above, now ≈ G(r) = tan(πr)·(1 - 4r²)/r (analytic up to |r| = 3/2)
//!     y = ±(recip ? d/(r·q) : (r·q)/d),  d = 1 - 4r² (one rounding)
//!
//! Every reduction is exact in every mode from `a = 2^-29` on (below, the C returns `x·π`); the
//! inputs where 2x (4x for tanpif) is an integer have exact results and are special cases. The
//! reduced argument and the sign do not depend on the mode: `⌊a⌋` and `⌈a⌉` give the same `r`.

use crate::fp::{DD, Mode, add, mul, sub};
use crate::func::{Affine, Eps, Func, Powers, Red, hexf, horner_c};

/// The function `name` of this family.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "sinpif" => Some(Box::new(Trig { cos: false })),
        "cospif" => Some(Box::new(Trig { cos: true })),
        "tanpif" => Some(Box::new(Tan)),
        _ => None,
    }
}

/// The shifter `1.5·2^52`: `a + SH` rounds `a < 2^51` to an integer in the mode of the sum.
const SH: f64 = 6755399441055744.0;

/// RN(π).
const PI_HI: f64 = std::f64::consts::PI;
/// π - PI_HI, rounded to nearest.
const PI_LO: f64 = 1.2246467991473532e-16;

/// `sin(πr)` and `cos(πr)` in double-double for `|r| ≤ 1/2`, by Taylor's series (within about
/// 2^-100).
fn sincospi_dd(r: f64) -> (DD, DD) {
    let t = DD::new(PI_HI).mul_d(r).add(DD::new(PI_LO).mul_d(r));
    let t2 = t.mul(t);
    // sin: Σ (-1)^n t^(2n+1)/(2n+1)!, cos: Σ (-1)^n t^(2n)/(2n)!; |t| ≤ 1.571, 30 terms
    let mut s = t;
    let mut ts = t;
    let mut c = DD::new(1.0);
    let mut tc = DD::new(1.0);
    for n in 1..=16 {
        ts = ts.mul(t2).div_d((2 * n) as f64 * (2 * n + 1) as f64).neg();
        tc = tc.mul(t2).div_d((2 * n - 1) as f64 * (2 * n) as f64).neg();
        s = s.add(ts);
        c = c.add(tc);
    }
    (s, c)
}

/// `a / b` in double-double (within about 2^-104 relative).
fn div_dd(a: DD, b: DD) -> DD {
    let q1 = a.hi / b.hi;
    let r = a.sub(b.mul_d(q1));
    let q2 = r.hi / b.hi;
    let r2 = r.sub(b.mul_d(q2));
    let q3 = r2.hi / b.hi;
    DD::new(q1).add(DD::new(q2)).add(DD::new(q3))
}

/// `a / b` rounded in mode `m` (no underflow). A quotient of binary64 values is never a midpoint
/// of binary64, so the ties to away round as to even.
fn div(a: f64, b: f64, m: Mode) -> f64 {
    let q = a / b;
    let e = (-q).mul_add(b, a); // a - q·b, exactly
    // the side of the exact quotient q + e/b against q
    let dir = if e == 0.0 {
        0
    } else if (e > 0.0) == (b > 0.0) {
        1
    } else {
        -1
    };
    let down = |q: f64| if dir < 0 { q.next_down() } else { q };
    let up = |q: f64| if dir > 0 { q.next_up() } else { q };
    match m {
        Mode::RN | Mode::RA => q,
        Mode::RD => down(q),
        Mode::RU => up(q),
        Mode::RZ => {
            if q > 0.0 {
                down(q)
            } else {
                up(q)
            }
        }
        Mode::AW => {
            if q > 0.0 {
                up(q)
            } else {
                down(q)
            }
        }
    }
}

/// `y` with its sign flipped if `neg`: exact in every mode.
fn signed(y: f64, neg: bool) -> f64 {
    if neg { -y } else { y }
}

/// Bit 0 of `Red::k`: the result is negative.
const NEG: i64 = 1;
/// Bit 1 of `Red::k` (tanpif): the result is `1/tan(πr)`.
const RECIP: i64 = 2;

/// The interpolant of `f` in `r²` at `n` Chebyshev nodes of `[0, R²]`, coefficients of
/// `1, r², r⁴, …`: a start near the best polynomial (Taylor's is too far for the first LP).
fn cheb_fit(n: usize, radius: f64, f: impl Fn(f64) -> f64) -> Vec<f64> {
    let s_max = radius * radius;
    let mut a = vec![vec![0f64; n + 1]; n];
    for (i, row) in a.iter_mut().enumerate() {
        let t = (std::f64::consts::PI * (i as f64 + 0.5) / n as f64).cos();
        let r = (s_max * (1.0 - t) / 2.0).sqrt();
        let s = r * r;
        let mut p = 1.0;
        for c in row.iter_mut().take(n) {
            *c = p;
            p *= s;
        }
        row[n] = f(r);
    }
    // Gaussian elimination with partial pivoting
    for k in 0..n {
        let piv = (k..n).max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs())).unwrap();
        a.swap(k, piv);
        for i in k + 1..n {
            let f = a[i][k] / a[k][k];
            for j in k..=n {
                a[i][j] -= f * a[k][j];
            }
        }
    }
    let mut c = vec![0f64; n];
    for k in (0..n).rev() {
        let mut v = a[k][n];
        for j in k + 1..n {
            v -= a[k][j] * c[j];
        }
        c[k] = v / a[k][k];
    }
    c
}

/// The C program's start: the word of x, the special inputs, and the exceptions.
fn c_head(name: &str, exc: &[(u32, f64)], header: &str) -> String {
    let mut s = String::new();
    s += header;
    s += "#include <math.h>\n#include <stdint.h>\n#include <string.h>\n\n";
    if !exc.is_empty() {
        s += "/* The exceptions: inputs and a binary64 inside the cell of f(x) on the 25-bit grid. */\n";
        s += &format!(
            "static const uint32_t mathri_cellpoly_{name}_EX[{}] = {{",
            exc.len()
        );
        for (i, (w, _)) in exc.iter().enumerate() {
            s += if i % 6 == 0 { "\n   " } else { "" };
            s += &format!(" 0x{w:08x},");
        }
        s += "\n};\n";
        s += &format!(
            "static const double mathri_cellpoly_{name}_EZ[{}] = {{",
            exc.len()
        );
        for (i, (_, z)) in exc.iter().enumerate() {
            s += if i % 3 == 0 { "\n   " } else { "" };
            s += &format!(" {},", hexf(*z));
        }
        s += "\n};\n\n";
    }
    s += "static inline float mathri_cellpoly_pif_f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }\n";
    s += "static inline uint64_t mathri_cellpoly_pif_b(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }\n";
    s += "static inline double mathri_cellpoly_pif_d(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }\n\n";
    s += &format!("float mathri_cellpoly_{name}(float x) {{\n");
    s += "  uint32_t ux;\n";
    s += "  memcpy(&ux, &x, 4);\n";
    s += "  uint32_t ax = ux & 0x7fffffff;\n";
    s
}

fn c_exc(name: &str, exc: &[(u32, f64)]) -> String {
    let mut s = String::new();
    if !exc.is_empty() {
        s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
        s += &format!(
            "    if (ux == mathri_cellpoly_{name}_EX[i]) return (float)mathri_cellpoly_{name}_EZ[i];\n"
        );
    }
    s
}

/// `sinpif` (`cos: false`) and `cospif` (`cos: true`).
pub struct Trig {
    cos: bool,
}

/// The kernel's error in every mode, relative (`Mathri.Pi.F32.CR.CellPoly` proves it).
pub const EPS_TRIG: f64 = 9.0 / (1u64 << 53) as f64;

/// How far the polynomial may stray from its ideal (`sin(πr)/r`, `G(r)`), relative: every row is
/// cut to it. The proof's bound for the inputs off the axiom's list is this plus the kernel's
/// error, which must stay below the axiom's margin `2^-49` (the criterion alone leaves the
/// polynomial free wherever the cells are wide).
pub const BAND_TRIG: f64 = 3.0 / (1u64 << 52) as f64;
pub const BAND_TAN: f64 = 2.0 / (1u64 << 52) as f64;

/// `(lo, hi)` cut to `ideal·(1 ± rel)` (`ideal > 0`).
fn band((lo, hi): (DD, DD), ideal: DD, rel: f64) -> (DD, DD) {
    let blo = ideal.mul_d(1.0 - rel);
    let bhi = ideal.mul_d(1.0 + rel);
    (if lo.lt(blo) { blo } else { lo }, if bhi.lt(hi) { bhi } else { hi })
}

impl Func for Trig {
    fn name(&self) -> &'static str {
        if self.cos { "cospif" } else { "sinpif" }
    }

    /// sinpif: `2^-29 ≤ |x| < 2^22` (below, `x·π`; from 2^22 on, every input is an integer or a
    /// half-integer). cospif: `2^-14 ≤ |x| < 2^22` (below, `cos(πx)` lies in the cell
    /// `(1 - 2^-25, 1)`).
    fn ranges(&self) -> &'static [(u32, u32)] {
        if self.cos {
            &[(0x3880_0000, 0x4a80_0000), (0xb880_0000, 0xca80_0000)]
        } else {
            &[(0x3100_0000, 0x4a80_0000), (0xb100_0000, 0xca80_0000)]
        }
    }

    /// Where 2x is an integer: f(x) is 0 or ±1.
    fn special(&self, x: f32) -> bool {
        let t = 2.0 * x as f64;
        t == t.floor()
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let a = (x as f64).abs();
        let s = add(a, SH, m);
        let k = sub(s, SH, m);
        let u = sub(a, k, m);
        let par = s.to_bits() & 1 == 1;
        let (r, neg) = if self.cos {
            let v = sub(0.5, u.abs(), m);
            (v.abs(), par ^ v.is_sign_negative())
        } else {
            let r = sub(0.5, sub(0.5, u.abs(), m).abs(), m);
            (r, x.is_sign_negative() ^ par ^ u.is_sign_negative())
        };
        Red::new(r, if neg { NEG } else { 0 })
    }

    fn radius(&self) -> f64 {
        0.5
    }

    fn powers(&self) -> Powers {
        Powers { first: 0, step: 2 }
    }

    fn start(&self, deg: usize) -> Vec<f64> {
        cheb_fit(deg / 2 + 1, 0.5, |r| self.ideal(r).to_f64())
    }

    /// `±(r·q)`.
    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        signed(mul(red.r, q, m), red.k & NEG != 0)
    }

    /// `Q = ±r·P`.
    fn affine(&self, _x: f32, red: Red) -> Affine {
        Affine {
            s: signed(red.r, red.k & NEG != 0),
            a: DD::new(0.0),
        }
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps {
            rel: EPS_TRIG,
            abs: 0.0,
        }
    }

    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        band(
            self.affine(x, red).bounds(self.eps(x, red), cell),
            self.ideal(red.r),
            BAND_TRIG,
        )
    }

    /// `sin(πr)/r`: the reduction is exact.
    fn target(&self, _x: f32, red: Red) -> DD {
        self.ideal(red.r)
    }

    fn ideal(&self, r: f64) -> DD {
        sincospi_dd(r).0.div_d(r)
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let name = self.name();
        let mut s = c_head(name, exc, header);
        if self.cos {
            s += "  /* |x| < 2^-14: cos(pi x) lies in (1 - 2^-25, 1), or is 1 */\n";
            s += "  if (ax < 0x38800000) {\n";
            s += "    if (ax == 0) return 1.0f;\n";
            s += "    volatile double z = 0x1.fffffffcp-1; /* 1 - 2^-31 */\n";
            s += "    return (float)z;\n";
            s += "  }\n";
            s += "  if (ax >= 0x4b000000) {\n";
            s += "    if (ax >= 0x7f800000) return x - x;\n";
            s += "    /* an integer, odd only below 2^24 */\n";
            s += "    return (ax < 0x4b800000 && (ux & 1)) ? -1.0f : 1.0f;\n";
            s += "  }\n";
        } else {
            s += "  /* |x| < 2^-29: sin(pi x) = pi x (1 - e), 0 <= e < 2^-56 */\n";
            s += "  if (ax < 0x31000000) return (float)((double)x * 0x1.921fb54442d18p+1);\n";
            s += "  if (ax >= 0x4b000000) {\n";
            s += "    if (ax >= 0x7f800000) return x - x;\n";
            s += "    return mathri_cellpoly_pif_f(ux & 0x80000000); /* an integer */\n";
            s += "  }\n";
        }
        s += &c_exc(name, exc);
        s += "  double a = (double)mathri_cellpoly_pif_f(ax);\n";
        s += "  double sh = 0x1.8p52;\n";
        s += "  double sx = a + sh;               /* k = a rounded to an integer in the caller's mode */\n";
        s += "  double u = a - (sx - sh);         /* exact, |u| < 1 */\n";
        if self.cos {
            s += "  double v = 0.5 - fabs(u);         /* cos(pi a) = (-1)^k sin(pi v) */\n";
            s += "  double r = fabs(v);\n";
            s += "  uint64_t sg = (mathri_cellpoly_pif_b(sx) ^ (mathri_cellpoly_pif_b(v) >> 63)) & 1;\n";
            s += "  if (r == 0.0) return 0.0f;        /* a half-integer */\n";
        } else {
            s += "  double r = 0.5 - fabs(0.5 - fabs(u)); /* sin(pi a) = (-1)^k sgn(u) sin(pi r) */\n";
            s += "  uint64_t sg = (((uint64_t)ux >> 31) ^ mathri_cellpoly_pif_b(sx) ^ (mathri_cellpoly_pif_b(u) >> 63)) & 1;\n";
            s += "  if (r == 0.0) return mathri_cellpoly_pif_f(ux & 0x80000000); /* an integer */\n";
        }
        s += "  if (r == 0.5) return sg ? -1.0f : 1.0f;\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  double y = r * q;\n";
        s += "  return (float)mathri_cellpoly_pif_d(mathri_cellpoly_pif_b(y) ^ (sg << 63));\n";
        s += "}\n";
        s
    }
}

/// `tanpif`.
pub struct Tan;

/// The kernel's error in every mode, relative.
pub const EPS_TAN: f64 = 5.0 / (1u64 << 52) as f64;

impl Tan {
    /// `d = 1 - 4r²` in mode m (`r²` is exact).
    fn d(r: f64, m: Mode) -> f64 {
        sub(1.0, 4.0 * mul(r, r, m), m)
    }

    /// `1 - 4r²`, exactly.
    fn d_dd(r: f64) -> DD {
        DD::new(1.0).sub(DD::new(4.0 * r * r))
    }
}

impl Func for Tan {
    fn name(&self) -> &'static str {
        "tanpif"
    }

    /// `2^-29 ≤ |x| < 2^21` (below, `x·π`; from 2^21 on, every input is a multiple of 1/4).
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3100_0000, 0x4a00_0000), (0xb100_0000, 0xca00_0000)]
    }

    /// Where 4x is an integer: tan(πx) is 0, ±1 or a pole.
    fn special(&self, x: f32) -> bool {
        let t = 4.0 * x as f64;
        t == t.floor()
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let a = (x as f64).abs();
        let s = add(2.0 * a, SH, m);
        let k = sub(s, SH, m);
        let u = sub(a, 0.5 * k, m);
        let odd = s.to_bits() & 1 == 1;
        let w = u.abs();
        let v = sub(0.5, w, m);
        let c = w <= v;
        let r = if c { w } else { v };
        let neg = x.is_sign_negative() ^ odd ^ u.is_sign_negative();
        let recip = odd ^ !c;
        Red::new(
            r,
            (if neg { NEG } else { 0 }) | (if recip { RECIP } else { 0 }),
        )
    }

    fn radius(&self) -> f64 {
        0.25
    }

    fn powers(&self) -> Powers {
        Powers { first: 0, step: 2 }
    }

    fn start(&self, deg: usize) -> Vec<f64> {
        cheb_fit(deg / 2 + 1, 0.25, |r| self.ideal(r).to_f64())
    }

    /// `±(r·q)/d` or `±d/(r·q)`.
    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let rq = mul(red.r, q, m);
        let d = Tan::d(red.r, m);
        let y = if red.k & RECIP != 0 {
            div(d, rq, m)
        } else {
            div(rq, d, m)
        };
        signed(y, red.k & NEG != 0)
    }

    /// `Q = ±r·P/(1 - 4r²)` or `±(1 - 4r²)/(r·P)`.
    fn real(&self, _x: f32, red: Red, p: DD) -> DD {
        let rp = p.mul_d(red.r);
        let d = Tan::d_dd(red.r);
        let y = if red.k & RECIP != 0 {
            div_dd(d, rp)
        } else {
            div_dd(rp, d)
        };
        if red.k & NEG != 0 { y.neg() } else { y }
    }

    fn increasing(&self, _x: f32, red: Red) -> bool {
        (red.k & NEG == 0) ^ (red.k & RECIP != 0)
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps {
            rel: EPS_TAN,
            abs: 0.0,
        }
    }

    /// The `P` for which every `y` within `EPS_TAN·|Q|` of `Q` lies in the cell: with `L < H`
    /// the magnitudes of the cell's ends, `|Q| ∈ [L/(1 - ε), H/(1 + ε)]`.
    fn bounds(&self, _x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        band(self.crit(red, cell), self.ideal(red.r), BAND_TAN)
    }

    /// `target`'s `G(r)`, also for `1/tan`: then `|f(x)| = 1/tan(πr)`, and `P = G(r)` gives it.
    fn target(&self, _x: f32, red: Red) -> DD {
        self.ideal(red.r)
    }

    fn ideal(&self, r: f64) -> DD {
        let (s, c) = sincospi_dd(r);
        div_dd(s.mul(Tan::d_dd(r)), c.mul_d(r))
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        self.emit(coeffs, exc, header)
    }
}

impl Tan {
    /// The criterion's interval: the `P` for which every `y` within `EPS_TAN·|Q|` of `Q` lies in
    /// the cell: with `L < H` the magnitudes of the cell's ends, `|Q| ∈ [L/(1 - ε), H/(1 + ε)]`.
    fn crit(&self, red: Red, (lo, hi): (f64, f64)) -> (DD, DD) {
        let (l, h) = if lo > 0.0 { (lo, hi) } else { (-hi, -lo) };
        let e = EPS_TAN;
        let ml = DD::new(l).div_d(1.0 - e);
        let mh = DD::new(h).div_d(1.0 + e);
        let d = Tan::d_dd(red.r);
        if red.k & RECIP != 0 {
            // |Q| = d/(r·P)
            (
                div_dd(d, mh.mul_d(red.r)),
                div_dd(d, ml.mul_d(red.r)),
            )
        } else {
            // |Q| = r·P/d
            (
                div_dd(ml.mul(d), DD::new(red.r)),
                div_dd(mh.mul(d), DD::new(red.r)),
            )
        }
    }

    /// The C program.
    fn emit(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let name = self.name();
        let mut s = c_head(name, exc, header);
        s += "  /* |x| < 2^-29: tan(pi x) = pi x (1 + e), 0 <= e < 2^-56 */\n";
        s += "  if (ax < 0x31000000) return (float)((double)x * 0x1.921fb54442d18p+1);\n";
        s += "  if (ax >= 0x4b000000) {\n";
        s += "    if (ax >= 0x7f800000) return x - x;\n";
        s += "    /* an integer n, odd only below 2^24: the sign of x, flipped for an odd n */\n";
        s += "    uint32_t odd = ax < 0x4b800000 ? (ux & 1) : 0;\n";
        s += "    return mathri_cellpoly_pif_f((ux ^ (odd << 31)) & 0x80000000);\n";
        s += "  }\n";
        s += &c_exc(name, exc);
        s += "  double a = (double)mathri_cellpoly_pif_f(ax);\n";
        s += "  double sh = 0x1.8p52;\n";
        s += "  double sx = (a + a) + sh;         /* k = 2a rounded to an integer in the caller's mode */\n";
        s += "  double u = a - 0.5 * (sx - sh);   /* exact, |u| < 1/2 */\n";
        s += "  double w = fabs(u);\n";
        s += "  double v = 0.5 - w;\n";
        s += "  int c = w <= v;\n";
        s += "  double r = c ? w : v;              /* tan(pi a) = +-tan(pi r) or +-1/tan(pi r) */\n";
        s += "  uint64_t sb = mathri_cellpoly_pif_b(sx);\n";
        s += "  uint64_t odd = sb & 1;\n";
        s += "  uint64_t sg = (((uint64_t)ux >> 31) ^ odd ^ (mathri_cellpoly_pif_b(u) >> 63)) & 1;\n";
        s += "  int recip = (int)odd ^ !c;\n";
        s += "  if (r == 0.0) {                   /* 2a = k: a zero (k even) or a pole (k odd) */\n";
        s += "    uint32_t z = (ux ^ ((uint32_t)(sb >> 1) << 31)) & 0x80000000;\n";
        s += "    return mathri_cellpoly_pif_f(z | (odd ? 0x7f800000 : 0));\n";
        s += "  }\n";
        s += "  if (r == 0.25) return sg ? -1.0f : 1.0f;\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  double rq = r * q;\n";
        s += "  double d = 1.0 - 4.0 * r2;\n";
        s += "  double num = recip ? d : rq;\n";
        s += "  double den = recip ? rq : d;\n";
        s += "  double y = num / den;\n";
        s += "  return (float)mathri_cellpoly_pif_d(mathri_cellpoly_pif_b(y) ^ (sg << 63));\n";
        s += "}\n";
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::MODES;

    #[test]
    fn sincos() {
        let (s, c) = sincospi_dd(0.25);
        let h = std::f64::consts::FRAC_1_SQRT_2;
        assert!((s.to_f64() - h).abs() < 1e-16 && (c.to_f64() - h).abs() < 1e-16);
        let (s, c) = sincospi_dd(0.5);
        assert!(s.sub(DD::new(1.0)).to_f64().abs() < 1e-30, "{s:?}");
        assert!(c.to_f64().abs() < 1e-30, "{c:?}");
        // sin² + cos² = 1
        for &r in &[0.1, 0.3, 0.4999, 1e-9] {
            let (s, c) = sincospi_dd(r);
            let e = s.mul(s).add(c.mul(c)).sub(DD::new(1.0)).to_f64();
            assert!(e.abs() < 1e-30, "{r}: {e}");
        }
    }

    #[test]
    fn division() {
        for &(a, b) in &[(1.0, 3.0), (-1.0, 3.0), (2.0, 7.0), (1.0, -10.0), (6.0, 3.0)] {
            let exact = DD::new(a).div_d(b);
            for m in MODES {
                let q = div(a, b, m);
                let d = DD::new(q).sub(exact).to_f64();
                match m {
                    Mode::RD => assert!(d <= 0.0),
                    Mode::RU => assert!(d >= 0.0),
                    Mode::RZ => assert!(d * exact.hi <= 0.0),
                    Mode::AW => assert!(d * exact.hi >= 0.0),
                    _ => assert_eq!(q, a / b),
                }
                assert!(d.abs() <= f64::EPSILON * q.abs());
            }
        }
    }

    #[test]
    fn reductions() {
        let s = Trig { cos: false };
        let c = Trig { cos: true };
        let t = Tan;
        for &x in &[0.3f32, -0.3, 0.7, 1.3, -2.6, 1234.567, 1e-8, 0.49999997, 3.3] {
            let (sv, cv, tv) = (
                (std::f64::consts::PI * x as f64).sin(),
                (std::f64::consts::PI * x as f64).cos(),
                (std::f64::consts::PI * x as f64).tan(),
            );
            for m in MODES {
                let r = s.reduce(x, m);
                assert_eq!(r, s.reduce(x, Mode::RN), "{x} {m:?}");
                let y = s.finish(x, r, s.ideal(r.r).to_f64(), Mode::RN);
                assert!((y - sv).abs() < 1e-12, "sin {x} {m:?}: {y} {sv}");
                let r = c.reduce(x, m);
                assert_eq!(r, c.reduce(x, Mode::RN), "{x} {m:?}");
                let y = c.finish(x, r, c.ideal(r.r).to_f64(), Mode::RN);
                assert!((y - cv).abs() < 1e-12, "cos {x} {m:?}: {y} {cv}");
                let r = t.reduce(x, m);
                assert_eq!(r, t.reduce(x, Mode::RN), "{x} {m:?}");
                if r.r != 0.0 {
                    let y = t.finish(x, r, t.ideal(r.r).to_f64(), Mode::RN);
                    assert!((y - tv).abs() < 1e-10 * tv.abs().max(1.0), "tan {x} {m:?}: {y} {tv}");
                }
            }
        }
    }
}
