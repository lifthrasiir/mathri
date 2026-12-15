//! The family `sinh`: `sinhf`, `coshf`, `tanhf` (docs/sinhf.md, "CellPoly").
//!
//! The three programs share one kernel, `em ≈ e^z - 1` on `z = |x|` (sinh, cosh) or `z = 2|x|`
//! (tanh), relatively accurate down to small z, in the caller's mode m:
//!
//!     ad = |x|                            in binary64
//!     t  = ad·IH                          exact (IH = 1/log 2 to 29 bits; 2·IH for tanh)
//!     k  = ⌊64t⌋, r0 = t - k/64           exact and independent of the mode:
//!                                         t < 1/64: k = 0, r0 = t; otherwise s = t + SH,
//!                                         r0 = t - (s - SH), k from the word of s, and one step
//!                                         back (k - 1, r0 + 1/64) if r0 < 0
//!     r  = r0 + ad·IL                     two roundings; 0 < r ≤ 1/64 + 2^-26
//!     q  = r·(c1 + r·(c2 + … + r·cd))     Horner's scheme in binary64, ≈ 2^r - 1
//!     sc = 2^⌊k/64⌋,  tm = M[k mod 64]·sc exact, M[j] = RN(2^(j/64) - 1)
//!     te = tm + sc,  a = tm + (sc - 1),  tq = te·q
//!     em = a + tq                         ≈ e^z - 1: a sum of two nonnegative terms
//!     sinhf: y = h·(em + em/(em + 1))     h = ±1/2 with the sign of x (exact)
//!     coshf: E = te + tq, y = 0.5·(E + 1/E)
//!     tanhf: y = (±em)/(em + 2)
//!     return (float)y
//!
//! The real result is `Q = g(em(P))` with `em(P) = (te - 1) + te·P`, `te = (1 + M[j])·2^⌊k/64⌋` the
//! real value, P the polynomial's real value at the binary64 r, and g the function's
//! compensation. g increases with em; its inverse gives the rows. The binary64 `y` is within
//! `EPS·|Q|` of Q in every mode (the Lean proof's bound, `Mathri.Sinh.F32.CR.CellPoly.Err`).
//!
//! Outside: `|x| < 2^-12` returns `rnd(x·(1 ± 2^-28))` (sinh, tanh; exact, strictly inside the cell
//! of f(x)) or `rnd(1 + 2^-28)` (cosh, 1 at ±0); sinhf and coshf overflow
//! from `0x42b2d4fd` up (`rnd(±2^200)`), tanhf returns `rnd(±(1 - 2^-27))` from 10 up.

use crate::fp::{DD, Mode, add, mul, sub};
use crate::func::{Eps, Func, Red, hexf, horner_c, pow2};
use num_bigint::BigUint;

/// The function `name` of this family (sinhf, coshf, tanhf), or None if it is not written yet.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "sinhf" => Some(Box::new(Hyp::new(Kind::Sinh))),
        "coshf" => Some(Box::new(Hyp::new(Kind::Cosh))),
        "tanhf" => Some(Box::new(Hyp::new(Kind::Tanh))),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Sinh,
    Cosh,
    Tanh,
}

/// The bound on the relative error of the evaluation in any mode, `|y - Q| ≤ EPS·|Q|`
/// (2^-49; the Lean proof's, `Mathri.Sinh.F32.CR.CellPoly.Err`).
pub const EPS: f64 = 1.0 / (1u64 << 49) as f64;

/// The accuracy of `P(r)` against `2^r - 1` that the rows ask for, and the Lean proof checks on
/// the whole reduced domain (`Mathri.Sinh.F32.CR.CellPoly.Poly`): `2^-50·(2^r - 1)` from
/// `r = 2^-12` up, `2^-59` below. Only `k ≥ 1` reaches `r < 2^-12`, where `e^z - 1 ≥ 2^(1/64) - 1`
/// and an absolute error suffices.
pub const ACC: f64 = 1.0 / (1u64 << 50) as f64;
pub const ACC_ABS: f64 = 1.0 / (1u64 << 59) as f64;
pub const ACC_R: f64 = 1.0 / 4096.0;

/// `1/log 2` to 29 bits (`Mathri.Exp.F32.Inst`'s IH), and the rest, IL.
pub const IH: f64 = f64::from_bits(0x3ff7154765000000); // 0x1.7154765p+0
pub const IL: f64 = f64::from_bits(0x3e05c17f0bbbe880); // 0x1.5c17f0bbbe88p-31
/// The shifter `1.5·2^46`.
pub const SH: f64 = 105553116266496.0;
/// `log 2` and `1/log 2` in double-double.
const LN2: DD = DD {
    hi: f64::from_bits(0x3fe62e42fefa39ef),
    lo: f64::from_bits(0x3c7abc9e3b39803f),
};
const INV_LN2: DD = DD {
    hi: f64::from_bits(0x3ff71547652b82fe),
    lo: f64::from_bits(0x3c7777d0ffda0d24),
};

/// The least `|x|` word of the overflow (sinhf, coshf) and of the saturation (tanhf, 10).
pub const W_OVF: u32 = 0x42b2d4fd;
pub const W_SAT: u32 = 0x41200000;
/// `2^-12`: below it in magnitude, the tiny branch.
pub const W_TINY: u32 = 0x39800000;

pub struct Hyp {
    kind: Kind,
    /// `M[j] = RN(2^(j/64) - 1)`.
    m: [f64; 64],
    /// `2^(j/64) - 1` in double-double.
    m_dd: [DD; 64],
    /// IH and IL of the reduction (doubled for tanh).
    ih: f64,
    il: f64,
}

/// 2^(j/64) in double-double, within 2^-104: `⌊2^(j/64)·2^105⌋` by bisection on its 64th power.
fn exp2_64th_dd(j: u32) -> DD {
    let pow = BigUint::from(1u32) << (j as usize + 105 * 64);
    let (mut lo, mut hi) = (
        BigUint::from(1u32) << 105usize,
        BigUint::from(1u32) << 106usize,
    );
    while &hi - &lo > BigUint::from(1u32) {
        let mid = (&lo + &hi) >> 1usize;
        if mid.pow(64) <= pow {
            lo = mid
        } else {
            hi = mid
        }
    }
    let hi_part = (&lo >> 53usize) << 53usize;
    let lo_part = &lo - &hi_part;
    let to_f = |b: &BigUint| -> f64 {
        let mut v = 0f64;
        for (i, d) in b.to_u64_digits().iter().enumerate() {
            v += *d as f64 * 2f64.powi(64 * i as i32);
        }
        v
    };
    DD::new(to_f(&hi_part) * 2f64.powi(-105)).add(DD::new(to_f(&lo_part) * 2f64.powi(-105)))
}

/// `2^(j/64) - 1` rounded to nearest, decided exactly: `M·2^-e` is below the midpoint
/// `(2M + 1)·2^-(e+1)` above it exactly when `(1 + (2M + 1)·2^-(e+1))^64 > 2^j`.
fn exp2m1_64th(j: u32, approx: f64) -> f64 {
    if j == 0 {
        return 0.0;
    }
    // approx = M·2^-sh with M of 53 bits
    let sh = 52 - (approx.log2().floor() as i32);
    let mut m = (approx * 2f64.powi(sh)) as u64;
    // midpoint above M: (2M + 1)/2^(sh+1); 1 + mid = (2^(sh+1) + 2M + 1)/2^(sh+1)
    let above = |m: u64| -> bool {
        // 2^(j/64) - 1 > (2m + 1)/2^(sh+1) ⟺ 2^j·2^(64(sh+1)) > (2^(sh+1) + 2m + 1)^64
        let one = BigUint::from(1u32) << (sh as usize + 1);
        let v = one + BigUint::from(2 * m + 1);
        (BigUint::from(1u32) << (j as usize + 64 * (sh as usize + 1))) > v.pow(64)
    };
    while above(m) {
        m += 1;
    }
    while !above(m - 1) {
        m -= 1;
    }
    m as f64 * 2f64.powi(-sh)
}

/// `a/b` rounded in mode `m` (no underflow, b ≠ 0): the remainder `a - q·b` of the nearest
/// quotient q is exact, and its sign gives the side of a/b. A quotient is never a tie.
pub fn div(a: f64, b: f64, m: Mode) -> f64 {
    let q = a / b;
    let rem = (-q).mul_add(b, a);
    let side = if rem == 0.0 {
        0
    } else if (rem > 0.0) == (b > 0.0) {
        1
    } else {
        -1
    };
    match m {
        Mode::RN | Mode::RA => q,
        Mode::RD => {
            if side < 0 {
                q.next_down()
            } else {
                q
            }
        }
        Mode::RU => {
            if side > 0 {
                q.next_up()
            } else {
                q
            }
        }
        Mode::RZ => {
            if q > 0.0 && side < 0 {
                q.next_down()
            } else if q < 0.0 && side > 0 {
                q.next_up()
            } else {
                q
            }
        }
        Mode::AW => {
            if q > 0.0 && side > 0 {
                q.next_up()
            } else if q < 0.0 && side < 0 {
                q.next_down()
            } else {
                q
            }
        }
    }
}

/// `a/b` in double-double, within about 2^-100 relative.
fn dd_div(a: DD, b: DD) -> DD {
    let q1 = a.hi / b.hi;
    let r = a.sub(b.mul_d(q1));
    let q2 = r.hi / b.hi;
    let r2 = r.sub(b.mul_d(q2));
    let q3 = r2.hi / b.hi;
    DD::new(q1).add(DD::new(q2)).add(DD::new(q3))
}

/// `√a` in double-double, a > 0.
fn dd_sqrt(a: DD) -> DD {
    let s = a.hi.sqrt();
    let r = a.sub(DD::new(s).mul_d(s));
    DD::new(s).add(DD::new(r.hi / (2.0 * s)))
}

/// `2^w - 1` for |w| ≤ 1/32, in double-double, by Taylor's series of e^(w·ln 2).
fn exp2m1_dd(w: DD) -> DD {
    let t = w.mul(LN2);
    let mut term = t;
    let mut sum = t;
    for n in 2..=16 {
        term = term.mul(t).div_d(n as f64);
        sum = sum.add(term);
    }
    sum
}

impl Hyp {
    pub fn new(kind: Kind) -> Hyp {
        let mut m = [0f64; 64];
        let mut m_dd = [DD::new(0.0); 64];
        for j in 0..64 {
            let e = exp2_64th_dd(j as u32);
            // 2^(j/64) - 1: e.hi - 1 is exact (e.hi in [1, 2))
            let d = DD::new(e.hi - 1.0).add(DD::new(e.lo));
            m_dd[j] = d;
            m[j] = exp2m1_64th(j as u32, d.to_f64());
        }
        let (ih, il) = if kind == Kind::Tanh {
            (2.0 * IH, 2.0 * IL)
        } else {
            (IH, IL)
        };
        Hyp {
            kind,
            m,
            m_dd,
            ih,
            il,
        }
    }

    fn cname(&self) -> &'static str {
        match self.kind {
            Kind::Sinh => "sinhf",
            Kind::Cosh => "coshf",
            Kind::Tanh => "tanhf",
        }
    }

    /// `te = (1 + M[j])·2^e` and `te - 1`, real, in double-double.
    fn te_dd(&self, red: Red) -> (DD, DD) {
        let j = (red.k & 63) as usize;
        let sc = pow2((red.k >> 6) as i32);
        let tm = self.m[j] * sc; // exact
        let te = DD::new(tm).add(DD::new(sc));
        let tm1 = DD::new(tm).add(DD::new(sc).sub(DD::new(1.0)));
        (te, tm1)
    }

    /// g(em): the function's compensation on the magnitude, in double-double.
    fn g(&self, em: DD) -> DD {
        match self.kind {
            Kind::Sinh => {
                let d = dd_div(em, em.add(DD::new(1.0)));
                let s = em.add(d);
                DD {
                    hi: s.hi * 0.5,
                    lo: s.lo * 0.5,
                }
            }
            Kind::Cosh => {
                let e = em.add(DD::new(1.0));
                let s = e.add(dd_div(DD::new(1.0), e));
                DD {
                    hi: s.hi * 0.5,
                    lo: s.lo * 0.5,
                }
            }
            Kind::Tanh => dd_div(em, em.add(DD::new(2.0))),
        }
    }

    /// The inverse of g, for a positive value v of g's range.
    fn g_inv(&self, v: DD) -> DD {
        if v.hi.is_infinite() {
            return v; // the top cell's end, past the largest binary32
        }
        match self.kind {
            Kind::Sinh => {
                // 2v = em + em/(em + 1): em = (v - 1) + √(v² + 1) = 2v/(√(v² + 1) + 1 - v),
                // the first without cancellation from v = 1 up, the second below
                let root = dd_sqrt(v.mul(v).add(DD::new(1.0)));
                if v.hi >= 1.0 {
                    v.sub(DD::new(1.0)).add(root)
                } else {
                    dd_div(v.add(v), root.add(DD::new(1.0)).sub(v))
                }
            }
            Kind::Cosh => {
                // E = v + √(v² - 1), em = E - 1 = (v - 1) + √((v - 1)(v + 1))
                let d = v.sub(DD::new(1.0));
                d.add(dd_sqrt(d.mul(d.add(DD::new(2.0)))))
            }
            Kind::Tanh => {
                // v = em/(em + 2): em = 2v/(1 - v)
                dd_div(v.add(v), DD::new(1.0).sub(v))
            }
        }
    }

    fn odd(&self) -> bool {
        self.kind != Kind::Cosh
    }
}

impl Func for Hyp {
    fn name(&self) -> &'static str {
        self.cname()
    }

    /// `2^-12 ≤ |x|` below the overflow (sinhf, coshf) or 10 (tanhf), both signs.
    fn ranges(&self) -> &'static [(u32, u32)] {
        match self.kind {
            Kind::Tanh => &[(W_TINY, W_SAT), (W_TINY | 0x8000_0000, W_SAT | 0x8000_0000)],
            _ => &[(W_TINY, W_OVF), (W_TINY | 0x8000_0000, W_OVF | 0x8000_0000)],
        }
    }

    /// The floor reduction: the same `k` and `r0` in every mode, `r = r0 + ad·IL` rounded in m.
    fn reduce(&self, x: f32, m: Mode) -> Red {
        let ad = x.abs() as f64;
        let t = ad * self.ih;
        debug_assert_eq!(ad.mul_add(self.ih, -t), 0.0);
        let (k, r0) = if t < 0.015625 {
            (0i64, t)
        } else {
            let s = add(t, SH, m);
            let d = sub(s, SH, m);
            let r0 = sub(t, d, m);
            let k = (d * 64.0) as i64;
            if r0 < 0.0 {
                (k - 1, add(r0, 0.015625, m))
            } else {
                (k, r0)
            }
        };
        debug_assert!(r0 >= 0.0 && r0 < 0.015625 && k as f64 / 64.0 + r0 == t);
        let r = add(r0, mul(ad, self.il, m), m);
        Red::new(r, k)
    }

    fn radius(&self) -> f64 {
        0.015625
    }

    /// Taylor's coefficients of 2^r - 1, (ln 2)^k / k!.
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

    fn finish(&self, x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let j = (red.k & 63) as usize;
        let sc = pow2((red.k >> 6) as i32);
        let tm = self.m[j] * sc;
        let te = add(tm, sc, m);
        let tq = mul(te, q, m);
        let neg = x < 0.0;
        match self.kind {
            Kind::Cosh => {
                let e = add(te, tq, m);
                let s = add(e, div(1.0, e, m), m);
                0.5 * s
            }
            Kind::Sinh => {
                let a = add(tm, sub(sc, 1.0, m), m);
                let em = add(a, tq, m);
                let s = add(em, div(em, add(em, 1.0, m), m), m);
                if neg { -0.5 * s } else { 0.5 * s }
            }
            Kind::Tanh => {
                let a = add(tm, sub(sc, 1.0, m), m);
                let em = add(a, tq, m);
                div(if neg { -em } else { em }, add(em, 2.0, m), m)
            }
        }
    }

    /// `Q = ±g((te - 1) + te·P)`.
    fn real(&self, x: f32, red: Red, p: DD) -> DD {
        let (te, tm1) = self.te_dd(red);
        let em = tm1.add(te.mul(p));
        let v = self.g(em);
        if self.odd() && x < 0.0 { v.neg() } else { v }
    }

    fn increasing(&self, x: f32, _red: Red) -> bool {
        !(self.odd() && x < 0.0)
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps { rel: EPS, abs: 0.0 }
    }

    /// The magnitude's cell `(A, B)`: `|Q| ∈ (A/(1 - ε), B/(1 + ε))`, through g's inverse; and
    /// the accuracy the proof needs between the inputs (`ACC`; the linear program would otherwise
    /// leave P as far from `2^r - 1` as the cells allow).
    fn bounds(&self, _x: f32, red: Red, (lo, hi): (f64, f64)) -> (DD, DD) {
        let (a, b) = if lo + hi > 0.0 { (lo, hi) } else { (-hi, -lo) };
        let va = DD::new(a).div_d(1.0 - EPS);
        let vb = DD::new(b).div_d(1.0 + EPS);
        let (te, tm1) = self.te_dd(red);
        let p = |v: DD| dd_div(self.g_inv(v).sub(tm1), te);
        let (plo, phi) = (p(va), p(vb));
        let id = self.ideal(red.r);
        let band = if red.r >= ACC_R { id.mul_d(ACC) } else { DD::new(ACC_ABS) };
        let (alo, ahi) = (id.sub(band), id.add(band));
        let (lo, hi) = (if plo.lt(alo) { alo } else { plo }, if ahi.lt(phi) { ahi } else { phi });
        // A cell out of the band (an input too close to the grid for the band's accuracy, left
        // to the hard inputs): the band alone.
        if hi.lt(lo) { (alo, ahi) } else { (lo, hi) }
    }

    /// `e^z/te - 1` with `e^z = 2^(k/64)·2^w`, `w = z/log 2 - k/64`:
    /// `(1 + A)(1 + B) - 1` with `A = 2^w - 1` and `B = 2^(j/64)/(1 + M[j]) - 1`.
    fn target(&self, x: f32, red: Red) -> DD {
        let z = if self.kind == Kind::Tanh {
            2.0 * x.abs() as f64
        } else {
            x.abs() as f64
        };
        let w = INV_LN2.mul_d(z).sub(DD::new(red.k as f64 / 64.0));
        let a = exp2m1_dd(w);
        let j = (red.k & 63) as usize;
        let b = dd_div(
            self.m_dd[j].sub(DD::new(self.m[j])),
            DD::new(1.0).add(DD::new(self.m[j])),
        );
        a.add(b).add(a.mul(b))
    }

    fn ideal(&self, r: f64) -> DD {
        exp2m1_dd(DD::new(r))
    }

    /// The polynomial must reach about `2^-52·em/te`, which is `2^-58.5` at k = 1.
    fn unit(&self) -> f64 {
        1.0 / (1u64 << 58) as f64
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let n = self.cname();
        let pre = format!("mathri_cellpoly_{n}");
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* M[j] = 2^(j/64) - 1, rounded to nearest. */\n";
        s += &format!("static const double {pre}_M[64] = {{\n");
        for row in self.m.chunks(3) {
            s += "   ";
            for t in row {
                s += &format!(" {},", hexf(*t));
            }
            s += "\n";
        }
        s += "};\n\n";
        if !exc.is_empty() {
            s += "/* The exceptions: inputs and a binary64 inside the cell of f(x) on the 25-bit grid. */\n";
            s += &format!("static const uint32_t {pre}_EX[{}] = {{", exc.len());
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!("static const double {pre}_EZ[{}] = {{", exc.len());
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += &format!("float {pre}(float x) {{\n");
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        match self.kind {
            Kind::Sinh => {
                s += "  /* |x| < 2^-12: x(1 + 2^-28), exact, lies strictly inside the cell of sinh x */\n";
                s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.0000001p+0);\n";
                s += "  if (ax >= 0x42b2d4fd) {\n";
                s += "    if (ax > 0x7f800000) return x + x;   /* NaN */\n";
                s += "    if (ax == 0x7f800000) return x;      /* ±inf */\n";
                s += "    volatile double big = 0x1p200;     /* |sinh x| >= 2^128: overflow in the mode */\n";
                s += "    return (float)(ux >> 31 ? -big : big);\n";
                s += "  }\n";
            }
            Kind::Cosh => {
                s += "  /* |x| < 2^-12: 1 < cosh x < 1 + 2^-25, and 1 + 2^-28 in the same cell; cosh 0 = 1 */\n";
                s += "  if (ax < 0x39800000) {\n";
                s += "    if (ax == 0) return 1.0f;\n";
                s += "    volatile double c = 0x1.0000001p+0;\n";
                s += "    return (float)c;\n";
                s += "  }\n";
                s += "  if (ax >= 0x42b2d4fd) {\n";
                s += "    if (ax > 0x7f800000) return x + x;   /* NaN */\n";
                s += "    volatile double big = 0x1p200;     /* cosh x >= 2^128 (+inf for ±inf) */\n";
                s += "    return ax == 0x7f800000 ? __builtin_inff() : (float)big;\n";
                s += "  }\n";
            }
            Kind::Tanh => {
                s += "  /* |x| < 2^-12: x(1 - 2^-28), exact, lies strictly inside the cell of tanh x */\n";
                s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.ffffffep-1);\n";
                s += "  if (ax >= 0x41200000) {\n";
                s += "    if (ax > 0x7f800000) return x + x;   /* NaN */\n";
                s += "    if (ax == 0x7f800000) return ux >> 31 ? -1.0f : 1.0f; /* ±inf */\n";
                s += "    volatile double one = 0x1.ffffffcp-1; /* 1 - 2^-27: |x| >= 10, 1 - 2^-25 < |tanh x| < 1 */\n";
                s += "    return (float)(ux >> 31 ? -one : one);\n";
                s += "  }\n";
            }
        }
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += &format!("    if (ux == {pre}_EX[i]) return (float){pre}_EZ[i];\n");
        }
        let ih = if self.kind == Kind::Tanh { "0x1.7154765p+1" } else { "0x1.7154765p+0" };
        let il = if self.kind == Kind::Tanh {
            "0x1.5c17f0bbbe88p-30"
        } else {
            "0x1.5c17f0bbbe88p-31"
        };
        assert_eq!(hexf(self.ih), ih);
        assert_eq!(hexf(self.il), il);
        s += "  float fa;\n";
        s += "  memcpy(&fa, &ax, 4);\n";
        s += "  double ad = fa;\n";
        s += &format!("  double t = ad * {ih};               /* exact */\n");
        s += "  double sh = 0x1.8p46;\n";
        s += "  double sx = t + sh;                 /* 64t rounded in the caller's mode */\n";
        s += "  double r0 = t - (sx - sh);          /* exact for t >= 1/64 */\n";
        s += "  uint64_t sb;\n";
        s += "  memcpy(&sb, &sx, 8);\n";
        s += "  uint64_t k = (sb & 0xfffffffffffff) - 0x8000000000000; /* 64(sx - sh) */\n";
        s += "  int back = r0 < 0.0;                /* k = floor(64t) */\n";
        s += "  r0 = back ? r0 + 0x1p-6 : r0;\n";
        s += "  k = back ? k - 1 : k;\n";
        s += "  int small = t < 0x1p-6;\n";
        s += "  r0 = small ? t : r0;\n";
        s += "  k = small ? 0 : k;\n";
        s += &format!("  double r = r0 + ad * {il};\n");
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  uint64_t eb = ((k >> 6) << 52) + 0x3ff0000000000000; /* 2^floor(k/64) */\n";
        s += "  double sc;\n";
        s += "  memcpy(&sc, &eb, 8);\n";
        s += &format!("  double tm = {pre}_M[k & 63] * sc;\n");
        s += "  double te = tm + sc;\n";
        s += "  double tq = te * q;\n";
        match self.kind {
            Kind::Sinh => {
                s += "  double em = (tm + (sc - 1.0)) + tq;  /* e^|x| - 1 */\n";
                s += "  double h = ux >> 31 ? -0.5 : 0.5;\n";
                s += "  return (float)(h * (em + em / (em + 1.0)));\n";
            }
            Kind::Cosh => {
                s += "  double e = te + tq;                 /* e^|x| */\n";
                s += "  return (float)(0.5 * (e + 1.0 / e));\n";
            }
            Kind::Tanh => {
                s += "  double em = (tm + (sc - 1.0)) + tq;  /* e^(2|x|) - 1 */\n";
                s += "  double sem = ux >> 31 ? -em : em;\n";
                s += "  return (float)(sem / (em + 2.0));\n";
            }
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
    fn table() {
        let f = Hyp::new(Kind::Sinh);
        assert_eq!(f.m[0], 0.0);
        for j in 1..64 {
            let d = f.m_dd[j];
            assert!((d.to_f64() - f.m[j]).abs() <= f.m[j] * 2f64.powi(-53));
        }
    }

    #[test]
    fn reduction() {
        for kind in [Kind::Sinh, Kind::Tanh] {
            let f = Hyp::new(kind);
            for &x in &[1e-3f32, 0.01, 0.0108, 0.5, 1.0, 9.99, 89.4, -3.0, 2.4414062e-4] {
                let mut prev = None;
                for m in MODES {
                    let red = f.reduce(x, m);
                    let z = if kind == Kind::Tanh { 2.0 } else { 1.0 } * x.abs() as f64;
                    let w = z / std::f64::consts::LN_2;
                    assert_eq!(red.k, (64.0 * w).floor() as i64, "{x} {m:?}");
                    assert!(red.r >= 0.0 && red.r <= 0.0157);
                    assert!((red.r - (w - red.k as f64 / 64.0)).abs() < 1e-15 * w.max(1.0));
                    if let Some(k) = prev {
                        assert_eq!(k, red.k);
                    }
                    prev = Some(red.k);
                }
            }
        }
    }

    /// The program's y against f(x) with Taylor's polynomial of degree 8, and the inverse of g.
    #[test]
    fn kernel() {
        for kind in [Kind::Sinh, Kind::Cosh, Kind::Tanh] {
            let f = Hyp::new(kind);
            let c = f.start(8);
            for &x in &[3e-4f32, 0.01, 0.3, 1.0, 5.0, 9.5, 20.0, 89.0, -0.7] {
                if kind == Kind::Tanh && x.abs() > 10.0 {
                    continue;
                }
                let xd = x as f64;
                let want = match kind {
                    Kind::Sinh => xd.sinh(),
                    Kind::Cosh => xd.cosh(),
                    Kind::Tanh => xd.tanh(),
                };
                for m in MODES {
                    let red = f.reduce(x, m);
                    let y = f.finish(x, red, f.poly(&c, red.r, m), m);
                    assert!((y - want).abs() <= 1e-14 * want.abs(), "{kind:?} {x} {m:?}: {y} {want}");
                    let t = f.target(x, red);
                    let q = f.real(x, red, t).to_f64();
                    assert!((q - want).abs() <= 4e-16 * want.abs(), "{kind:?} {x}: {q} {want}");
                    let v = f.g(DD::new(0.37));
                    assert!((f.g_inv(v).to_f64() - 0.37).abs() < 1e-30);
                }
            }
        }
    }

    /// The largest `|y - Q|/|Q|` in units of 2^-52 over a sweep of inputs and every mode, with
    /// Taylor's coefficients (`cargo test -- --ignored --nocapture eval_error`).
    #[test]
    #[ignore]
    fn eval_error() {
        for kind in [Kind::Sinh, Kind::Cosh, Kind::Tanh] {
            let f = Hyp::new(kind);
            let c = f.start(6);
            let (lo, hi) = f.ranges()[0];
            let mut worst = (0f64, 0u32, Mode::RN);
            let mut w = lo;
            while w < hi {
                let x = f32::from_bits(w);
                for m in MODES {
                    let red = f.reduce(x, m);
                    let y = f.finish(x, red, f.poly(&c, red.r, m), m);
                    let q = f.real(x, red, crate::func::poly_dd(f.powers(), &c, red.r));
                    let e = (DD::new(y).sub(q).to_f64() / q.to_f64()).abs() * 2f64.powi(52);
                    if e > worst.0 {
                        worst = (e, w, m);
                    }
                }
                w += 997;
            }
            println!("{kind:?}: max |y - Q|/Q = {:.4} u at {:08x} {:?}", worst.0, worst.1, worst.2);
        }
    }

    #[test]
    fn division() {
        let (a, b) = (1.0, 3.0);
        assert_eq!(div(a, b, Mode::RD), 1.0 / 3.0);
        assert_eq!(div(a, b, Mode::RU), (1.0f64 / 3.0).next_up());
        assert_eq!(div(-a, b, Mode::RU), -1.0 / 3.0);
        assert_eq!(div(-a, b, Mode::RD), (-1.0f64 / 3.0).next_down());
        // RN(2/3) lies below 2/3
        assert_eq!(div(2.0, 3.0, Mode::RD), 2.0 / 3.0);
        assert_eq!(div(2.0, 3.0, Mode::AW), (2.0f64 / 3.0).next_up());
        assert_eq!(div(1.0, 4.0, Mode::RU), 0.25);
    }
}
