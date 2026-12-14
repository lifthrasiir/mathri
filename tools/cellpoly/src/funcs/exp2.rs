//! The family `exp2`: `exp2f`.
//!
//! The program (docs/cellpoly.md, "The program"), in the caller's mode m:
//!
//!     (k, r) = reduce(x, m)               k = 64x rounded in m (⌊64x⌋ or ⌈64x⌉), r = x - k/64 exact
//!     q  = r·(c1 + r·(c2 + … + r·cd))     Horner's scheme in binary64
//!     te = T[k mod 64]·2^⌊k/64⌋           exact, T[j] = RN(2^(j/64))
//!     y  = te + te·q                      in binary64
//!
//! so `Q = te·(1 + P(r))`, and `|y - Q| ≤ 2^-51·Q` in every mode (`Mathri.Exp2.e2CPKer_spec`).

use crate::fp::{DD, Mode, add, mul, sub};
use crate::func::{Affine, Eps, Func, Red, hexf, horner_c, pow2};
use num_bigint::BigUint;

/// `exp2f` if `name` is it.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "exp2f" => Some(Box::new(Exp2f::new())),
        _ => None,
    }
}

/// The bound on the relative error of the evaluation in any mode, `|y - Q| ≤ EPS·Q`.
pub const EPS: f64 = 1.0 / (1u64 << 51) as f64;

/// `2^x` in binary32.
pub struct Exp2f {
    /// `T[j]`: 2^(j/64) rounded to nearest binary64.
    t: [f64; 64],
    /// 2^(j/64) in double-double.
    t_dd: [DD; 64],
}

impl Exp2f {
    pub fn new() -> Exp2f {
        let mut t = [0f64; 64];
        let mut t_dd = [DD::new(0.0); 64];
        for j in 0..64 {
            t[j] = exp2_64th(j as u32);
            t_dd[j] = exp2_64th_dd(j as u32);
        }
        Exp2f { t, t_dd }
    }

    /// `te = T[k mod 64]·2^⌊k/64⌋`, exact (2^-150 ≤ te < 2^128).
    fn scale(&self, red: Red) -> f64 {
        self.t[(red.k & 63) as usize] * pow2((red.k >> 6) as i32)
    }
}

/// The shifter `1.5·2^46`: `x + SH` rounds `x` to a multiple of 1/64 in the mode of the sum.
pub const SH: f64 = 105553116266496.0;

/// 2^(j/64) rounded to nearest binary64, decided exactly: with `t = M·2^-52` in `[1, 2)`, the
/// midpoint `(2M + 1)·2^-53` lies below 2^(j/64) exactly when `(2M + 1)^64 < 2^(j + 53·64)`
/// (2^(j/64) is irrational for 0 < j < 64, so it is never a midpoint).
pub fn exp2_64th(j: u32) -> f64 {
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

/// 2^(j/64) in double-double, within 2^-104: `⌊2^(j/64)·2^105⌋` by bisection on its 64th power.
pub fn exp2_64th_dd(j: u32) -> DD {
    let pow = BigUint::from(1u32) << (j as usize + 105 * 64);
    let (mut lo, mut hi) = (
        BigUint::from(1u32) << 105usize,
        BigUint::from(1u32) << 106usize,
    );
    // lo^64 ≤ pow < hi^64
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

/// 2^r - 1 for |r| ≤ 1/64 in double-double, by Taylor's series of e^(r·ln 2).
pub fn exp2m1_dd(r: f64) -> DD {
    const LN2_HI: f64 = 0.6931471805599453; // 0x1.62e42fefa39efp-1
    const LN2_LO: f64 = 2.3190468138462996e-17; // 0x1.abc9e3b39803fp-56
    let t = DD::new(LN2_HI).mul_d(r).add(DD::new(LN2_LO * r));
    // Σ t^n/n!, n ≥ 1; |t| < 0.011, so 14 terms are far below 2^-106
    let mut term = t;
    let mut sum = t;
    for n in 2..=14 {
        term = term.mul(t).div_d(n as f64);
        sum = sum.add(term);
    }
    sum
}

impl Func for Exp2f {
    fn name(&self) -> &'static str {
        "exp2f"
    }

    /// `2^-26 ≤ |x|` and `-150 < x < 128`: below 2^-26 the C returns `1 + x` (in the caller's
    /// mode, correctly rounded there); below -150, `2^-200` rounded in the caller's mode; at 128
    /// and above, `2^200` rounded in the caller's mode.
    ///
    /// At -150 the C runs the kernel, which is exact there (`r = 0`, `y = T[0]·2^-150`) whatever
    /// the polynomial: `2^-150` is the midpoint between +0 and the least subnormal, which only
    /// itself rounds like in every mode (to nearest-away, `2^-200` rounds to +0). It stays out of
    /// the ranges because the oracle cannot hold it: a reference table gives `RN(f)` and the
    /// side of `f`, not a tie.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3280_0000, 0x4300_0000), (0xb280_0000, 0xc316_0000)]
    }

    /// `s = x + SH` in mode `m` holds `k = round_m(64x)` in its last bits; `r = x - (s - SH)` is
    /// exact in every mode (`s - SH` by Sterbenz; `r` a multiple of ulp(x) ≥ 2^-49 below 2^-6).
    /// So `k` is ⌊64x⌋ or ⌈64x⌉ and |r| ≤ 1/64.
    fn reduce(&self, x: f32, m: Mode) -> Red {
        let xd = x as f64;
        let s = add(xd, SH, m);
        let t = sub(s, SH, m);
        let r = sub(xd, t, m);
        Red::new(r, (t * 64.0) as i32 as i64)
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

    /// `te + te·q`.
    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let te = self.scale(red);
        add(te, mul(te, q, m), m)
    }

    /// `Q = te·(1 + P)`.
    fn affine(&self, _x: f32, red: Red) -> Affine {
        Affine {
            s: self.scale(red),
            a: DD::new(1.0),
        }
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps { rel: EPS, abs: 0.0 }
    }

    /// `2^(j/64 + r)/T[j] - 1`.
    fn target(&self, _x: f32, red: Red) -> DD {
        let j = (red.k & 63) as usize;
        let e = exp2m1_dd(red.r);
        let g = self.t_dd[j];
        g.add(g.mul(e)).sub(DD::new(self.t[j])).div_d(self.t[j])
    }

    fn ideal(&self, r: f64) -> DD {
        exp2m1_dd(r)
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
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
        if !exc.is_empty() {
            s += "/* The exceptions: inputs and a binary64 inside the cell of 2^x on the 25-bit grid. */\n";
            s += &format!(
                "static const uint32_t mathri_cellpoly_exp2f_EX[{}] = {{",
                exc.len()
            );
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!(
                "static const double mathri_cellpoly_exp2f_EZ[{}] = {{",
                exc.len()
            );
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += "float mathri_cellpoly_exp2f(float x) {\n";
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        s += "  /* |x| < 2^-26: 1 + x, correctly rounded in the caller's mode */\n";
        s += "  if (ax < 0x32800000) return (float)(1.0 + (double)x);\n";
        s += "  if (ax >= 0x7f800000) {\n";
        s += "    if (ux == 0x7f800000) return x;\n";
        s += "    if (ux == 0xff800000) return 0.0f;\n";
        s += "    return x + x;\n";
        s += "  }\n";
        s += "  /* x >= 128: an overflow in the caller's mode */\n";
        s += "  if (!(x < 128.0f)) {\n";
        s += "    volatile double big = 0x1p200;\n";
        s += "    return (float)big;\n";
        s += "  }\n";
        s += "  /* x < -150: 0 < 2^x < 2^-150, which rounds as 2^-200 in every mode */\n";
        s += "  if (x < -150.0f) {\n";
        s += "    volatile double tiny = 0x1p-200;\n";
        s += "    return (float)tiny;\n";
        s += "  }\n";
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += "    if (ux == mathri_cellpoly_exp2f_EX[i]) return (float)mathri_cellpoly_exp2f_EZ[i];\n";
        }
        s += "  double xd = x;\n";
        s += "  double sh = 0x1.8p46;\n";
        s += "  double sx = xd + sh;              /* k = 64x rounded in the caller's mode */\n";
        s += "  double r = xd - (sx - sh);        /* exact, |r| <= 1/64 */\n";
        s += "  uint64_t sb;\n";
        s += "  memcpy(&sb, &sx, 8);\n";
        s += "  int64_t k = (int64_t)(sb & 0xfffffffffffff) - 0x8000000000000;\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  uint64_t eb = (uint64_t)(1023 + (k >> 6)) << 52; /* 2^floor(k/64) */\n";
        s += "  double sc;\n";
        s += "  memcpy(&sc, &eb, 8);\n";
        s += "  double te = mathri_cellpoly_exp2f_T[k & 63] * sc;\n";
        s += "  return (float)(te + te * q);\n";
        s += "}\n";
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::MODES;
    use crate::func::{horner, poly_dd};

    #[test]
    fn table() {
        // 2^(1/2) and 2^(1/64), rounded to nearest
        assert_eq!(exp2_64th(32), std::f64::consts::SQRT_2);
        assert_eq!(hexf(exp2_64th(1)), "0x1.02c9a3e778061p+0");
        // the double-double rounds to the table's entry
        for j in 0..64 {
            assert_eq!(exp2_64th_dd(j).to_f64(), exp2_64th(j));
        }
        let s = exp2_64th_dd(32);
        let sq = s.mul(s).sub(DD::new(2.0));
        assert!(sq.to_f64().abs() < 1e-30, "{sq:?}");
    }

    #[test]
    fn reduction() {
        let f = Exp2f::new();
        for &x in &[
            1.0f32, -1.0, 0.01, -0.01, 127.99, -149.99, 1e-7, -1e-7, 0.0078125, 0.0234375,
        ] {
            for m in MODES {
                let red = f.reduce(x, m);
                assert!(red.r.abs() <= 0.015625, "{x} {m:?} {red:?}");
                assert_eq!(red.k as f64 / 64.0 + red.r, x as f64);
                let fl = (x as f64 * 64.0).floor() as i64;
                assert!(red.k == fl || red.k == fl + 1);
            }
        }
        // the mode picks k
        assert_eq!(f.reduce(0.01, Mode::RD).k, 0);
        assert_eq!(f.reduce(0.01, Mode::RU).k, 1);
        assert_eq!(f.reduce(-0.01, Mode::RZ).k, -1); // the sum is positive: RZ is RD
    }

    #[test]
    fn exp2m1() {
        // 2^(±1/64) against the table
        let e = exp2m1_dd(1.0 / 64.0).add(DD::new(1.0));
        assert!(e.sub(exp2_64th_dd(1)).to_f64().abs() < 1e-31);
        let e = exp2m1_dd(-1.0 / 64.0).add(DD::new(1.0));
        assert!(e.mul(exp2_64th_dd(1)).sub(DD::new(1.0)).to_f64().abs() < 1e-31);
    }

    /// The general machinery gives exactly the arithmetic of the generator before it was general
    /// (which printed tools/cellpoly/generated/exp2f.c): the rows, f(x), Horner's scheme.
    #[test]
    fn as_before() {
        let f = Exp2f::new();
        let c = f.start(5);
        let one = DD::new(1.0);
        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200_000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let w = 0x3280_0000 + (seed as u32) % (0x4300_0000 - 0x3280_0000);
            let x = f32::from_bits(w | (((seed >> 40) as u32 & 1) << 31));
            if x < -149.0 {
                continue;
            }
            let m = MODES[(seed >> 50) as usize % 6];
            let red = f.reduce(x, m);
            let te = f.scale(red);
            let (lo, hi) = (te * 1.25, te * 1.25 + te * 2f64.powi(-25));
            let old = (
                DD::new(lo).div_d(te).div_d(1.0 - EPS).sub(one),
                DD::new(hi).div_d(te).div_d(1.0 + EPS).sub(one),
            );
            assert_eq!(f.bounds(x, red, (lo, hi)), old);
            let t = f.target(x, red);
            let fx_old = DD::new(te)
                .add(DD::new(te).mul_d(t.hi))
                .add(DD::new(te).mul_d(t.lo));
            assert_eq!(f.real(x, red, t), fx_old);
            // r·(c1 + r·(c2 + … + r·c5))
            let mut p = mul(red.r, c[4], m);
            let mut pd = DD::new(c[4]).mul_d(red.r);
            for k in (0..4).rev() {
                p = mul(red.r, add(c[k], p, m), m);
                pd = pd.add(DD::new(c[k])).mul_d(red.r);
            }
            assert_eq!(horner(f.powers(), &c, red.r, m), p);
            assert_eq!(poly_dd(f.powers(), &c, red.r), pd);
        }
    }
}
