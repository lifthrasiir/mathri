//! The family `exp10`: `exp10f` (the reduction of `expf` with log2 10 in place of 1/log 2).
//!
//! The program (docs/expf.md, "CellPoly"), in the caller's mode m: the reduction of the other
//! binary32 `exp` programs (`Mathri.Exp.efKerM`) and the core of `exp2f`'s CellPoly program
//! (`Mathri.Exp2.e2CoreM`), with `1/log 2 ≈ IH + IL` (IH of 29 bits):
//!
//!     t  = x·IH                           exact
//!     s  = t + SH                         k = 64t rounded in m (⌊64t⌋ or ⌈64t⌉)
//!     r  = (t - (s - SH)) + x·IL          rounded in m: within 2^-56 of x/log 2 - k/64
//!     q  = r·(c1 + r·(c2 + … + r·cd))     Horner's scheme in binary64
//!     te = T[k mod 64]·2^⌊k/64⌋           exact, T[j] = RN(2^(j/64))
//!     y  = te + te·q                      in binary64
//!
//! so `Q = te·(1 + P(r))`, and `|y - Q| ≤ 2^-51·Q` in every mode (`Mathri.Exp2.e2CoreCP_spec`).
//! The reduction is not exact; its error is part of the target `e^x/te - 1`, which the rows
//! constrain, and of the proof's bound against e^x.

use crate::fp::{DD, Mode, add, mul, sub};
use crate::func::{Affine, Eps, Func, Red, hexf, horner_c, pow2};
use num_bigint::BigUint;

/// `expf` if `name` is it.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "exp10f" => Some(Box::new(Expf::new())),
        _ => None,
    }
}

/// The bound on the relative error of the evaluation in any mode, `|y - Q| ≤ EPS·Q`.
pub const EPS: f64 = 1.0 / (1u64 << 51) as f64;

/// How far the polynomial may lie from `2^r - 1` at the reduced arguments of the inputs:
/// `CELLPOLY_EXP_DELTA` units of 2^-52 (default 1.5). The rows of the criterion alone leave the
/// polynomial far from `2^r - 1` where the cells are wide (6.6·2^-52 at degree 5), and the proof
/// bounds the result against e^x through `|P(r) - (2^r - 1)|`.
fn delta() -> f64 {
    std::env::var("CELLPOLY_EXP_DELTA")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1.5)
        * 2f64.powi(-52)
}

/// The shifter `1.5·2^46`: `t + SH` rounds `t` to a multiple of 1/64 in the mode of the sum.
pub const SH: f64 = 105553116266496.0;

/// `IH = 0x1.7154765p+0`, 1/log 2 to 29 bits (`Mathri.Exp.F32.Inst.E.wIH`).
pub const IH: f64 = f64::from_bits(0x400a934f09000000);
/// `IL = 0x1.5c17f0bbbe88p-31`, the rest (`Mathri.Exp.F32.Inst.E.wIL`).
pub const IL: f64 = f64::from_bits(0x3e2e68dc57f24960);

/// 1/log 2 and log 2 in double-double (within 2^-108).
const INV_LN2: DD = DD {
    hi: f64::from_bits(0x400a934f0979a371), // log2 10
    lo: f64::from_bits(0x3ca7f2495fb7fa6d),
};
const LN2: DD = DD {
    hi: f64::from_bits(0x3fe62e42fefa39ef), // 0x1.62e42fefa39efp-1
    lo: f64::from_bits(0x3c7abc9e3b39803f), // 0x1.abc9e3b39803fp-56
};

/// `e^x` in binary32.
pub struct Expf {
    /// `T[j]`: 2^(j/64) rounded to nearest binary64.
    t: [f64; 64],
    /// 2^(j/64) in double-double.
    t_dd: [DD; 64],
}

impl Expf {
    pub fn new() -> Expf {
        let mut t = [0f64; 64];
        let mut t_dd = [DD::new(0.0); 64];
        for j in 0..64 {
            t[j] = exp2_64th(j as u32);
            t_dd[j] = exp2_64th_dd(j as u32);
        }
        Expf { t, t_dd }
    }

    /// `te = T[k mod 64]·2^⌊k/64⌋`, exact (2^-151 < te < 2^128).
    fn scale(&self, red: Red) -> f64 {
        self.t[(red.k & 63) as usize] * pow2((red.k >> 6) as i32)
    }
}

/// 2^(j/64) rounded to nearest binary64, decided exactly (as in `exp2.rs`).
pub fn exp2_64th(j: u32) -> f64 {
    if j == 0 {
        return 1.0;
    }
    let pow = BigUint::from(1u32) << (j as usize + 53 * 64);
    let below = |m: u64| BigUint::from(2 * m + 1).pow(64) < pow;
    let mut m = (2f64.powf(j as f64 / 64.0) * 2f64.powi(52)) as u64;
    while below(m) {
        m += 1;
    }
    while !below(m - 1) {
        m -= 1;
    }
    m as f64 * 2f64.powi(-52)
}

/// 2^(j/64) in double-double, within 2^-104 (as in `exp2.rs`).
pub fn exp2_64th_dd(j: u32) -> DD {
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

/// 2^d - 1 for |d| ≤ 1/32 in double-double, by Taylor's series of e^(d·log 2).
pub fn exp2m1_dd(d: DD) -> DD {
    let t = LN2.mul(d);
    let mut term = t;
    let mut sum = t;
    for n in 2..=16 {
        term = term.mul(t).div_d(n as f64);
        sum = sum.add(term);
    }
    sum
}

impl Func for Expf {
    fn name(&self) -> &'static str {
        "exp10f"
    }

    /// `2^-26 ≤ |x|` and `-150·log 2 < x < 128·log 2`: below 2^-26 the C returns `1 + x` (in the
    /// caller's mode, correctly rounded there); at `0x1.62e43p6` (the least binary32 above
    /// 128·log 2) and above, `2^200` rounded in the caller's mode; below `-0x1.9fe368p6` (the
    /// binary32 next to the greatest one below -150·log 2), `2^-200` rounded in the caller's mode.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3200_0000, 0x421a_209b), (0xb200_0000, 0xc234_9e36)]
    }

    /// The integers 1 ≤ x ≤ 10, where 10^x is a binary32 that the C returns exactly.
    fn special(&self, x: f32) -> bool {
        x >= 1.0 && x <= 10.0 && x == x.trunc()
    }

    /// The reduction of `Mathri.Exp.efKerM`, rounded in `m`.
    fn reduce(&self, x: f32, m: Mode) -> Red {
        let xd = x as f64;
        let t = mul(xd, IH, m);
        let s = add(t, SH, m);
        let kd = sub(s, SH, m);
        let rh = sub(t, kd, m);
        let r = add(rh, mul(xd, IL, m), m);
        Red::new(r, (kd * 64.0) as i64)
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

    /// The criterion's interval (`Affine::bounds`), within `delta()` of `2^r - 1`.
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let i = self.ideal(red.r);
        let d = DD::new(delta());
        let (ilo, ihi) = (i.sub(d), i.add(d));
        (
            if lo.lt(ilo) { ilo } else { lo },
            if ihi.lt(hi) { ihi } else { hi },
        )
    }

    /// `e^x/te - 1 = 2^(j/64)·2^d/T[j] - 1` with `d = x/log 2 - k/64` (not r: the reduction's
    /// error is in the target).
    fn target(&self, x: f32, red: Red) -> DD {
        let j = (red.k & 63) as usize;
        let d = INV_LN2
            .mul_d(x as f64)
            .sub(DD::new(red.k as f64 / 64.0));
        let e = exp2m1_dd(d);
        let g = self.t_dd[j];
        g.add(g.mul(e)).sub(DD::new(self.t[j])).div_d(self.t[j])
    }

    /// `2^r - 1`.
    fn ideal(&self, r: f64) -> DD {
        exp2m1_dd(DD::new(r))
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* T[j] = 2^(j/64), rounded to nearest. */\n";
        s += "static const double mathri_cellpoly_exp10f_T[64] = {\n";
        for row in self.t.chunks(3) {
            s += "   ";
            for t in row {
                s += &format!(" {},", hexf(*t));
            }
            s += "\n";
        }
        s += "};\n\n";
        if !exc.is_empty() {
            s += "/* The exceptions: inputs and a binary64 inside the cell of e^x on the 25-bit grid. */\n";
            s += &format!(
                "static const uint32_t mathri_cellpoly_exp10f_EX[{}] = {{",
                exc.len()
            );
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!(
                "static const double mathri_cellpoly_exp10f_EZ[{}] = {{",
                exc.len()
            );
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += "float mathri_cellpoly_exp10f(float x) {\n";
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        s += "  /* |x| < 2^-27: 1 + x, correctly rounded in the caller's mode */\n";
        s += "  if (ax < 0x32000000) return (float)(1.0 + (double)x);\n";
        s += "  if (ax >= 0x7f800000) {\n";
        s += "    if (ux == 0x7f800000) return x;\n";
        s += "    if (ux == 0xff800000) return 0.0f;\n";
        s += "    return x + x;\n";
        s += "  }\n";
        s += "  /* x > 128 log 2: an overflow in the caller's mode */\n";
        s += "  if (!(x < 0x1.344136p5f)) {\n";
        s += "    volatile double big = 0x1p200;\n";
        s += "    return (float)big;\n";
        s += "  }\n";
        s += "  /* x < -150 log 2: 0 < e^x < 2^-150, which rounds as 2^-200 in every mode */\n";
        s += "  if (x < -0x1.693c6ap5f) {\n";
        s += "    volatile double tiny = 0x1p-200;\n";
        s += "    return (float)tiny;\n";
        s += "  }\n";
        s += "  if (x >= 1.0f && x <= 10.0f && x == (float)(int)x) { float p = 1; for (int i = 0; i < (int)x; i++) p *= 10; return p; }\n";
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += "    if (ux == mathri_cellpoly_exp10f_EX[i]) return (float)mathri_cellpoly_exp10f_EZ[i];\n";
        }
        s += "  double xd = x;\n";
        s += "  double sh = 0x1.8p46;\n";
        s += &format!("  double t = xd * {};             /* exact */\n", hexf(IH));
        s += "  double sx = t + sh;               /* k = 64t rounded in the caller's mode */\n";
        s += &format!(
            "  double r = (t - (sx - sh)) + xd * {}; /* x/log 2 - k/64, |r| <= 1/63 */\n",
            hexf(IL)
        );
        s += "  uint64_t sb;\n";
        s += "  memcpy(&sb, &sx, 8);\n";
        s += "  int64_t k = (int64_t)(sb & 0xfffffffffffff) - 0x8000000000000;\n";
        s += &horner_c(self.powers(), coeffs, "r");
        s += "  uint64_t eb = (uint64_t)(1023 + (k >> 6)) << 52; /* 2^floor(k/64) */\n";
        s += "  double sc;\n";
        s += "  memcpy(&sc, &eb, 8);\n";
        s += "  double te = mathri_cellpoly_exp10f_T[k & 63] * sc;\n";
        s += "  return (float)(te + te * q);\n";
        s += "}\n";
        s
    }
}

