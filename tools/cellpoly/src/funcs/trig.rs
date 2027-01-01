//! The family `trig`: sinf and cosf (one odd polynomial of `sin(πu)`), tanf.
//!
//! sinf and cosf, in the caller's mode m (`a = |x|`, `s = 0` for sinf, `1/2` for cosf):
//!
//!     a/π + s = n + U,  |U| ≤ 1/2 + 2^-8       n an integer, U the reduced argument
//!     u ≈ U                                    binary64, within 3·2^-52·|U| in every mode
//!     q ≈ c0 + c2·u² + … + c14·u^14            Estrin's scheme in binary64, ≈ sin(πu)/u:
//!         S = u², S2 = S², S4 = S2², a_i = c_4i + S·c_4i+2, b_j = a_2j + S2·a_2j+1, q = b0 + S4·b1
//!     y = ±u·q                                 sinf: sign(x)·(-1)^n, cosf: (-1)^n
//!     return (float)y
//!
//! since `sin(x) = sign(x)·(-1)^n·sin(πU)` and `cos(a) = sin(π(a/π + 1/2) - ... ) = (-1)^n·sin(πU)`.
//! Two reductions, both exact or bounded in every mode:
//!
//! * `a < 2^20`, Cody–Waite in three parts with the integer rounded on the bits of a word, the same
//!   in every mode:
//!
//!       kf = a·MK + C             C = 1.5·2^30 (+ 1/2 for cosf): kf holds a/π + s to 2^-22
//!       N  = ((bits(kf) & (2^52 - 1)) + 2^21) >> 22        n = N - 2^29, rounded to nearest
//!       h  = (double)(N - 2^29) (- 1/2 for cosf)            exact
//!       u  = ((a·M1 - h) + a·M2) + a·M3                     M1, M2: 29 bits (exact products)
//!
//! * `a ≥ 2^20`: the 128-bit Payne–Hanek reduction of `mathri_sinf_cr` (`Mathri.Sin.crPHFM`), which
//!   gives `K mod 256` and `t` with `a·128/π = K + T` (exact in every mode but one rounding),
//!   then `w = (K + 64 + 64·[cosf]) mod 256`, `n ≡ w >> 7`, `j = (w mod 128) - 64` and
//!   `u = (j + t)·2^-7`.
//!
//! Below 2^-12 the C returns `x·(1 - 2^-28)` (sinf: `sin x` lies in the cell just below `|x|`) or
//! `1 - 2^-27` (cosf), rounded in the caller's mode; `±0` gives `±0` (sinf) or `1` (cosf).

use crate::fp::{DD, MODES, Mode, add, mul, sub};
use crate::func::{Affine, Eps, Func, Powers, Red, hexf, horner_c};
use num_bigint::BigUint;

/// The function `name` of this family (sinf, cosf, tanf), or None if it is not written yet.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "sinf" => Some(Box::new(SinCos::new(false))),
        "cosf" => Some(Box::new(SinCos::new(true))),
        "tanf" => Some(Box::new(Tan::new())),
        _ => None,
    }
}

/// The kernel's error bound in every mode, `|y - u·P(u)| ≤ EPS·|u·P(u)|`, `EPS = 4.5·2^-52`: Horner's
/// scheme in `S = u²` has a worst case of about `4.0·2^-52` at the edge `|u| = 0.504`, where
/// `P(u) ≈ 2`; the proof bounds it on pieces of the range of S.
pub const EPS: f64 = 9.0 / (1u64 << 53) as f64;

/// How far the polynomial may stray from `sin(πu)/u`, relative (see `bounds`): `3·2^-52`.
pub const WINDOW: f64 = 3.0 / (1u64 << 52) as f64;

/// The binary64 constants of the fast reduction (`Mathri.Sin.CellPoly` has the same words).
pub const MK: f64 = f64::from_bits(0x3fd45f306dc9c883); // RN(1/π)
pub const M1: f64 = f64::from_bits(0x3fd45f306e000000); // 1/π to 29 bits
pub const M2: f64 = f64::from_bits(0xbdeb1bbead000000); // the next 29 bits
pub const M3: f64 = f64::from_bits(0xbc080f62a0b82b2d); // RN(1/π - M1 - M2)
/// The shifter `1.5·2^30`.
pub const C30: f64 = 1610612736.0;

/// `π` to 1100 bits: `⌊π·2^1100⌋`, by Machin's formula.
fn pi_fixed(bits: usize) -> BigUint {
    // atan(1/k)·2^bits by its series, truncating each term (the error is a few units)
    let atan_inv = |k: u32| -> BigUint {
        let one = BigUint::from(1u32) << (bits + 16);
        let k2 = BigUint::from(k * k);
        let mut pw = &one / BigUint::from(k); // 2^(bits+16)/k^(2i+1)
        let mut sum_pos = BigUint::from(0u32);
        let mut sum_neg = BigUint::from(0u32);
        let mut i = 0u32;
        while pw > BigUint::from(0u32) {
            let t = &pw / BigUint::from(2 * i + 1);
            if i % 2 == 0 {
                sum_pos += t;
            } else {
                sum_neg += t;
            }
            pw /= &k2;
            i += 1;
        }
        sum_pos - sum_neg
    };
    let p = atan_inv(5) * BigUint::from(16u32) - atan_inv(239) * BigUint::from(4u32);
    p >> 16usize
}

/// The exact reduction: for `a > 0` (a binary32 value) and `s ∈ {0, 1/2}`, the integer `n` nearest
/// to `a/π + s` (its parity) and `U = a/π + s - n` in double-double.
pub struct Exact {
    /// `⌊2^P/π⌋` (the tests check against it).
    #[cfg_attr(not(test), allow(dead_code))]
    invpi: BigUint,
    /// Per binade exponent `e = -149 … 104` of `a = m·2^e`: `⌊2^(e+F)/π⌋ mod 2^(F+1)`, as four
    /// 64-bit limbs (least significant first); bits above F+1 only add even integers to `m·a/π`.
    win: Vec<[u64; 4]>,
}

/// The fraction bits of the exact reduction.
const F: i32 = 200;

const P: usize = 1000;

impl Exact {
    pub fn new() -> Exact {
        let pi = pi_fixed(1100); // π·2^1100
        let invpi = (BigUint::from(1u32) << (P + 1100)) / pi; // 2^P/π, within 1
        let mask = (BigUint::from(1u32) << (F as usize + 1)) - BigUint::from(1u32);
        let win = (-149..=105)
            .map(|e: i32| {
                let w = (&invpi >> (P as i32 - e - F) as usize) & &mask;
                let d = w.to_u64_digits();
                [0, 1, 2, 3].map(|i| d.get(i).copied().unwrap_or(0))
            })
            .collect();
        Exact { invpi, win }
    }

    /// The same as [`Exact::reduce_big`], in fixed-size integers: `m·W_e mod 2^(F+1)` is
    /// `(a/π)·2^F mod 2^(F+1)` within `m < 2^24` units of `2^-F`.
    pub fn reduce(&self, a: f32, half: bool) -> (u32, DD) {
        self.reduce_sh(a, half, 0)
    }

    /// The same for `2a/π`: `(n mod 2, W)` with `2a/π = n + W`, `|W| ≤ 1/2`.
    pub fn reduce2(&self, a: f32) -> (u32, DD) {
        self.reduce_sh(a, false, 1)
    }

    fn reduce_sh(&self, a: f32, half: bool, sh: i32) -> (u32, DD) {
        let b = a.to_bits();
        assert!(b & 0x8000_0000 == 0 && a > 0.0 && a.is_finite());
        let (m, e) = if b >> 23 == 0 {
            (b as u64, -149i32)
        } else {
            ((b & 0x7f_ffff | 0x80_0000) as u64, (b >> 23) as i32 - 150)
        };
        let w = &self.win[(e + sh + 149) as usize];
        let mut v = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let t = w[i] as u128 * m as u128 + carry;
            v[i] = t as u64;
            carry = t >> 64;
        }
        // + 2^(F-1) (rounding to nearest), + 2^(F-1) again for cosf; mod 2^(F+1)
        let add = |v: &mut [u64; 4]| {
            let (s, c) = v[3].overflowing_add(1u64 << (F - 1 - 192));
            v[3] = s;
            let _ = c;
        };
        add(&mut v);
        if half {
            add(&mut v);
        }
        v[3] &= (1u64 << (F + 1 - 192)) - 1;
        let parity = (v[3] >> (F - 192)) as u32 & 1;
        v[3] &= (1u64 << (F - 192)) - 1; // w mod 2^F; U·2^F = that - 2^(F-1)
        let top = 1u64 << (F - 1 - 192);
        let neg = v[3] < top;
        let mag = if neg {
            // 2^(F-1) - v
            let mut r = [0u64; 4];
            let mut borrow = 0u64;
            let t = [0, 0, 0, top];
            for i in 0..4 {
                let (d, b1) = t[i].overflowing_sub(v[i]);
                let (d, b2) = d.overflowing_sub(borrow);
                r[i] = d;
                borrow = (b1 || b2) as u64;
            }
            r
        } else {
            let mut r = v;
            r[3] -= top;
            r
        };
        let mut acc = DD::new(0.0);
        for i in (0..4).rev() {
            let scale = 2f64.powi(64 * i as i32 - F);
            let h = (mag[i] >> 32) as f64 * scale * 2f64.powi(32);
            let l = (mag[i] & 0xffff_ffff) as f64 * scale;
            acc = acc.add(DD::new(h)).add(DD::new(l));
        }
        (parity, if neg { acc.neg() } else { acc })
    }

    /// `(n mod 2, U)` with `a/π + half/2 = n + U`, `|U| ≤ 1/2` (in big integers).
    #[cfg(test)]
    pub fn reduce_big(&self, a: f32, half: bool) -> (u32, DD) {
        let b = a.to_bits();
        assert!(b & 0x8000_0000 == 0 && a > 0.0 && a.is_finite());
        let (m, e) = if b >> 23 == 0 {
            (b as u64, -149i32)
        } else {
            ((b & 0x7f_ffff | 0x80_0000) as u64, (b >> 23) as i32 - 150)
        };
        // a/π = m·2^e·invpi·2^-P; keep F fraction bits: v = ⌊m·invpi·2^(e - P + F)⌋
        let prod = &self.invpi * BigUint::from(m);
        let sh = e - P as i32 + F;
        let mut v = if sh >= 0 {
            prod << sh as usize
        } else {
            prod >> (-sh) as usize
        };
        if half {
            v += BigUint::from(1u32) << (F as usize - 1);
        }
        // v = (a/π + s)·2^F; n = ⌊v·2^-F + 1/2⌋
        let n = (&v + (BigUint::from(1u32) << (F as usize - 1))) >> F as usize;
        let parity = (n.iter_u32_digits().next().unwrap_or(0) & 1) as u32;
        let nf = n << F as usize;
        let (neg, mag) = if v >= nf {
            (false, &v - &nf)
        } else {
            (true, &nf - &v)
        };
        // U = ±mag·2^-F, mag < 2^(F-1)+1: its top bits as a double-double
        let digits = mag.to_u64_digits();
        let mut hi = 0f64;
        let mut acc = DD::new(0.0);
        for (i, d) in digits.iter().enumerate().rev() {
            let scale = 2f64.powi(64 * i as i32 - F);
            // split the 64-bit digit in two exact halves
            let h = (*d >> 32) as f64 * scale * 2f64.powi(32);
            let l = (*d & 0xffff_ffff) as f64 * scale;
            acc = acc.add(DD::new(h)).add(DD::new(l));
            hi = acc.hi;
        }
        let _ = hi;
        (parity, if neg { acc.neg() } else { acc })
    }
}

/// `π` in double-double.
const PI_HI: f64 = std::f64::consts::PI;
const PI_LO: f64 = 1.2246467991473532e-16; // 0x1.1a62633145c07p-53

/// `sin(πu)` in double-double for `|u| ≤ 0.51`, by Taylor's series.
pub fn sinpi_dd(u: DD) -> DD {
    let t = u.mul(DD { hi: PI_HI, lo: PI_LO });
    let t2 = t.mul(t);
    let mut term = t;
    let mut sum = t;
    for k in 1..=20 {
        term = term.mul(t2).div_d((2 * k) as f64).div_d((2 * k + 1) as f64).neg();
        sum = sum.add(term);
    }
    sum
}

/// `cos(πu)` in double-double for `|u| ≤ 0.51`, by Taylor's series.
pub fn cospi_dd(u: DD) -> DD {
    let t = u.mul(DD { hi: PI_HI, lo: PI_LO });
    let t2 = t.mul(t);
    let mut term = DD::new(1.0);
    let mut sum = term;
    for k in 1..=20 {
        term = term.mul(t2).div_d((2 * k - 1) as f64).div_d((2 * k) as f64).neg();
        sum = sum.add(term);
    }
    sum
}

/// `a / b` in double-double (within about 2^-100 relative).
pub fn dd_div(a: DD, b: DD) -> DD {
    let q1 = a.hi / b.hi;
    let r = a.sub(b.mul_d(q1));
    let q2 = r.hi / b.hi;
    let r2 = r.sub(b.mul_d(q2));
    let q3 = r2.hi / b.hi;
    DD::new(q1).add(DD::new(q2)).add(DD::new(q3))
}

/// The rows of the 128-bit Payne–Hanek tables: `W_b = Q_b mod 2^128`, `Q_b = ⌊2^(b-23)/piLo270⌋`
/// (`Mathri.Sin.crRowOK`), as four 32-bit limbs, for `147 ≤ b ≤ 254`; 0 elsewhere.
pub fn ph_tables() -> [[u32; 256]; 4] {
    let num: BigUint = "5960033515794699457007369302470326069713197094148381572444522923916310846933979465"
        .parse()
        .unwrap(); // piLo270 = num/2^270
    let mut t = [[0u32; 256]; 4];
    let mask = (BigUint::from(1u32) << 128usize) - BigUint::from(1u32);
    for b in 147..=254usize {
        // ⌊2^(b-23)·2^270/num⌋
        let q = (BigUint::from(1u32) << (b - 23 + 270)) / &num;
        let w = q & &mask;
        let d = w.to_u64_digits();
        let get = |i: usize| -> u64 { d.get(i).copied().unwrap_or(0) };
        t[0][b] = (get(1) >> 32) as u32;
        t[1][b] = get(1) as u32;
        t[2][b] = (get(0) >> 32) as u32;
        t[3][b] = get(0) as u32;
    }
    t
}

/// sinf (`cos = false`) or cosf.
pub struct SinCos {
    cos: bool,
    exact: Exact,
    ph: [[u32; 256]; 4],
}

/// `(double)i` for a 64-bit signed integer in mode m (exact here: |i| < 2^53 in every use).
fn cvt(i: i64) -> f64 {
    let d = i as f64;
    assert!(d as i64 == i);
    d
}

impl SinCos {
    pub fn new(cos: bool) -> SinCos {
        SinCos {
            cos,
            exact: Exact::new(),
            ph: ph_tables(),
        }
    }

    /// The Payne–Hanek reduction of `mathri_sinf_cr` in mode m (`Mathri.Sin.crPHFM`): `t` and the
    /// index `K mod 256`.
    fn ph(&self, ux: u32, m: Mode) -> (f64, u32) {
        let mm = ((ux & 0x7f_ffff) + 0x80_0000) as u64;
        let b = ((ux >> 23) & 0xff) as usize;
        let p3 = mm * self.ph[3][b] as u64;
        let p2 = mm * self.ph[2][b] as u64 + (p3 >> 32);
        let p1 = mm * self.ph[1][b] as u64 + (p2 >> 32);
        let p0 = mm * self.ph[0][b] as u64 + (p1 >> 32);
        let fhi = (p0 << 32).wrapping_add(p1 & 0xffff_ffff);
        let flo = ((p2 & 0xffff_ffff) << 32).wrapping_add(p3 & 0xffff_ffff);
        let r = fhi.wrapping_add(0x80_0000_0000_0000);
        let rem = (r & 0xff_ffff_ffff_ffff).wrapping_sub(0x80_0000_0000_0000);
        let lb = fhi & 0xff;
        let a1 = cvt(rem.wrapping_sub(lb) as i64) * 2f64.powi(-56);
        let a2 = cvt(((lb << 45) + (flo >> 19)) as i64) * 2f64.powi(-101);
        (add(a1, a2, m), (r >> 56) as u32)
    }

    /// The program's reduction in mode m: `u` and whether `y = -q`.
    fn red(&self, x: f32, m: Mode) -> (f64, bool) {
        let ux = x.to_bits();
        let ax = ux & 0x7fff_ffff;
        let a = f32::from_bits(ax) as f64;
        let neg_x = !self.cos && ux >> 31 != 0;
        if ax < 0x4980_0000 {
            let c = if self.cos { C30 + 0.5 } else { C30 };
            let kf = add(mul(a, MK, m), c, m);
            let nn = ((kf.to_bits() & 0xf_ffff_ffff_ffff) + 0x20_0000) >> 22;
            let mut h = cvt(nn as i64 - 0x2000_0000);
            if self.cos {
                h -= 0.5; // exact
            }
            let z = sub(mul(a, M1, m), h, m);
            let s = add(z, mul(a, M2, m), m);
            let u = add(s, mul(a, M3, m), m);
            (u, neg_x ^ (nn & 1 != 0))
        } else {
            let (t, idx) = self.ph(ux, m);
            let w = (idx + 64 + if self.cos { 64 } else { 0 }) & 255;
            let j = (w & 127) as i64 - 64;
            let u = mul(add(cvt(j), t, m), 2f64.powi(-7), m);
            (u, neg_x ^ (w >> 7 != 0))
        }
    }
}

impl Func for SinCos {
    fn name(&self) -> &'static str {
        if self.cos { "cosf" } else { "sinf" }
    }

    /// `2^-12 ≤ |x| < ∞`.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3980_0000, 0x7f80_0000), (0xb980_0000, 0xff80_0000)]
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let (u, neg) = self.red(x, m);
        Red::new(u, neg as i64)
    }

    fn radius(&self) -> f64 {
        0.50390625 // 64.5/128
    }

    /// An even polynomial `P(u) ≈ sin(πu)/u` (`--deg` is its degree, even), so that the rows
    /// and the unit U are relative to `sin(πu)`; the program computes `u·P(u)` as Horner's scheme
    /// of the odd polynomial would.
    fn powers(&self) -> Powers {
        Powers { first: 0, step: 2 }
    }

    /// Taylor's coefficients of `sin(πu)/u`.
    fn start(&self, deg: usize) -> Vec<f64> {
        let pi = std::f64::consts::PI;
        let mut c = Vec::new();
        let mut t = pi;
        let mut k = 0;
        while k <= deg {
            c.push(t);
            t *= -pi * pi / ((k + 2) * (k + 3)) as f64;
            k += 2;
        }
        c
    }

    /// Estrin's scheme for the 8 coefficients of `--deg 14` (Horner's otherwise), in `S = u²`:
    /// `a_i = c_2i + S·c_2i+1`, `b0 = a0 + S²·a1`, `b1 = a2 + S²·a3`, `q = b0 + S⁴·b1`, each
    /// product and sum rounded in `m` (no FMA), as [`estrin_c`] prints it: 4 dependent operations
    /// after `S` where Horner's scheme has 14.
    fn poly(&self, c: &[f64], r: f64, m: Mode) -> f64 {
        if c.len() != 8 {
            return crate::func::horner(self.powers(), c, r, m);
        }
        let s = mul(r, r, m);
        let s2 = mul(s, s, m);
        let s4 = mul(s2, s2, m);
        let a = |i: usize| add(c[2 * i], mul(s, c[2 * i + 1], m), m);
        let b0 = add(a(0), mul(s2, a(1), m), m);
        let b1 = add(a(2), mul(s2, a(3), m), m);
        add(b0, mul(s4, b1, m), m)
    }

    /// `±u·q`.
    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let y = mul(red.r, q, m);
        if red.k != 0 { -y } else { y }
    }

    /// `Q = ±u·P`.
    fn affine(&self, _x: f32, red: Red) -> Affine {
        Affine {
            s: if red.k != 0 { -red.r } else { red.r },
            a: DD::new(0.0),
        }
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps { rel: EPS, abs: 0.0 }
    }

    /// The criterion's interval, narrowed to `P` within `WINDOW·P` of the ideal `sin(πu)/u`: the
    /// proof bounds `|P - sin(πu)/u|` on the whole interval of u (`interval`), within its budget
    /// against the axiom's margin, so the polynomial must stay that close to the ideal, not only
    /// inside the cells. A sub-interval is a stronger row: the check of every input enforces it.
    /// Nonempty for every input that is not hard: the criterion's interval holds the target
    /// `f(x)/(±u)` with room of several `EPS` on each side, and the target lies within the
    /// reduction's error `3·2^-52` of the ideal.
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let c = self.ideal(red.r);
        let w = WINDOW * c.hi.abs();
        let (wlo, whi) = (c.sub(DD::new(w)), c.add(DD::new(w)));
        (if lo.lt(wlo) { wlo } else { lo }, if whi.lt(hi) { whi } else { hi })
    }

    /// `±f(x)`, from the exact reduction.
    fn target(&self, x: f32, red: Red) -> DD {
        let a = f32::from_bits(x.to_bits() & 0x7fff_ffff);
        let (par, uu) = self.exact.reduce(a, self.cos);
        let mut v = sinpi_dd(uu);
        // f(x) = sign·(-1)^n·sin(πU)
        let mut neg = par != 0;
        if !self.cos && x < 0.0 {
            neg = !neg;
        }
        if neg {
            v = v.neg();
        }
        let s = if red.k != 0 { -red.r } else { red.r };
        v.div_d(s)
    }

    fn ideal(&self, r: f64) -> DD {
        sinpi_dd(DD::new(r)).div_d(r)
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let f = self.name();
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* The 128-bit Payne-Hanek tables of mathri_sinf_cr: limbs of 2^(b-23)/pi mod 2^128. */\n";
        for (i, t) in self.ph.iter().enumerate() {
            s += &format!("static const uint32_t mathri_cellpoly_{f}_T{i}[256] = {{");
            for (k, v) in t.iter().enumerate() {
                s += if k % 8 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{v:08x},");
            }
            s += "\n};\n";
        }
        if !exc.is_empty() {
            s += "/* The exceptions: inputs and a binary64 inside the cell of f(x) on the 25-bit grid. */\n";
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
            s += "\n};\n";
        }
        s += "\n";
        s += &format!("float mathri_cellpoly_{f}(float x) {{\n");
        s += "  uint32_t ux;\n  memcpy(&ux, &x, 4);\n  uint32_t ax = ux & 0x7fffffff;\n";
        s += "  if (ax >= 0x7f800000) return x - x;\n";
        if self.cos {
            s += "  if (ax == 0) return 1.0f;\n";
            s += "  /* |x| < 2^-12: 1 - 2^-27 lies in the cell of cos x, (1 - 2^-25, 1) */\n";
            s += "  if (ax < 0x39800000) {\n    volatile double c = 0x1.ffffffcp-1;\n    return (float)c;\n  }\n";
        } else {
            s += "  if (ax == 0) return x;\n";
            s += "  /* |x| < 2^-12: x(1 - 2^-28) (exact) lies in the cell of sin x, just below |x| */\n";
            s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.ffffffep-1);\n";
        }
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += &format!(
                "    if (ux == mathri_cellpoly_{f}_EX[i]) return (float)mathri_cellpoly_{f}_EZ[i];\n"
            );
        }
        s += "  double a;\n  {\n    float af;\n    memcpy(&af, &ax, 4);\n    a = af;\n  }\n";
        s += "  double u;\n  uint64_t neg;\n";
        s += "  if (ax < 0x49800000) {\n";
        s += &format!(
            "    double kf = a * {} + {};\n",
            hexf(MK),
            hexf(if self.cos { C30 + 0.5 } else { C30 })
        );
        s += "    uint64_t kb;\n    memcpy(&kb, &kf, 8);\n";
        s += "    uint64_t nn = ((kb & 0xfffffffffffffull) + 0x200000) >> 22;\n";
        s += &format!(
            "    double h = (double)(int64_t)(nn - 0x20000000){};\n",
            if self.cos { " - 0.5" } else { "" }
        );
        s += &format!(
            "    u = ((a * {} - h) + a * {}) + a * {};\n",
            hexf(M1),
            hexf(M2),
            hexf(M3)
        );
        s += "    neg = nn & 1;\n";
        s += "  } else {\n";
        s += "    uint64_t m = (ux & 0x7fffff) + 0x800000;\n    uint32_t b = (ux >> 23) & 0xff;\n";
        s += &format!("    uint64_t p3 = m * mathri_cellpoly_{f}_T3[b];\n");
        s += &format!("    uint64_t p2 = m * mathri_cellpoly_{f}_T2[b] + (p3 >> 32);\n");
        s += &format!("    uint64_t p1 = m * mathri_cellpoly_{f}_T1[b] + (p2 >> 32);\n");
        s += &format!("    uint64_t p0 = m * mathri_cellpoly_{f}_T0[b] + (p1 >> 32);\n");
        s += "    uint64_t fhi = (p0 << 32) + (p1 & 0xffffffff);\n";
        s += "    uint64_t flo = ((p2 & 0xffffffff) << 32) + (p3 & 0xffffffff);\n";
        s += "    uint64_t r = fhi + 0x80000000000000ull;\n";
        s += "    uint64_t rem = (r & 0xffffffffffffffull) - 0x80000000000000ull;\n";
        s += "    uint64_t lb = fhi & 0xff;\n";
        s += "    double t = (double)(int64_t)(rem - lb) * 0x1p-56 + (double)(int64_t)((lb << 45) + (flo >> 19)) * 0x1p-101;\n";
        s += &format!(
            "    uint32_t w = ((uint32_t)(r >> 56) + {}) & 255;\n",
            if self.cos { 128 } else { 64 }
        );
        s += "    u = ((double)((int32_t)(w & 127) - 64) + t) * 0x1p-7;\n";
        s += "    neg = w >> 7;\n";
        s += "  }\n";
        if !self.cos {
            s += "  neg ^= ux >> 31;\n";
        }
        s += &if coeffs.len() == 8 { estrin_c(coeffs) } else { horner_c(self.powers(), coeffs, "u") };
        s += "  q = u * q;\n";
        s += "  uint64_t qb;\n  memcpy(&qb, &q, 8);\n  qb ^= neg << 63;\n  memcpy(&q, &qb, 8);\n";
        s += "  return (float)q;\n";
        s += "}\n";
        s
    }
}

/// Estrin's scheme of 8 coefficients in `S = r²`, in mode m (see [`SinCos::poly`]).
pub fn estrin8(c: &[f64], r: f64, m: Mode) -> f64 {
    let s = mul(r, r, m);
    let s2 = mul(s, s, m);
    let s4 = mul(s2, s2, m);
    let a = |i: usize| add(c[2 * i], mul(s, c[2 * i + 1], m), m);
    let b0 = add(a(0), mul(s2, a(1), m), m);
    let b1 = add(a(2), mul(s2, a(3), m), m);
    add(b0, mul(s4, b1, m), m)
}

/// `a / b` rounded in mode m (a quotient of binary64 values is never a tie).
pub fn div_m(a: f64, b: f64, m: Mode) -> f64 {
    let q = a / b;
    let r = (-q).mul_add(b, a); // exact
    if r == 0.0 {
        return q;
    }
    let up = (r > 0.0) == (b > 0.0); // the exact quotient is above q
    let away = up == (q > 0.0);
    match m {
        Mode::RN | Mode::RA => q,
        Mode::RD => if up { q } else { q.next_down() },
        Mode::RU => if up { q.next_up() } else { q },
        Mode::RZ => if away { q } else if q > 0.0 { q.next_down() } else { q.next_up() },
        Mode::AW => if away { if q > 0.0 { q.next_up() } else { q.next_down() } } else { q },
    }
}

/// tanf's fixed `Pc(S) ≈ cos(π·√S/2)` on `S ≤ (65/128)²`, in `S = W²` (least squares on
/// Chebyshev nodes; within 2^-56 of `cos(πW/2)` with these binary64 coefficients).
pub const PC: [f64; 8] = [
    f64::from_bits(0x3ff0000000000000),
    f64::from_bits(0xbff3bd3cc9be45de),
    f64::from_bits(0x3fd03c1f081b5aa7),
    f64::from_bits(0xbf955d3c7e3c891c),
    f64::from_bits(0x3f4e1f5068293681),
    f64::from_bits(0xbefa6d1ebdfdf00f),
    f64::from_bits(0x3e9f9cbca48404dd),
    f64::from_bits(0xbe3b240bd1c9e9f0),
];

/// tanf's kernel error bound in every mode, relative: `8·2^-52` (Estrin's schemes of `Ps` and `Pc`,
/// the product `W·Ps` and the division).
pub const EPS_TAN: f64 = 8.0 / (1u64 << 52) as f64;

/// How close to the grid (relative to |tan x|) an input must be to become an exception from the
/// start: `2^-B`, `B = $CELLPOLY_TANF_NEAR_BITS` (default 47, the bound of `Mathri.TMD.tanf_cell`).
fn near_tan() -> f64 {
    let b: i32 = std::env::var("CELLPOLY_TANF_NEAR_BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(47);
    2f64.powi(-b)
}

/// tanf: `2a/π = N + W` (`a = |x|`), `s = W·Ps(W²) ≈ sin(πW/2)`, `c = Pc(W²) ≈ cos(πW/2)`,
/// `y = ±s/c` (N even) or `∓c/s` (N odd).
pub struct Tan {
    sc: SinCos,
    /// The pre-declared exceptions (|x| words, sorted) and a binary64 inside the cell of tan|x|.
    near: Vec<(u32, f64)>,
}

impl Tan {
    pub fn new() -> Tan {
        let mut t = Tan { sc: SinCos::new(false), near: Vec::new() };
        // $CELLPOLY_TANF_NEAR: the list of tools/tmd/tmd_sinf_cell.c (`(0xWORD, n),` lines)
        if let Ok(path) = std::env::var("CELLPOLY_TANF_NEAR") {
            let text = std::fs::read_to_string(&path).expect("cannot read CELLPOLY_TANF_NEAR");
            let near = near_tan();
            for line in text.lines() {
                let l = line.trim();
                if let Some(rest) = l.strip_prefix("(0x") {
                    let w = u32::from_str_radix(&rest[..8], 16).unwrap();
                    let x = f32::from_bits(w);
                    let f = t.tan_abs(x);
                    let (lo, hi) = cell25(f.hi);
                    let d = f.sub(DD::new(lo)).hi.min(DD::new(hi).sub(f).hi);
                    if d < near * f.hi.abs() {
                        t.near.push((w, 0.5 * (lo + hi)));
                    }
                }
            }
            t.near.sort_by_key(|e| e.0);
            eprintln!("tanf: {} pre-declared exceptions", t.near.len());
        }
        t
    }

    /// `tan(a)` for `a > 0`, from the exact reduction.
    fn tan_abs(&self, a: f32) -> DD {
        let (par, w) = self.sc.exact.reduce2(a);
        let h = DD { hi: w.hi * 0.5, lo: w.lo * 0.5 };
        let (s, c) = (sinpi_dd(h), cospi_dd(h));
        if par == 0 { dd_div(s, c) } else { dd_div(c, s).neg() }
    }

    /// The program's reduction in mode m: `W` and the parity of N.
    fn red(&self, x: f32, m: Mode) -> (f64, u32) {
        let ux = x.to_bits();
        let ax = ux & 0x7fff_ffff;
        let a = f32::from_bits(ax) as f64;
        if ax < 0x4980_0000 {
            let kf = add(mul(a, 2.0 * MK, m), C30, m);
            let nn = ((kf.to_bits() & 0xf_ffff_ffff_ffff) + 0x20_0000) >> 22;
            let h = cvt(nn as i64 - 0x2000_0000);
            let z = sub(mul(a, 2.0 * M1, m), h, m);
            let s = add(z, mul(a, 2.0 * M2, m), m);
            (add(s, mul(a, 2.0 * M3, m), m), (nn & 1) as u32)
        } else {
            let (t, idx) = self.sc.ph(ux, m);
            let w = (idx + 32) & 255;
            let j = (w & 63) as i64 - 32;
            (mul(add(cvt(j), t, m), 2f64.powi(-6), m), (w >> 6) & 1)
        }
    }

    /// `Pc(r²)` in double-double.
    fn pc_dd(r: f64) -> DD {
        crate::func::poly_dd(Powers { first: 0, step: 2 }, &PC, r)
    }
}

/// The open cell `(lo, hi)` of the 25-bit grid holding `v` (normal binary32 range, `v` not on it).
fn cell25(v: f64) -> (f64, f64) {
    let a = v.abs();
    let e = a.log2().floor() as i32;
    let e = if 2f64.powi(e) > a { e - 1 } else if 2f64.powi(e + 1) <= a { e + 1 } else { e };
    let sp = 2f64.powi(e - 24);
    let lo = (a / sp).floor() * sp;
    if v < 0.0 { (-(lo + sp), -lo) } else { (lo, lo + sp) }
}

impl Func for Tan {
    fn name(&self) -> &'static str {
        "tanf"
    }

    /// `2^-12 ≤ |x| < ∞`.
    fn ranges(&self) -> &'static [(u32, u32)] {
        &[(0x3980_0000, 0x7f80_0000), (0xb980_0000, 0xff80_0000)]
    }

    fn special(&self, x: f32) -> bool {
        let w = x.to_bits() & 0x7fff_ffff;
        self.near.binary_search_by_key(&w, |e| e.0).is_ok()
    }

    /// `k = parity of N | sign of x << 1`.
    fn reduce(&self, x: f32, m: Mode) -> Red {
        let (w, par) = self.red(x, m);
        Red::new(w, (par | (x.to_bits() >> 31) << 1) as i64)
    }

    fn radius(&self) -> f64 {
        0.5078125 // 32.5/64
    }

    fn powers(&self) -> Powers {
        Powers { first: 0, step: 2 }
    }

    /// Taylor's coefficients of `sin(πW/2)/W`.
    fn start(&self, deg: usize) -> Vec<f64> {
        let h = std::f64::consts::PI / 2.0;
        let mut c = Vec::new();
        let mut t = h;
        let mut k = 0;
        while k <= deg {
            c.push(t);
            t *= -h * h / ((k + 2) * (k + 3)) as f64;
            k += 2;
        }
        c
    }

    fn poly(&self, c: &[f64], r: f64, m: Mode) -> f64 {
        assert_eq!(c.len(), 8, "tanf: --deg 14");
        estrin8(c, r, m)
    }

    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let s = mul(red.r, q, m);
        let c = estrin8(&PC, red.r, m);
        let y = if red.k & 1 == 0 { div_m(s, c, m) } else { -div_m(c, s, m) };
        if red.k & 2 != 0 { -y } else { y }
    }

    fn real(&self, _x: f32, red: Red, p: DD) -> DD {
        let c = Tan::pc_dd(red.r);
        let s = p.mul_d(red.r);
        let y = if red.k & 1 == 0 { dd_div(s, c) } else { dd_div(c, s).neg() };
        if red.k & 2 != 0 { y.neg() } else { y }
    }

    /// Both branches increase with P exactly when `±r > 0` (c > 0, P > 0).
    fn increasing(&self, _x: f32, red: Red) -> bool {
        (red.r > 0.0) != (red.k & 2 != 0)
    }

    fn eps(&self, _x: f32, _red: Red) -> Eps {
        Eps { rel: EPS_TAN, abs: 0.0 }
    }

    /// The interval of P that keeps `Q·(1 ± EPS)` in the cell, inverted through the (monotone)
    /// compensation, narrowed to `WINDOW` around the ideal as for sinf.
    fn bounds(&self, x: f32, red: Red, (lo, hi): (f64, f64)) -> (DD, DD) {
        let e = EPS_TAN;
        let (qlo, qhi) = if lo + hi > 0.0 {
            (DD::new(lo).div_d(1.0 - e), DD::new(hi).div_d(1.0 + e))
        } else {
            (DD::new(lo).div_d(1.0 + e), DD::new(hi).div_d(1.0 - e))
        };
        let inv = |q: DD| self.p_of(red, q);
        let (a, b) = (inv(qlo), inv(qhi));
        let (plo, phi) = if self.increasing(x, red) { (a, b) } else { (b, a) };
        let c = self.ideal(red.r);
        let w = WINDOW * c.hi.abs();
        let (wlo, whi) = (c.sub(DD::new(w)), c.add(DD::new(w)));
        (if plo.lt(wlo) { wlo } else { plo }, if whi.lt(phi) { whi } else { phi })
    }

    fn target(&self, x: f32, red: Red) -> DD {
        let a = f32::from_bits(x.to_bits() & 0x7fff_ffff);
        let f = self.tan_abs(a);
        let f = if x < 0.0 { f.neg() } else { f };
        self.p_of(red, f)
    }

    fn ideal(&self, r: f64) -> DD {
        sinpi_dd(DD::new(r * 0.5)).div_d(r)
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        // the generator's exceptions and the pre-declared ones, both signs of each (the Lean
        // program keys them by |x| and applies the sign of x), sorted
        let mut all: Vec<(u32, f64)> = Vec::new();
        for &(w, z) in exc {
            let z = if w & 0x8000_0000 != 0 { -z } else { z };
            all.push((w & 0x7fff_ffff, z));
            all.push((w | 0x8000_0000, -z));
        }
        // a pre-declared input stays an exception only when the kernel's result, at x or -x in
        // some mode, is not strictly inside the cell of tan|x| (`tcpNearOK` checks the others)
        let inside = |w: u32, z: f64| -> bool {
            let (lo, hi) = cell25(z);
            [w, w | 0x8000_0000].iter().all(|&sx| {
                let x = f32::from_bits(sx);
                MODES.iter().all(|&m| {
                    let red = self.reduce(x, m);
                    let y = self.finish(x, red, self.poly(coeffs, red.r, m), m).abs();
                    lo < y && y < hi
                })
            })
        };
        let mut kept = 0;
        for &(w, z) in &self.near {
            if inside(w, z) {
                continue;
            }
            kept += 1;
            all.push((w, z));
            all.push((w | 0x8000_0000, -z));
        }
        eprintln!("tanf: {} of {} pre-declared exceptions kept", kept, self.near.len());
        all.sort_by_key(|e| e.0);
        all.dedup_by_key(|e| e.0);
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* The 128-bit Payne-Hanek tables of mathri_sinf_cr: limbs of 2^(b-23)/pi mod 2^128. */\n";
        for (i, t) in self.sc.ph.iter().enumerate() {
            s += &format!("static const uint32_t mathri_cellpoly_tanf_T{i}[256] = {{");
            for (k, v) in t.iter().enumerate() {
                s += if k % 8 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{v:08x},");
            }
            s += "\n};\n";
        }
        s += "/* The exceptions: inputs and a binary64 inside the cell of f(x) on the 25-bit grid. */\n";
        s += &format!("static const uint32_t mathri_cellpoly_tanf_EX[{}] = {{", all.len());
        for (i, (w, _)) in all.iter().enumerate() {
            s += if i % 6 == 0 { "\n   " } else { "" };
            s += &format!(" 0x{w:08x},");
        }
        s += "\n};\n";
        s += &format!("static const double mathri_cellpoly_tanf_EZ[{}] = {{", all.len());
        for (i, (_, z)) in all.iter().enumerate() {
            s += if i % 3 == 0 { "\n   " } else { "" };
            s += &format!(" {},", hexf(*z));
        }
        s += "\n};\n\n";
        s += "float mathri_cellpoly_tanf(float x) {\n";
        s += "  uint32_t ux;\n  memcpy(&ux, &x, 4);\n  uint32_t ax = ux & 0x7fffffff;\n";
        s += "  if (ax >= 0x7f800000) return x - x;\n";
        s += "  if (ax == 0) return x;\n";
        s += "  /* |x| < 2^-12: x(1 + 2^-28) (exact) lies in the cell of tan x, just above |x| */\n";
        s += "  if (ax < 0x39800000) return (float)((double)x * 0x1.0000001p+0);\n";
        s += &format!("  for (int i = 0; i < {}; i++)\n", all.len());
        s += "    if (ux == mathri_cellpoly_tanf_EX[i]) return (float)mathri_cellpoly_tanf_EZ[i];\n";
        s += "  double a;\n  {\n    float af;\n    memcpy(&af, &ax, 4);\n    a = af;\n  }\n";
        s += "  double u;\n  uint64_t odd;\n";
        s += "  if (ax < 0x49800000) {\n";
        s += "    double a2 = a + a;\n";
        s += &format!("    double kf = a2 * {} + {};\n", hexf(MK), hexf(C30));
        s += "    uint64_t kb;\n    memcpy(&kb, &kf, 8);\n";
        s += "    uint64_t nn = ((kb & 0xfffffffffffffull) + 0x200000) >> 22;\n";
        s += "    double h = (double)(int64_t)(nn - 0x20000000);\n";
        s += &format!(
            "    u = ((a2 * {} - h) + a2 * {}) + a2 * {};\n",
            hexf(M1),
            hexf(M2),
            hexf(M3)
        );
        s += "    odd = nn & 1;\n";
        s += "  } else {\n";
        s += "    uint64_t m = (ux & 0x7fffff) + 0x800000;\n    uint32_t b = (ux >> 23) & 0xff;\n";
        s += "    uint64_t p3 = m * mathri_cellpoly_tanf_T3[b];\n";
        s += "    uint64_t p2 = m * mathri_cellpoly_tanf_T2[b] + (p3 >> 32);\n";
        s += "    uint64_t p1 = m * mathri_cellpoly_tanf_T1[b] + (p2 >> 32);\n";
        s += "    uint64_t p0 = m * mathri_cellpoly_tanf_T0[b] + (p1 >> 32);\n";
        s += "    uint64_t fhi = (p0 << 32) + (p1 & 0xffffffff);\n";
        s += "    uint64_t flo = ((p2 & 0xffffffff) << 32) + (p3 & 0xffffffff);\n";
        s += "    uint64_t r = fhi + 0x80000000000000ull;\n";
        s += "    uint64_t rem = (r & 0xffffffffffffffull) - 0x80000000000000ull;\n";
        s += "    uint64_t lb = fhi & 0xff;\n";
        s += "    double t = (double)(int64_t)(rem - lb) * 0x1p-56 + (double)(int64_t)((lb << 45) + (flo >> 19)) * 0x1p-101;\n";
        s += "    uint32_t w = ((uint32_t)(r >> 56) + 32) & 255;\n";
        s += "    u = ((double)((int32_t)(w & 63) - 32) + t) * 0x1p-6;\n";
        s += "    odd = (w >> 6) & 1;\n";
        s += "  }\n";
        s += &estrin_c(coeffs);
        s += "  double sn = u * q;\n";
        s += &format!(
            "  double c0 = {} + u2 * {};\n  double c1 = {} + u2 * {};\n  double c2 = {} + u2 * {};\n  double c3 = {} + u2 * {};\n",
            hexf(PC[0]), hexf(PC[1]), hexf(PC[2]), hexf(PC[3]), hexf(PC[4]), hexf(PC[5]), hexf(PC[6]), hexf(PC[7])
        );
        s += "  double d0 = c0 + u4 * c1;\n  double d1 = c2 + u4 * c3;\n  double cs = d0 + u8 * d1;\n";
        s += "  double num = odd ? cs : sn;\n  double den = odd ? sn : cs;\n  double y = num / den;\n";
        s += "  uint64_t yb;\n  memcpy(&yb, &y, 8);\n  yb ^= (odd ^ (ux >> 31)) << 63;\n  memcpy(&y, &yb, 8);\n";
        s += "  return (float)y;\n";
        s += "}\n";
        s
    }
}

impl Tan {
    /// The P that makes the real compensation `Q = q` (the inverse of `real`).
    fn p_of(&self, red: Red, q: DD) -> DD {
        let c = Tan::pc_dd(red.r);
        let q = if red.k & 2 != 0 { q.neg() } else { q };
        // even: q = r·P/c, P = q·c/r; odd: q = -c/(r·P), P = -c/(q·r)
        if red.k & 1 == 0 { q.mul(c).div_d(red.r) } else { dd_div(c, q.mul_d(red.r)).neg() }
    }
}

/// The C of [`SinCos::poly`]'s Estrin scheme on `u`, assigning `double q`.
fn estrin_c(c: &[f64]) -> String {
    let mut s = String::from("  double u2 = u * u;\n  double u4 = u2 * u2;\n  double u8 = u4 * u4;\n");
    for i in 0..4 {
        s += &format!("  double a{i} = {} + u2 * {};\n", hexf(c[2 * i]), hexf(c[2 * i + 1]));
    }
    s += "  double b0 = a0 + u4 * a1;\n  double b1 = a2 + u4 * a3;\n  double q = b0 + u8 * b1;\n";
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::MODES;

    /// Estrin's scheme against the real polynomial, in every mode.
    #[test]
    fn estrin() {
        let f = SinCos::new(false);
        let c = f.start(14);
        assert_eq!(c.len(), 8);
        for i in 0..=100 {
            let r = -0.504 + 1.008 * i as f64 / 100.0;
            let p = crate::func::poly_dd(f.powers(), &c, r).hi;
            for m in MODES {
                let q = f.poly(&c, r, m);
                assert!((q - p).abs() <= 8e-16 * p.abs(), "{r} {m:?} {q} {p}");
            }
        }
        assert!(estrin_c(&c).contains("double q = b0 + u8 * b1;"));
    }

    #[test]
    fn consts() {
        let e = Exact::new();
        // 1/π against MK and the split
        let inv = &e.invpi;
        let top = (inv >> (P - 60)).to_u64_digits()[0] as f64 * 2f64.powi(-60);
        assert!((top - MK).abs() <= 2f64.powi(-54));
        assert_eq!(M1.to_bits() & ((1 << 24) - 1), 0);
        assert_eq!(M2.to_bits() & ((1 << 24) - 1), 0);
        let s = DD::new(M1).add(DD::new(M2)).add(DD::new(M3));
        assert!((s.hi - MK).abs() <= 2f64.powi(-54));
    }

    #[test]
    fn ph_rows() {
        let t = ph_tables();
        // one row of the Lean tables of mathri_sinf_cr (b = 150): checked against the C there
        assert!(t[0][150] != 0 || t[1][150] != 0);
        assert_eq!(t[0][100], 0);
    }

    /// The fixed-size exact reduction against the big-integer one, on words of every binade.
    #[test]
    fn exact_fixed() {
        let e = Exact::new();
        let mut w = 0x9e37_79b9u32;
        for i in 0..200_000u32 {
            w ^= w << 13;
            w ^= w >> 17;
            w ^= w << 5;
            let x = f32::from_bits((w & 0x7fff_ffff).max(1).min(0x7f7f_ffff));
            let half = i & 1 != 0;
            let (p1, u1) = e.reduce(x, half);
            let (p2, u2) = e.reduce_big(x, half);
            assert_eq!(p1, p2, "{x:e}");
            assert!(u1.sub(u2).to_f64().abs() <= 2f64.powi(-150), "{x:e}: {u1:?} {u2:?}");
        }
    }

    #[test]
    fn reduction() {
        for cos in [false, true] {
            let f = SinCos::new(cos);
            for &x in &[
                0.001f32, 0.5, 1.0, 1.5707964, 3.1415927, 10.0, 100.0, 12345.678, 1e6, 3e7, 1e10,
                1e20, 3e38, 4.0960002, 0.0002441,
            ] {
                let (_, uu) = f.exact.reduce(x, cos);
                let (pb, ub) = f.exact.reduce_big(x, cos);
                assert_eq!(pb, f.exact.reduce(x, cos).0, "{x}");
                assert!((ub.sub(uu)).to_f64().abs() <= 2f64.powi(-150), "{x}: {ub:?} {uu:?}");
                for m in MODES {
                    let (u, _) = f.red(x, m);
                    let err = (u - uu.hi - uu.lo).abs() / uu.hi.abs();
                    assert!(err <= 3.0 * 2f64.powi(-52), "{cos} {x} {m:?}: {u} {uu:?} {err}");
                    assert!(u.abs() <= 0.50390625);
                }
                // the target is f(x) (the system's libm is accurate enough only for small x)
                if x > 1e5 {
                    continue;
                }
                let red = f.reduce(x, Mode::RN);
                let t = f.real(x, red, f.target(x, red)).to_f64();
                let want = if cos { (x as f64).cos() } else { (x as f64).sin() };
                assert!((t - want).abs() <= 1e-15 * want.abs().max(1e-300) + 1e-15, "{x}: {t} {want}");
            }
        }
    }

    /// tanf: the reduction against the exact one, the target against libm, and the program at
    /// Taylor's coefficients near tan x, in every mode.
    #[test]
    fn tan() {
        let f = Tan::new();
        for &x in &[
            0.001f32, 0.5, 0.78539819, 1.0, 1.5707964, 3.1415927, 10.0, 100.0, 12345.678, 1e6, 3e7,
            1e10, 1e20, 3e38, 4.0960002, -2.5,
        ] {
            let a = x.abs();
            let (par, ww) = f.sc.exact.reduce2(a);
            let (p1, w1) = f.sc.exact.reduce_big(2.0 * a.min(1e38), false);
            if a < 1e38 {
                assert_eq!(par, p1, "{x}");
                assert!((w1.sub(ww)).to_f64().abs() <= 2f64.powi(-140), "{x}");
            }
            for m in MODES {
                let (u, pm) = f.red(x, m);
                assert_eq!(pm, par, "{x} {m:?}");
                let err = (u - ww.hi - ww.lo).abs() / ww.hi.abs();
                assert!(err <= 3.0 * 2f64.powi(-52), "{x} {m:?}: {u} {ww:?} {err}");
                assert!(u.abs() <= 0.5078125);
            }
            let red = f.reduce(x, Mode::RN);
            let t = f.real(x, red, f.target(x, red)).to_f64();
            if a < 1e5 {
                let want = (x as f64).tan();
                assert!((t - want).abs() <= 1e-14 * want.abs(), "{x}: {t} {want}");
            }
            let c = f.start(14);
            for m in MODES {
                let red = f.reduce(x, m);
                let y = f.finish(x, red, f.poly(&c, red.r, m), m);
                assert!((y - t).abs() <= 1e-13 * t.abs(), "{x} {m:?}: {y} {t}");
                assert_eq!(f.increasing(x, red), {
                    let p = f.target(x, red);
                    f.real(x, red, p.add(DD::new(1e-10))).sub(f.real(x, red, p)).hi > 0.0
                });
            }
        }
    }
}
