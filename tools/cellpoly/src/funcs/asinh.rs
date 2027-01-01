//! The family `asinh`: `asinhf`, `acoshf`, `atanhf` (docs/asinhf.md, "CellPoly").
//!
//! Each reduces to `log(1 + u)` for a binary64 argument `u ≥ 2^-13`, computed in the caller's mode
//! m as the other binary32 programs of the family compute it (a = |x|):
//!
//!     asinhf:  u = a + a²/(1 + √(1 + a²))        f = log(1 + u)
//!     acoshf:  t = x - 1,  u = t + √(t·(t + 2))  f = log(1 + u)
//!     atanhf:  u = (a + a)/(1 - a)               f = log(1 + u)/2
//!
//! and the logarithm, in binary64 in m, with a table of 128 entries (`t_j = 1 + j/128`):
//!
//!     v   = 1 + u;  k = exponent of v;  j = the next 7 bits;  T = 2^k·t_j (v with its low bits cleared)
//!     N   = u - (T - 1)                  exact (T - 1 exact up to 2^53, then Sterbenz)
//!     r   = (N·2^-k)·IT[j]               one rounding, IT[j] = RN(1/t_j), |r| ≤ 1/128 (and a hair)
//!     q   = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))     Estrin's scheme, no FMA
//!     A   = k·L2H + LH[j]                exact (L2H, LH[j] multiples of 2^-44)
//!     B   = (k·L2L + LL[j]) + (r + q)
//!     y   = A + B                        (atanhf: y·0.5), negated for a negative x
//!
//! with `L2H + L2L ≈ log 2`, `LH[j] + LL[j] ≈ log t_j`. So `Q = s·(A + k·L2L + LL[j] + r + P(r))`
//! with `s = ±1` (`±1/2`), affine in `P(r) = Σ ce·r^e (e = 2 … 7)`. The rounding of `u` and of
//! `r` are the reduction's: the target holds them exactly.
//!
//! Below 2^-12 asinhf and atanhf return `x·(1 ∓ 2^-26)`, exact in binary64 and inside the cell of
//! f(x) next to x; acoshf(1) = +0. Those inputs are outside the ranges.

use crate::fp::{DD, MODES, Mode, add, mul, sub, two_prod};
use crate::func::{Affine, Eps, Func, Powers, Red, hexf};

/// The polynomial in C, as [`Func::poly`] of [`Hyp`] evaluates it (Estrin's scheme).
fn estrin_c(c: &[f64]) -> String {
    let mut s = String::new();
    s += "  double r2 = r * r, r4 = r2 * r2;\n";
    s += &format!(
        "  double pa = {} + r * {}, pb = {} + r * {}, pc = {} + r * {};\n",
        hexf(c[0]), hexf(c[1]), hexf(c[2]), hexf(c[3]), hexf(c[4]), hexf(c[5])
    );
    s += "  double q = r2 * ((pa + r2 * pb) + r4 * pc);\n";
    s
}

/// The function `name` of this family (asinhf, acoshf, atanhf).
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    let kind = match name {
        "asinhf" => Kind::Asinh,
        "acoshf" => Kind::Acosh,
        "atanhf" => Kind::Atanh,
        _ => return None,
    };
    Some(Box::new(Hyp::new(kind)))
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Asinh,
    Acosh,
    Atanh,
}

/// The band of the polynomial: `|P(r) - (log(1 + r) - r)| ≤ TAU_REL·|r| + TAU_ABS` at every
/// reduced argument (`Func::bounds`).
const TAU_REL: f64 = 1.0 / (1u64 << 54) as f64;
/// `TAU_ABS = 2^-66` (`TAU_REL·2^-12`): below `|r| = 2^-12` the band would be narrower than the
/// LP resolves (its unit is `TAU_REL·2^-7`). `P(r) - ideal(r)` is `O(r²)`, so a polynomial within
/// `TAU_REL·|r|` at `|r| ≥ 2^-12` stays so below.
const TAU_ABS: f64 = 1.0 / (1u64 << 63) as f64 / 8.0;

/// The table's size: `j` has 7 bits.
const NT: usize = 128;

/// log 2 in double-double.
const LN2: DD = DD {
    hi: 0.6931471805599453,     // 0x1.62e42fefa39efp-1
    lo: 2.3190468138462996e-17, // 0x1.abc9e3b39803fp-56
};

pub struct Hyp {
    kind: Kind,
    /// RN(1/t_j).
    it: [f64; NT],
    /// log t_j rounded to a multiple of 2^-44, and the rest rounded to nearest.
    lh: [f64; NT],
    ll: [f64; NT],
    /// log t_j in double-double.
    logt: [DD; NT],
    l2h: f64,
    l2l: f64,
    /// The inputs the cell axiom lists (`Mathri.TMD.<f>_cell`): the word of |x| and the cell `n`
    /// of f(|x|) on the 25-bit grid, sorted by word. The polynomial does not serve them: the C
    /// returns them from the exceptions or the proof evaluates them (see `emit_c`).
    near: Vec<(u32, u32)>,
}

/// The binary64 rounding in mode m of a value whose rounding to nearest is `s`, with `sgn` the
/// sign of the exact value minus `s` (division and square root: never a tie).
fn dir_nt(s: f64, sgn: f64, m: Mode) -> f64 {
    if sgn == 0.0 {
        return s;
    }
    match m {
        Mode::RN | Mode::RA => s,
        Mode::RD => {
            if sgn < 0.0 {
                s.next_down()
            } else {
                s
            }
        }
        Mode::RU => {
            if sgn > 0.0 {
                s.next_up()
            } else {
                s
            }
        }
        Mode::RZ => {
            if s > 0.0 && sgn < 0.0 {
                s.next_down()
            } else if s < 0.0 && sgn > 0.0 {
                s.next_up()
            } else {
                s
            }
        }
        Mode::AW => {
            if s > 0.0 && sgn > 0.0 {
                s.next_up()
            } else if s < 0.0 && sgn < 0.0 {
                s.next_down()
            } else {
                s
            }
        }
    }
}

/// `a / b` rounded in mode m (normal operands and result): the remainder `a - q·b` is exact.
pub fn div(a: f64, b: f64, m: Mode) -> f64 {
    let q = a / b;
    let (p, e) = two_prod(q, b);
    let rem = (a - p) - e;
    dir_nt(q, rem * b.signum(), m)
}

/// `√a` rounded in mode m (a > 0, normal): `a - s²` is exact.
pub fn sqrt(a: f64, m: Mode) -> f64 {
    let s = a.sqrt();
    let (p, e) = two_prod(s, s);
    let rem = (a - p) - e;
    dir_nt(s, rem, m)
}

/// `√x` in double-double, within about 2^-104.
fn sqrt_dd(x: DD) -> DD {
    let s = x.hi.sqrt();
    let (p, e) = two_prod(s, s);
    let d = x.sub(DD { hi: p, lo: e });
    DD::new(s).add(DD::new(d.to_f64() / (2.0 * s)))
}

/// `log(1 + ρ)` for |ρ| ≤ 1/120, in double-double (Taylor's series to ρ^17: the rest is below
/// 2^-117·|ρ|).
fn log1p_dd(rho: DD) -> DD {
    let mut p = rho;
    let mut s = rho;
    for n in 2..=17 {
        p = p.mul(rho);
        let t = p.div_d(n as f64);
        s = if n % 2 == 0 { s.sub(t) } else { s.add(t) };
    }
    s
}

/// `log t` for t = 1 + j/128 in double-double: `2·atanh(z)`, z = (t - 1)/(t + 1) ≤ 1/3.
fn log_t(j: usize) -> DD {
    let z = DD::new(j as f64).div_d((2 * NT + j) as f64);
    let z2 = z.mul(z);
    let mut p = z;
    let mut s = z;
    for n in 1..=40 {
        p = p.mul(z2);
        s = s.add(p.div_d((2 * n + 1) as f64));
    }
    s.add(s)
}

/// `x` rounded to a multiple of 2^-44 (|x| < 2^8).
fn round44(x: DD) -> f64 {
    let s = 17592186044416.0; // 2^44
    let n = (x.hi * s).round();
    let n = if x.sub(DD::new(n / s)).hi * s > 0.5 {
        n + 1.0
    } else if x.sub(DD::new(n / s)).hi * s < -0.5 {
        n - 1.0
    } else {
        n
    };
    n / s
}

fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Asinh => "asinhf",
        Kind::Acosh => "acoshf",
        Kind::Atanh => "atanhf",
    }
}

/// The list of the cell axiom of `f` (`asinhf`, …): the pairs `(0xWORD, n)` between the lines
/// `-- BEGIN <f>CellNear` and `-- END <f>CellNear` of `$CELLPOLY_NEAR` (by default the axioms'
/// module, `Mathri/Asinh/F32/CR/CellPoly/TMD.lean`, from tools/cellpoly; the output of
/// `tools/tmd/tmd_asinhf_cell.c` has the same lines). Empty, with a warning, if there is none.
fn load_near(f: &str) -> Vec<(u32, u32)> {
    let path = std::env::var("CELLPOLY_NEAR")
        .unwrap_or_else(|_| "../../Mathri/Asinh/F32/CR/CellPoly/TMD.lean".into());
    let text = std::fs::read_to_string(&path).unwrap_or_default();
    let (begin, end) = (format!("-- BEGIN {f}CellNear"), format!("-- END {f}CellNear"));
    let mut v = Vec::new();
    let mut inside = false;
    let mut seen = false;
    for line in text.lines() {
        let t = line.trim();
        if t == begin {
            inside = true;
            seen = true;
        } else if t == end {
            inside = false;
        } else if inside {
            let t = t.trim_start_matches('(').trim_end_matches(',').trim_end_matches(')');
            let mut it = t.split(',').map(|p| p.trim());
            let w = u32::from_str_radix(it.next().unwrap().trim_start_matches("0x"), 16)
                .expect("a word in the near list");
            let n: u32 = it.next().unwrap().parse().expect("a cell in the near list");
            v.push((w, n));
        }
    }
    if !seen {
        eprintln!("{f}: no list {begin} in {path} (CELLPOLY_NEAR): every input goes to the polynomial");
    }
    v.sort_unstable();
    v
}

/// The point `n` of the 25-bit grid (binary32 values and their midpoints), as a binary64.
fn g25(n: u32) -> f64 {
    let a = f32::from_bits(n / 2) as f64;
    if n % 2 == 0 {
        a
    } else {
        (a + f32::from_bits(n / 2 + 1) as f64) / 2.0
    }
}

/// A perfect hash of the keys: `slot = (key·mul mod 2^32) >> (32 - bits)` (`Mathri.IR.ExHash`),
/// the fewest bits for which a multiplier is found (a deterministic search).
fn find_hash(keys: &[u32]) -> (u32, u32) {
    let mut bits = 1;
    while (1usize << bits) < keys.len() {
        bits += 1;
    }
    loop {
        let mut st: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut used = vec![0u64; ((1usize << bits) + 63) / 64];
        for _ in 0..(1u32 << 22) {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let mul = ((st >> 32) as u32) | 1;
            used.iter_mut().for_each(|u| *u = 0);
            let ok = keys.iter().all(|&k| {
                let s = (k.wrapping_mul(mul) >> (32 - bits)) as usize;
                let hit = used[s / 64] >> (s % 64) & 1 != 0;
                used[s / 64] |= 1 << (s % 64);
                !hit
            });
            if ok {
                return (mul, bits);
            }
        }
        bits += 1;
    }
}

impl Hyp {
    fn new(kind: Kind) -> Hyp {
        let mut it = [0f64; NT];
        let mut lh = [0f64; NT];
        let mut ll = [0f64; NT];
        let mut logt = [DD::new(0.0); NT];
        for j in 0..NT {
            it[j] = NT as f64 / (NT + j) as f64;
            logt[j] = log_t(j);
            lh[j] = round44(logt[j]);
            ll[j] = logt[j].sub(DD::new(lh[j])).to_f64();
        }
        let l2h = round44(LN2);
        let l2l = LN2.sub(DD::new(l2h)).to_f64();
        let near = load_near(kind_name(kind));
        Hyp {
            kind,
            it,
            lh,
            ll,
            logt,
            l2h,
            l2l,
            near,
        }
    }

    /// The argument `u` in mode m, from `a = |x|` (acoshf: x).
    fn arg(&self, a: f64, m: Mode) -> f64 {
        match self.kind {
            Kind::Asinh => {
                let a2 = mul(a, a, m);
                let d = add(1.0, sqrt(add(1.0, a2, m), m), m);
                add(a, div(a2, d, m), m)
            }
            Kind::Acosh => {
                let t = sub(a, 1.0, m);
                let p = mul(t, add(t, 2.0, m), m);
                add(t, sqrt(p, m), m)
            }
            Kind::Atanh => div(add(a, a, m), sub(1.0, a, m), m),
        }
    }

    /// `1 + u` exactly minus `T`, over `T`: the reduced argument without roundings, for the
    /// target.
    fn rho(&self, a: f64, t: f64) -> DD {
        match self.kind {
            Kind::Asinh => {
                let one_a2 = DD::new(a * a).add(DD::new(1.0)); // a·a exact (24 bits)
                DD::new(a).sub(DD::new(t)).add(sqrt_dd(one_a2)).div_d(t)
            }
            Kind::Acosh => {
                let x2m1 = DD::new(a * a).sub(DD::new(1.0));
                DD::new(a).sub(DD::new(t)).add(sqrt_dd(x2m1)).div_d(t)
            }
            Kind::Atanh => {
                // 1 ± a and T·(1 - a) are exact
                let den = t * (1.0 - a);
                DD::new(1.0 + a).sub(DD::new(den)).div_d(den)
            }
        }
    }

    /// `(k, j)` of a reduction, and `T = 2^k·t_j`.
    fn kj(red: Red) -> (i64, usize) {
        (red.k >> 7, (red.k & 127) as usize)
    }

    fn sign(&self, x: f32) -> f64 {
        let s = if x < 0.0 { -1.0 } else { 1.0 };
        if self.kind == Kind::Atanh { 0.5 * s } else { s }
    }

    /// `A + k·L2L + LL[j] + r`, the constant of the affine compensation, in double-double.
    fn offset(&self, red: Red) -> DD {
        let (k, j) = Hyp::kj(red);
        let kd = k as f64;
        let a = kd * self.l2h + self.lh[j]; // exact
        let (p, e) = two_prod(kd, self.l2l);
        DD::new(a)
            .add(DD { hi: p, lo: e })
            .add(DD::new(self.ll[j]))
            .add(DD::new(red.r))
    }

    fn cname(&self) -> &'static str {
        kind_name(self.kind)
    }

    /// The program's binary64 `y` at `x` in mode `m` with the coefficients `c`.
    fn run(&self, c: &[f64], x: f32, m: Mode) -> f64 {
        let red = self.reduce(x, m);
        self.finish(x, red, self.poly(c, red.r, m), m)
    }

    /// The listed inputs split by the program with the coefficients `c`: those whose `y` lies
    /// strictly inside the listed cell in all six modes (for asinhf and atanhf, at both signs: the
    /// program at -x gives -y), which the proof evaluates, and the exceptions, with a binary64 in
    /// the middle of the cell.
    fn split_near(&self, c: &[f64]) -> (Vec<u32>, Vec<(u32, f64)>) {
        let mut eval = Vec::new();
        let mut exc = Vec::new();
        for &(w, n) in &self.near {
            let (lo, hi) = (g25(n), g25(n + 1));
            let x = f32::from_bits(w);
            let mut signs = vec![x];
            if self.kind != Kind::Acosh {
                signs.push(-x);
            }
            let ok = signs.iter().all(|&x| {
                MODES.iter().all(|&m| {
                    let y = self.run(c, x, m).abs();
                    lo < y && y < hi
                })
            });
            if ok {
                eval.push(w);
            } else {
                exc.push((w, 0.5 * (lo + hi)));
            }
        }
        (eval, exc)
    }
}

impl Func for Hyp {
    fn name(&self) -> &'static str {
        self.cname()
    }

    /// asinhf: `2^-12 ≤ |x| < ∞`; acoshf: `1 < x < ∞`; atanhf: `2^-12 ≤ |x| < 1`.
    fn ranges(&self) -> &'static [(u32, u32)] {
        match self.kind {
            Kind::Asinh => &[(0x3980_0000, 0x7f80_0000), (0xb980_0000, 0xff80_0000)],
            Kind::Acosh => &[(0x3f80_0001, 0x7f80_0000)],
            Kind::Atanh => &[(0x3980_0000, 0x3f80_0000), (0xb980_0000, 0xbf80_0000)],
        }
    }

    /// The inputs that the cell axiom lists (by |x|).
    fn special(&self, x: f32) -> bool {
        let w = x.to_bits() & 0x7fff_ffff;
        self.near.binary_search_by_key(&w, |p| p.0).is_ok()
    }

    fn reduce(&self, x: f32, m: Mode) -> Red {
        let a = (x as f64).abs();
        let u = self.arg(a, m);
        let v = add(1.0, u, m);
        let vb = v.to_bits();
        let e = vb >> 52;
        let k = e as i64 - 1023;
        let j = ((vb >> 45) & 127) as i64;
        let t = f64::from_bits(vb & !((1u64 << 45) - 1));
        let tm1 = sub(t, 1.0, m);
        let n = sub(u, tm1, m);
        let sc = f64::from_bits((2046 - e) << 52);
        let r = mul(n * sc, self.it[j as usize], m);
        Red::new(r, k * 128 + j)
    }

    fn radius(&self) -> f64 {
        0.0078125
    }

    fn powers(&self) -> Powers {
        Powers { first: 2, step: 1 }
    }

    /// Estrin's scheme, each operation rounded in `m` (`estrin_c` prints the same):
    /// `q = r²·((a + r²·b) + r⁴·c)`, `a = c2 + r·c3`, `b = c4 + r·c5`, `c = c6 + r·c7`.
    fn poly(&self, c: &[f64], r: f64, m: Mode) -> f64 {
        assert_eq!(c.len(), 6, "the scheme is written for degree 7");
        let r2 = mul(r, r, m);
        let r4 = mul(r2, r2, m);
        let pa = add(c[0], mul(r, c[1], m), m);
        let pb = add(c[2], mul(r, c[3], m), m);
        let pc = add(c[4], mul(r, c[5], m), m);
        mul(r2, add(add(pa, mul(r2, pb, m), m), mul(r4, pc, m), m), m)
    }

    /// Taylor's coefficients of `log(1 + r) - r`.
    fn start(&self, deg: usize) -> Vec<f64> {
        (2..=deg)
            .map(|e| (if e % 2 == 0 { -1.0 } else { 1.0 }) / e as f64)
            .collect()
    }

    fn finish(&self, x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let (k, j) = Hyp::kj(red);
        let kd = k as f64;
        let a = add(mul(kd, self.l2h, m), self.lh[j], m);
        let b = add(
            add(mul(kd, self.l2l, m), self.ll[j], m),
            add(red.r, q, m),
            m,
        );
        let y = add(a, b, m);
        let y = if self.kind == Kind::Atanh { y * 0.5 } else { y };
        if x < 0.0 { -y } else { y }
    }

    fn affine(&self, x: f32, red: Red) -> Affine {
        Affine {
            s: self.sign(x),
            a: self.offset(red),
        }
    }

    /// The roundings of `B` and `y` (and the polynomial's, far smaller): `y = A + B` with `|B| ≤ Q/2`
    /// when `A > 0`, and `y = r + q` when `A = 0`.
    fn eps(&self, _x: f32, red: Red) -> Eps {
        let u = 1.0 / (1u64 << 52) as f64;
        let rel = if red.k == 0 { 1.1 * u } else { 2.1 * u };
        Eps { rel, abs: 0.0 }
    }

    /// `log(1 + u)` (u exact) minus the offset: `k·log 2 + log t_j + log(1 + ρ)`.
    fn target(&self, x: f32, red: Red) -> DD {
        let (k, j) = Hyp::kj(red);
        let t = (1.0 + j as f64 / NT as f64) * 2f64.powi(k as i32);
        let f = LN2
            .mul_d(k as f64)
            .add(self.logt[j])
            .add(log1p_dd(self.rho((x as f64).abs(), t)));
        f.sub(self.offset(red))
    }

    /// The criterion's interval, intersected with the band `|P(r) - ideal(r)| ≤ TAU_REL·|r|`:
    /// the proof bounds the error of the unlisted inputs a priori, which needs the polynomial
    /// close to `log(1 + r) - r` relatively to r everywhere, not only within the cells. The rows
    /// of every reduced argument that some input reaches carry the band, and the check of every
    /// input checks it.
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let id = self.ideal(red.r);
        let tau = DD::new(TAU_REL * red.r.abs() + TAU_ABS);
        let (blo, bhi) = (id.sub(tau), id.add(tau));
        (
            if lo.lt(blo) { blo } else { lo },
            if bhi.lt(hi) { bhi } else { hi },
        )
    }

    /// The LP's unit: about the band's width at the edge of the reduced domain (the default,
    /// 2^-50, puts the band's rows far below SoPlex's tolerances). No input is hard (the listed
    /// ones are special), so the unit decides no exception.
    fn unit(&self) -> f64 {
        TAU_REL * 0.0078125
    }

    /// `log(1 + r) - r = r²·(-1/2 + s)`, `s = r/3 - r²/4 + …` in binary64 (|s| ≤ 2^-8, its error
    /// below 2^-60·|r|, so the result's below 2^-67·|r|): every check of the band evaluates it.
    fn ideal(&self, r: f64) -> DD {
        let mut s = 0.0;
        for n in (3..=17).rev() {
            let c = if n % 2 == 1 { 1.0 } else { -1.0 } / n as f64;
            s = r * (c + s);
        }
        let (p, e) = two_prod(r, r);
        DD { hi: p, lo: e }.mul(DD::new(-0.5).add(DD::new(s)))
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let f = self.cname();
        let p = format!("mathri_cellpoly_{f}");
        // the generator's own exceptions are hard inputs, all of which the axiom lists (its
        // margin is above the hard inputs' bound), and the listed inputs are not sampled
        assert!(exc.is_empty(), "{f}: exceptions outside the near list: {exc:?}");
        let (eval, ex) = self.split_near(coeffs);
        let (mul, bits) = if ex.is_empty() {
            (1, 1)
        } else {
            find_hash(&ex.iter().map(|e| e.0).collect::<Vec<_>>())
        };
        let mut s = String::new();
        s += header;
        s += &format!(
            "/* The cell axiom lists {} inputs (by |x|): {} exceptions, and {} where the program's y lies\n * inside the listed cell in every mode (at both signs), with y in RN, RA, RD, RU, RZ and AW:\n",
            self.near.len(),
            ex.len(),
            eval.len()
        );
        let lean_modes = [Mode::RN, Mode::RA, Mode::RD, Mode::RU, Mode::RZ, Mode::AW];
        for &w in &eval {
            s += &format!(" *   0x{w:08x}");
            for &m in &lean_modes {
                s += &format!(" 0x{:016x}", self.run(coeffs, f32::from_bits(w), m).to_bits());
            }
            s += "\n";
        }
        s += " */\n";
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        s += "/* IT[j] = 1/t_j rounded to nearest, LH[j] + LL[j] = log t_j (LH a multiple of 2^-44),\n   t_j = 1 + j/128. */\n";
        for (name, tab) in [("IT", &self.it), ("LH", &self.lh), ("LL", &self.ll)] {
            s += &format!("static const double {p}_{name}[128] = {{\n");
            for row in tab.chunks(3) {
                s += "   ";
                for t in row {
                    s += &format!(" {},", hexf(*t));
                }
                s += "\n";
            }
            s += "};\n";
        }
        s += "\n";
        if !ex.is_empty() {
            s += &format!(
                "/* The exceptions, by a perfect hash of the word of |x| (slot = (w*{mul:#010x}) >> {}): the\n   word, and a binary64 inside the cell of f(|x|) on the 25-bit grid (0 in an empty slot). */\n",
                32 - bits
            );
            let size = 1usize << bits;
            let mut keys = vec![0u32; size];
            let mut zs = vec![0f64; size];
            for &(w, z) in &ex {
                let i = (w.wrapping_mul(mul) >> (32 - bits)) as usize;
                keys[i] = w;
                zs[i] = z;
            }
            s += &format!("static const uint32_t {p}_EK[{size}] = {{");
            for (i, w) in keys.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!("static const double {p}_EZ[{size}] = {{");
            for (i, z) in zs.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        // the logarithm of 1 + u
        s += &format!("static inline double {p}_log1p(double u) {{\n");
        s += "  double v = 1.0 + u;\n";
        s += "  uint64_t vb;\n";
        s += "  memcpy(&vb, &v, 8);\n";
        s += "  uint64_t e = vb >> 52;\n";
        s += "  unsigned j = (unsigned)(vb >> 45) & 127;\n";
        s += "  uint64_t tb = vb & ~((UINT64_C(1) << 45) - 1);\n";
        s += "  uint64_t sb = (2046 - e) << 52;\n";
        s += "  double t, sc;\n";
        s += "  memcpy(&t, &tb, 8);\n";
        s += "  memcpy(&sc, &sb, 8);\n";
        s += "  double n = u - (t - 1.0);         /* exact */\n";
        s += &format!("  double r = (n * sc) * {p}_IT[j];\n");
        s += &estrin_c(coeffs);
        s += "  double kd = (double)e - 1023.0;         /* exact */\n";
        s += &format!("  double a = kd * {} + {p}_LH[j]; /* exact */\n", hexf(self.l2h));
        s += &format!(
            "  double b = (kd * {} + {p}_LL[j]) + (r + q);\n",
            hexf(self.l2l)
        );
        s += "  return a + b;\n";
        s += "}\n\n";
        s += &format!("float {p}(float x) {{\n");
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  uint32_t ax = ux & 0x7fffffff;\n";
        match self.kind {
            Kind::Asinh | Kind::Atanh => {
                let (c, what) = if self.kind == Kind::Asinh {
                    ("0x1.ffffffcp-1", "1 - 2^-26: asinh x lies between x and its neighbour toward 0")
                } else {
                    ("0x1.0000002p+0", "1 + 2^-26: atanh x lies between x and its neighbour away from 0")
                };
                s += &format!("  /* |x| < 2^-12: x·({what}), exact */\n");
                s += &format!("  if (ax < 0x39800000) return (float)((double)x * {c});\n");
                if self.kind == Kind::Asinh {
                    s += "  if (ax >= 0x7f800000) return x + x;\n";
                } else {
                    s += "  if (ax >= 0x3f800000) {\n";
                    s += "    if (ax == 0x3f800000) return x / 0.0f; /* ±inf */\n";
                    s += "    return (x - x) / (x - x);          /* NaN */\n";
                    s += "  }\n";
                }
            }
            Kind::Acosh => {
                s += "  /* x < 1, -inf, NaN: NaN; +inf: +inf; 1: +0 */\n";
                s += "  if (ux - 0x3f800001u >= 0x7f800000u - 0x3f800001u) {\n";
                s += "    if (ux == 0x3f800000) return 0.0f;\n";
                s += "    if (ux == 0x7f800000) return x;\n";
                s += "    return (x - x) / (x - x);\n";
                s += "  }\n";
            }
        }
        if !ex.is_empty() {
            s += &format!("  uint32_t slot = (ax * {mul:#010x}u) >> {};\n", 32 - bits);
            s += &format!("  if ({p}_EK[slot] == ax) {{\n");
            s += &format!("    double z = {p}_EZ[slot];\n");
            if self.kind != Kind::Acosh {
                s += "    if (ux >> 31) z = -z;\n";
            }
            s += "    return (float)z;\n  }\n";
        }
        s += "  float af;\n";
        s += "  memcpy(&af, &ax, 4);\n";
        s += "  double a = af;\n";
        match self.kind {
            Kind::Asinh => {
                s += "  double a2 = a * a;\n";
                s += "  double u = a + a2 / (1.0 + __builtin_sqrt(1.0 + a2));\n";
                s += &format!("  double y = {p}_log1p(u);\n");
            }
            Kind::Acosh => {
                s += "  double t = a - 1.0;\n";
                s += "  double u = t + __builtin_sqrt(t * (t + 2.0));\n";
                s += &format!("  double y = {p}_log1p(u);\n");
            }
            Kind::Atanh => {
                s += "  double u = (a + a) / (1.0 - a);\n";
                s += &format!("  double y = {p}_log1p(u) * 0.5;\n");
            }
        }
        if self.kind != Kind::Acosh {
            s += "  if (ux >> 31) y = -y;\n";
        }
        s += "  return (float)y;\n";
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
        let h = Hyp::new(Kind::Asinh);
        assert_eq!(h.lh[0], 0.0);
        assert_eq!(h.ll[0], 0.0);
        assert_eq!(h.it[0], 1.0);
        // log(1 + 64/128) = log 3 - log 2
        let l3 = 1.0986122886681098;
        assert!((h.logt[64].to_f64() - (l3 - std::f64::consts::LN_2)).abs() < 3e-16);
        for j in 0..NT {
            assert_eq!((h.lh[j] * 2f64.powi(44)).fract(), 0.0);
            assert!(h.ll[j].abs() <= 2f64.powi(-45));
        }
        assert!(h.l2l.abs() <= 2f64.powi(-45));
    }

    #[test]
    fn modes_div_sqrt() {
        let a = 1.0;
        let b = 3.0;
        assert_eq!(div(a, b, Mode::RD), div(a, b, Mode::RN).min(div(a, b, Mode::RU)));
        assert!(div(a, b, Mode::RD) < div(a, b, Mode::RU));
        assert_eq!(sqrt(4.0, Mode::RD), 2.0);
        assert!(sqrt(2.0, Mode::RD) < sqrt(2.0, Mode::RU));
    }

    /// The fast `ideal` against the series in double-double.
    #[test]
    fn ideal_fast() {
        let h = Hyp::new(Kind::Asinh);
        for &r in &[1e-9, -3e-17, 1e-4, 0.0039, 0.0078125, -0.0078] {
            let a = h.ideal(r);
            let b = log1p_dd(DD::new(r)).sub(DD::new(r));
            assert!(a.sub(b).to_f64().abs() <= 2f64.powi(-66) * r.abs(), "{r}");
        }
    }

    /// The reduction: the target puts Q on f(x).
    #[test]
    fn reduction() {
        for kind in [Kind::Asinh, Kind::Acosh, Kind::Atanh] {
            let h = Hyp::new(kind);
            for &x in &[0.0003f32, 0.01, 0.4, 0.99, 1.5, 3.0, 1e5, 1e30, 3e38] {
                let x = if kind == Kind::Acosh { x + 1.0 } else { x };
                if kind == Kind::Atanh && x >= 1.0 {
                    continue;
                }
                let xd = x as f64;
                let want = match kind {
                    Kind::Asinh => xd.asinh(),
                    Kind::Acosh => xd.acosh(),
                    Kind::Atanh => xd.atanh(),
                };
                for m in MODES {
                    let red = h.reduce(x, m);
                    assert!(red.r.abs() <= 0.0079, "{kind:?} {x} {m:?} {red:?}");
                    let t = h.target(x, red);
                    let fx = h.real(x, red, t).to_f64();
                    // (Rust's acosh is off by 9 ulps near 1)
                    assert!(
                        (fx - want).abs() <= 1e-14 * want,
                        "{kind:?} {x} {m:?}: {fx} {want}"
                    );
                }
            }
        }
    }
}
