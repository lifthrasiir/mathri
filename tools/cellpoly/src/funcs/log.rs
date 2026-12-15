//! The family `log`: `log2f` and `logf`.
//!
//! The program (docs/log2f.md, "CellPoly"), in the caller's mode m, on a positive finite x ≠ 1:
//!
//!     ix = bits((double)x),  u = ix + (2^62 - OFF)      OFF = 0x3fe66aaaaaaaaaab (≈ 0.7)
//!     kk = u >> 52,  j = (u >> 45) mod 128              x = 2^(kk - 1024)·z, z ∈ [0.7, 1.4)
//!     z  = value of the word ix - kk·2^52 + 2^62
//!     w  = z·R[j] - 1                                   exact in every mode, |w| ≤ 1/256
//!     s0 = (kk - 1024) + Lh[j]                          exact in every mode
//!     q  = w·(c1 + w·(c2 + … + w·c6))                   Horner's scheme in binary64, in m
//!     y2 = s0 + (q + Ll[j])                             log2f: y = y2
//!     y  = y2·LN2                                       logf, LN2 = RN(log 2)
//!     return (float)y                                   in m
//!
//! The reduction and the tables are those of the other binary32 `log2` programs
//! (`Mathri.Log2.F32.Inst.W`): `R[j]` a multiple of 2^-28 near 1/z, `Lh[j]` a multiple of 2^-44 and
//! `Lh[j] + Ll[j]` within 2^-90 of `-log2 R[j]`; the interval around 1 has `R = 1`, `Lh = Ll = 0`.
//! Every step before the polynomial is exact and independent of the mode, so each input has one
//! reduction. The real result is `Q2 = s0 + Ll + P(w)` (log2f) and `Q = LN2·Q2` (logf), and the
//! program's y is within
//!
//!     log2f: |y - Q| ≤ U·|Q| + U·(9/2·|w| + 2^-43)
//!     logf:  |y - Q| ≤ U·(2 + 2^-40)·|Q| + U·(63/20·|w| + 2^-43)        U = 2^-52
//!
//! in every mode (the Lean proof's bound): the polynomial's rounding is relative to |w|, which
//! near 1 is about |Q|, and elsewhere small against it.
//!
//! Special inputs: x = 1 returns +0 (in round-down the kernel's zero would be -0); x ≤ 0, +inf
//! and NaN as C's `log2f`. At the powers of two the kernel is exact (w = 0, y = k), and logf's
//! only exact input is 1.

use crate::fp::{DD, Mode, add, mul, sub};
use crate::func::{Affine, Eps, Func, Red, hexf, horner_c};

/// `log2f` or `logf` if `name` is one.
pub fn new(name: &str) -> Option<Box<dyn Func>> {
    match name {
        "log2f" => Some(Box::new(Log::new(false))),
        "logf" => Some(Box::new(Log::new(true))),
        _ => None,
    }
}

/// `2^62 - OFF`: `bits(x) + WADD` holds `kk = k + 1024` above bit 52 and the index from bit 45.
const WADD: u64 = 0x0019_9555_5555_5555;

/// RN(log 2), the factor of logf.
const LN2: f64 = f64::from_bits(0x3fe6_2e42_fefa_39ef);
/// `1/log 2` in double-double.
const INVLN2: DD = DD {
    hi: f64::from_bits(0x3ff7_1547_652b_82fe),
    lo: f64::from_bits(0x3c77_77d0_ffda_0d24),
};

/// The accuracy the generator asks of the polynomial, `|P(w) - log2(1 + w)| ≤ ACC·|w|` (the
/// proof's bound, `Mathri.Log2.CPPolyOK`, is 2^-50).
const ACC: f64 = 1.0 / (1u64 << 51) as f64;

/// The unit roundoff of a binary64 operation in any mode.
const U: f64 = 1.0 / (1u64 << 52) as f64;

/// `log2f` (`e = false`) or `logf` (`e = true`).
pub struct Log {
    e: bool,
    /// `-log2 R[j]`, in double-double.
    lam: [DD; 128],
}

/// `log(1 + w)` for `|w| ≤ 1/128`, in double-double, by its series.
fn log1p_dd(w: f64) -> DD {
    let mut p = DD::new(w);
    let mut s = p;
    for i in 2..=18 {
        p = p.mul_d(w);
        let t = p.div_d(i as f64);
        s = if i % 2 == 0 { s.sub(t) } else { s.add(t) };
    }
    s
}

/// `log r` for a binary64 `r` in `[1/2, 2]` with `r - 1` and `r + 1` exact, in double-double:
/// `2·atanh((r - 1)/(r + 1))`.
fn log_dd(r: f64) -> DD {
    let s = DD::new(r - 1.0).div_d(r + 1.0);
    let s2 = s.mul(s);
    let mut t = s;
    let mut sum = s;
    for n in 1..40 {
        t = t.mul(s2);
        sum = sum.add(t.div_d((2 * n + 1) as f64));
    }
    sum.add(sum)
}

impl Log {
    pub fn new(e: bool) -> Log {
        let mut lam = [DD::new(0.0); 128];
        for j in 0..128 {
            lam[j] = log_dd(f64::from_bits(TR[j])).mul(INVLN2).neg();
        }
        Log { e, lam }
    }

    /// `j` and `k` of a reduction (`red.k = 128·kk + j`).
    fn jk(red: Red) -> (usize, i64) {
        ((red.k & 127) as usize, (red.k >> 7) - 1024)
    }

    /// `s0 = k + Lh[j]`, exact.
    fn s0(red: Red) -> f64 {
        let (j, k) = Self::jk(red);
        k as f64 + f64::from_bits(TLH[j])
    }

    /// `Q2 = a + P` with `a = s0 + Ll[j]`, in double-double.
    fn a(red: Red) -> DD {
        let (j, _) = Self::jk(red);
        DD::new(Self::s0(red)).add(DD::new(f64::from_bits(TLL[j])))
    }

    /// The target of `P` in base 2: `log2 x - a = log2(1 + w) + (λ[j] - Lh[j] - Ll[j])`.
    fn target2(&self, red: Red) -> DD {
        let (j, _) = Self::jk(red);
        let lh_ll = DD::new(f64::from_bits(TLH[j])).add(DD::new(f64::from_bits(TLL[j])));
        log1p_dd(red.r).mul(INVLN2).add(self.lam[j].sub(lh_ll))
    }
}
const TR: [u64; 128] = [
    0x3ff6c6d236000000, 0x3ff6a693b4000000, 0x3ff686affc000000, 0x3ff6672592000000,
    0x3ff647f301000000, 0x3ff62916da000000, 0x3ff60a8fba000000, 0x3ff5ec5c43000000,
    0x3ff5ce7b1e000000, 0x3ff5b0eafd000000, 0x3ff593aa97000000, 0x3ff576b8ad000000,
    0x3ff55a1404000000, 0x3ff53dbb69000000, 0x3ff521adad000000, 0x3ff505e9aa000000,
    0x3ff4ea6e3e000000, 0x3ff4cf3a4f000000, 0x3ff4b44cc7000000, 0x3ff499a496000000,
    0x3ff47f40b2000000, 0x3ff4652014000000, 0x3ff44b41be000000, 0x3ff431a4b5000000,
    0x3ff4184802000000, 0x3ff3ff2ab4000000, 0x3ff3e64bde000000, 0x3ff3cdaa99000000,
    0x3ff3b54601000000, 0x3ff39d1d37000000, 0x3ff3852f61000000, 0x3ff36d7ba6000000,
    0x3ff3560135000000, 0x3ff33ebf40000000, 0x3ff327b4fa000000, 0x3ff310e19d000000,
    0x3ff2fa4466000000, 0x3ff2e3dc95000000, 0x3ff2cda96d000000, 0x3ff2b7aa36000000,
    0x3ff2a1de3b000000, 0x3ff28c44c8000000, 0x3ff276dd30000000, 0x3ff261a6c6000000,
    0x3ff24ca0e2000000, 0x3ff237cadd000000, 0x3ff2232416000000, 0x3ff20eabec000000,
    0x3ff1fa61c1000000, 0x3ff1e644fd000000, 0x3ff1d25506000000, 0x3ff1be9148000000,
    0x3ff1aaf931000000, 0x3ff1978c30000000, 0x3ff18449b7000000, 0x3ff171313d000000,
    0x3ff15e4237000000, 0x3ff14b7c20000000, 0x3ff138de74000000, 0x3ff12668b0000000,
    0x3ff1141a54000000, 0x3ff101f2e4000000, 0x3ff0eff1e3000000, 0x3ff0de16d7000000,
    0x3ff0cc614a000000, 0x3ff0bad0c6000000, 0x3ff0a964d7000000, 0x3ff0981d0a000000,
    0x3ff086f8f1000000, 0x3ff075f81d000000, 0x3ff0651a21000000, 0x3ff0545e93000000,
    0x3ff043c50a000000, 0x3ff0334d1f000000, 0x3ff022f66b000000, 0x3ff012c08b000000,
    0x3ff0000000000000, 0x3fefcb02fc000000, 0x3fef8c52d0000000, 0x3fef4e97f8000000,
    0x3fef11ccde000000, 0x3feed5ec16000000, 0x3fee9af060000000, 0x3fee60d4a6000000,
    0x3fee2793f2000000, 0x3fedef2978000000, 0x3fedb79090000000, 0x3fed80c4b0000000,
    0x3fed4ac174000000, 0x3fed158294000000, 0x3fece103ea000000, 0x3fecad416c000000,
    0x3fec7a372c000000, 0x3fec47e15c000000, 0x3fec163c46000000, 0x3febe5444a000000,
    0x3febb4f5e6000000, 0x3feb854db0000000, 0x3feb564854000000, 0x3feb27e294000000,
    0x3feafa194a000000, 0x3feacce964000000, 0x3feaa04fe0000000, 0x3fea7449da000000,
    0x3fea48d478000000, 0x3fea1decf4000000, 0x3fe9f390a0000000, 0x3fe9c9bcd8000000,
    0x3fe9a06f0c000000, 0x3fe977a4be000000, 0x3fe94f5b7c000000, 0x3fe92790e6000000,
    0x3fe90042ac000000, 0x3fe8d96e88000000, 0x3fe8b31244000000, 0x3fe88d2bbc000000,
    0x3fe867b8d2000000, 0x3fe842b778000000, 0x3fe81e25b0000000, 0x3fe7fa0180000000,
    0x3fe7d64900000000, 0x3fe7b2fa52000000, 0x3fe79013a2000000, 0x3fe76d9328000000,
    0x3fe74b7724000000, 0x3fe729bde4000000, 0x3fe70865ba000000, 0x3fe6e76d08000000,
];

const TLH: [u64; 128] = [
    0xbfe04db008320e00, 0xbfe00c26718f3400, 0xbfdf95f2befff400, 0xbfdf144fa2073c00,
    0xbfde93618d71f400, 0xbfde1326822d2000, 0xbfdd939c9a76bc00, 0xbfdd14c1ed8ff000,
    0xbfdc96949899c400, 0xbfdc1912c7b82000, 0xbfdb9c3aa5ce3c00, 0xbfdb200a72691c00,
    0xbfdaa48068c6ac00, 0xbfda299ad1866400, 0xbfd9af57f1f09c00, 0xbfd935b6223b8800,
    0xbfd8bcb3b8591800, 0xbfd8444f1a07a000, 0xbfd7cc86abc08000, 0xbfd75558da01d400,
    0xbfd6dec419dbc000, 0xbfd668c6dbe9a400, 0xbfd5f35fa7d6e400, 0xbfd57e8d01d5f400,
    0xbfd50a4d6f727c00, 0xbfd4969f8124c400, 0xbfd42381c99bd000, 0xbfd3b0f2e7693400,
    0xbfd33ef177861800, 0xbfd2cd7c1efa9000, 0xbfd25c918b550400, 0xbfd1ec30601f9400,
    0xbfd17c5758524c00, 0xbfd10d052f25d000, 0xbfd09e3896af5800, 0xbfd02ff054f61800,
    0xbfcf84566262f800, 0xbfcea9cfe8157800, 0xbfcdd04acfbdb000, 0xbfccf7c4c5bd7800,
    0xbfcc203b7b456000, 0xbfcb49ac92f1e000, 0xbfca7415dce17000, 0xbfc99f7511d0c800,
    0xbfc8cbc8056c2000, 0xbfc7f90c7ec0e000, 0xbfc727406b3d6000, 0xbfc65661a28db800,
    0xbfc5866e054b8000, 0xbfc4b7639c7e4000, 0xbfc3e94047f13000, 0xbfc31c0210e2b000,
    0xbfc24fa701716000, 0xbfc1842d1a732800, 0xbfc0b99268a7c000, 0xbfbfdfaa34ec8000,
    0xbfbe4de66d0a3000, 0xbfbcbdd5e12e2000, 0xbfbb2f74ea5c8000, 0xbfb9a2bfd3582000,
    0xbfb817b304236000, 0xbfb68e4b18e00000, 0xbfb5068476652000, 0xbfb3805ba131e000,
    0xbfb1fbcd54951000, 0xbfb078d62bffc000, 0xbfadeee59e5b4000, 0xbfaaef3fb93c8000,
    0xbfa7f2b48681c000, 0xbfa4f93d7bd94000, 0xbfa202d42cb0a000, 0xbf9e1ee4f1dd4000,
    0xbf983e246907c000, 0xbf92635aab39c000, 0xbf891cf66a598000, 0xbf7afdea0c300000,
    0x0000000000000000, 0x3f832c6fdeb98000, 0x3f950269ca4e8000, 0x3fa02c15d0f48000,
    0x3fa5cbea8af32000, 0x3fab60ddfe9b8000, 0x3fb0758cf23d6000, 0x3fb33563693e4000,
    0x3fb5f00689083000, 0x3fb8a589c9ad3000, 0x3fbb560031822000, 0x3fbe017c93293000,
    0x3fc054088f1c1800, 0x3fc1a4e7e801c800, 0x3fc2f3650e8c0000, 0x3fc43f8898f43800,
    0x3fc5895af468c800, 0x3fc6d0e445e4a800, 0x3fc8162c98ccb800, 0x3fc9593be7f41800,
    0x3fca9a19e47a6000, 0x3fcbd8ce1866f800, 0x3fcd155fefd4b000, 0x3fce4fd6b5059800,
    0x3fcf88397ebce800, 0x3fd05f47a3aee400, 0x3fd0f96f828b7000, 0x3fd19297a2ba7400,
    0x3fd22ac35a01a400, 0x3fd2c1f5e917b800, 0x3fd358326b915400, 0x3fd3ed7c07b2d000,
    0x3fd481d5c9aab400, 0x3fd51542a8f0b400, 0x3fd5a7c59c7e5c00, 0x3fd6396183c8a800,
    0x3fd6ca192c729800, 0x3fd759ef671f5400, 0x3fd7e8e6f0358c00, 0x3fd8770266dbc800,
    0x3fd9044478a46400, 0x3fd990afbb1c4000, 0x3fda1c46aa459800, 0x3fdaa70bd546f800,
    0x3fdb3101a8019000, 0x3fdbba2a88774400, 0x3fdc4288d5eab800, 0x3fdcca1ee01b6800,
    0x3fdd50eef6032c00, 0x3fddd6fb4d3f9c00, 0x3fde5c4628cdfc00, 0x3fdee0d1a86f8800,
];

const TLL: [u64; 128] = [
    0xbd1e46d38d69fe9e, 0x3d1c019171f86502, 0x3d11be1bbcca9abc, 0x3d06534dd6fb3b8b,
    0x3d1f2b344acc8443, 0xbd00ff92efaaa8ac, 0x3cef3bf2d3cc91ac, 0xbd107cfeccdb7dbe,
    0xbd1cc09869ca60be, 0x3d095517746d913e, 0xbd0c52457b3349f3, 0x3d1e6b119fcb318c,
    0xbcff7c00924250dd, 0xbd01524a5d529508, 0x3cfc42485639ae79, 0x3d154dca44fdcacc,
    0xbd1ef5a74ed4a62b, 0xbd18bd7a366ce390, 0xbd08d3d72f6b4ac5, 0x3cf0cb83f4bdd6e2,
    0x3d0de370d4c719bb, 0xbd1b9e6606c079a5, 0x3cfcff6b72847a45, 0x3d19527784236f9c,
    0x3d14b646697b77ac, 0xbce672514b864c19, 0x3d0af37bcb6e00e0, 0x3cf76380a86ae40f,
    0x3cf11854696e9133, 0x3d14b72cd129e60a, 0xbd18adbfabfa9fab, 0xbd1d1e99ce51b7fd,
    0xbd0e679c5aefeea5, 0x3d0e74a868e0aebe, 0xbd18c606a98e4215, 0xbd1002ffbfb3f518,
    0xbd1144b98863ca58, 0xbd1040fb5c17a73d, 0x3cb56a63342196d6, 0x3cfa59933e22d27a,
    0x3d0f0e571e6e7932, 0xbcf8738659fd4b16, 0x3d0bd686e0aa9d11, 0xbd121d79228d220d,
    0xbd1fefcf7b89ce19, 0x3ce4a8f8badfab98, 0xbcee2a57db111e92, 0x3d145d0c5146ad84,
    0x3d1c3bc331c1128b, 0x3d1e8f08f03cd58a, 0xbd1c8a744e1a70d4, 0x3d1538811da46f58,
    0x3d1937ce68cd5d61, 0xbcf13d4dc25c19ba, 0x3d14f29d245175a6, 0x3d030264ffcc5213,
    0xbd02352122aa8cbf, 0x3d0374f9caf1edeb, 0xbcfa03ae30212041, 0xbd0da3dd9f9af5a0,
    0x3d169b9a5663e73d, 0x3d1c926b7313b48e, 0xbd158462bf19089b, 0x3d1906af869a1633,
    0x3ce760979596a3c7, 0xbd1ead91ffe37e43, 0x3ce606f70fa222b1, 0x3d1918e34670498e,
    0xbd18824605467fa6, 0x3cc5df30dd16059b, 0x3d0284d7587f78fd, 0x3d156980cabe6247,
    0x3cec6e3233349720, 0x3ce3a028eccbc9f1, 0xbcfa47377ea31f47, 0x3d13fae528a45460,
    0x0000000000000000, 0x3d0d2114c4cfc01e, 0xbd0d55a4d0a82426, 0xbd17d9238246a6d2,
    0xbd186e896bd2a4a1, 0xbd07ba0017b8c0ae, 0x3ce4b487daf91aaf, 0xbcff1524d875468e,
    0x3d1acf8b71be00a3, 0xbd1bef4023504fe3, 0xbccd03e0817bc7ff, 0xbd089d386e7af72b,
    0xbcbd13c764086ab0, 0xbd01c39aad4dbd8e, 0x3d005404aa4250de, 0xbce797d5c1b2f8be,
    0xbd196b905f3c2c26, 0xbd170cc52ade007f, 0xbd10b0e4d8aa9d4d, 0xbd1f1af97c436905,
    0x3d1b974d543cb8e4, 0xbd1ad3d49aff8ac9, 0xbd1d7de63d651b82, 0xbd0ff0c70550d4fd,
    0x3d188649f198222e, 0x3d1eaa46c7ca9b4b, 0x3d10d0ad8900c842, 0x3d0401cb9a677353,
    0x3cf271d72b043f62, 0x3cedcf82aa409f68, 0x3d1cb0d933c307fd, 0xbd19c48069c2ae83,
    0xbce179f5a7c6c516, 0x3cf526c73de43249, 0x3d1206f56ca98e14, 0xbcfd71c845ea63b0,
    0xbcf8c53cb289fb38, 0xbd181351ac8ca585, 0x3cf02f17f8657a1e, 0x3d04a3dc1b6abdac,
    0x3d158a927b106648, 0xbd051418653cd727, 0x3d142de3f46a89bb, 0x3d1dc1c62203fe75,
    0xbd0857d75779290d, 0x3d15d4b00335c1b8, 0xbd1a92329f3654d2, 0xbce9775f3e1d4fc5,
    0xbcfbb28dc6c15f33, 0x3d02bbc4d5ccad82, 0x3d06aa8283931856, 0x3d110850d51ff79b,
];

/// A binary64 from C99's `%a` (`-0x1.8p-1`) or decimal.
fn parse_f64(t: &str) -> f64 {
    let (neg, t) = match t.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, t),
    };
    let v = if let Some(h) = t.strip_prefix("0x") {
        let (m, e) = h.split_once('p').expect("hexadecimal float without p");
        let (i, f) = m.split_once('.').unwrap_or((m, ""));
        let mut v = u64::from_str_radix(i, 16).unwrap() as f64;
        let mut sc = 1.0 / 16.0;
        for d in f.chars() {
            v += d.to_digit(16).unwrap() as f64 * sc; // exact: at most 13 digits after 1
            sc /= 16.0;
        }
        v * 2f64.powi(e.parse().unwrap())
    } else {
        t.parse().unwrap()
    };
    if neg { -v } else { v }
}

impl Func for Log {
    fn name(&self) -> &'static str {
        if self.e { "logf" } else { "log2f" }
    }

    /// The positive finite inputs. Zero, the negative inputs, +inf and NaN are special cases of
    /// the C.
    ///
    /// With `CELLPOLY_LOG_NEAR` set, only `[1/2, 2)`: the inputs whose rows bind the polynomial
    /// (|log x| < 1), for a quick first fit whose coefficients `CELLPOLY_LOG_START` then passes to
    /// the run over every input. A uniform sample of all inputs holds almost none of them.
    fn ranges(&self) -> &'static [(u32, u32)] {
        if std::env::var_os("CELLPOLY_LOG_NEAR").is_some() {
            &[(0x3f00_0000, 0x4000_0000)]
        } else {
            &[(0x0000_0001, 0x7f80_0000)]
        }
    }

    /// `x = 1`, where the C returns +0.
    fn special(&self, x: f32) -> bool {
        x == 1.0
    }

    /// The reduction reads `k`, `j` and `z` off the word of x (the same in every mode), and
    /// `w = z·R[j] - 1` is exact: `z·R[j]` is a multiple of 2^-52 within 1/256 of 1.
    fn reduce(&self, x: f32, m: Mode) -> Red {
        let ix = (x as f64).to_bits();
        let u = ix.wrapping_add(WADD);
        let kk = u >> 52;
        let j = (u >> 45) & 127;
        let z = f64::from_bits(ix.wrapping_sub(kk << 52).wrapping_add(0x4000_0000_0000_0000));
        let w = sub(mul(z, f64::from_bits(TR[j as usize]), m), 1.0, m);
        Red::new(w, (kk * 128 + j) as i64)
    }

    fn radius(&self) -> f64 {
        1.0 / 256.0
    }

    /// Taylor's coefficients of `log2(1 + w)`, `(-1)^(i+1)/(i·log 2)`, or those of
    /// `CELLPOLY_LOG_START` (comma-separated, C99 hexadecimal or decimal).
    fn start(&self, deg: usize) -> Vec<f64> {
        if let Ok(v) = std::env::var("CELLPOLY_LOG_START") {
            let c: Vec<f64> = v.split(',').map(|t| parse_f64(t.trim())).collect();
            assert_eq!(c.len(), deg, "CELLPOLY_LOG_START: {deg} coefficients");
            return c;
        }
        (1..=deg)
            .map(|i| {
                let c = 1.0 / (i as f64 * std::f64::consts::LN_2);
                if i % 2 == 1 { c } else { -c }
            })
            .collect()
    }

    /// `s0 + (q + Ll[j])`, times `LN2` for logf.
    fn finish(&self, _x: f32, red: Red, q: f64, m: Mode) -> f64 {
        let (j, _) = Self::jk(red);
        let y2 = add(Self::s0(red), add(q, f64::from_bits(TLL[j]), m), m);
        if self.e { mul(LN2, y2, m) } else { y2 }
    }

    /// `Q = s0 + Ll[j] + P`, times `LN2` for logf.
    fn affine(&self, _x: f32, red: Red) -> Affine {
        Affine {
            s: if self.e { LN2 } else { 1.0 },
            a: Self::a(red),
        }
    }

    /// The Lean bound, a little wider (the abs part is computed in binary64).
    fn eps(&self, _x: f32, red: Red) -> Eps {
        let wid = 1.0 + 2f64.powi(-40);
        let c = if self.e { 3.15 } else { 4.5 };
        Eps {
            rel: if self.e { U * (2.0 + 2f64.powi(-40)) } else { U },
            abs: U * (c * red.r.abs() + 2f64.powi(-43)) * wid,
        }
    }

    /// The criterion's interval, intersected with `log2(1 + w) ± A·|w|` (`A = ACC`) where
    /// `|w| ≥ 2^-16`: the proof bounds the polynomial's error relative to |w| (with FloatLib's
    /// `interval`), and the criterion alone leaves the high coefficients free (the cells are
    /// wide wherever w is large against log x).
    fn bounds(&self, x: f32, red: Red, cell: (f64, f64)) -> (DD, DD) {
        let (lo, hi) = self.affine(x, red).bounds(self.eps(x, red), cell);
        let w = red.r.abs();
        if w < 1.0 / 65536.0 {
            return (lo, hi);
        }
        let id = self.ideal(red.r);
        let (alo, ahi) = (id.sub(DD::new(ACC * w)), id.add(DD::new(ACC * w)));
        (if lo.lt(alo) { alo } else { lo }, if ahi.lt(hi) { ahi } else { hi })
    }

    /// Finer than the default 2^-50: near x = 1 the polynomial must be accurate relative to
    /// |w|, which can be 2^-24.
    fn unit(&self) -> f64 {
        2f64.powi(-60)
    }

    /// `log2 x - a`, for logf too. The exact target of logf, `log x / LN2 - a`, lies up to
    /// `2^-47.6` from it at the largest `|a|` (`LN2` is `log 2` within `2^-55.3`), far more than
    /// the polynomial may move from `log2(1 + w)` (`ACC·|w|`, which the proof needs): a hard input
    /// whose exact interval leaves out `log2 x - a` is wrong for every such polynomial, so it must
    /// become an exception, which the check of the interval against this target decides. The
    /// hard inputs themselves are told with `real(target)` = `LN2·log2 x`, within `2^-54.8` of
    /// `log x` relative, far inside the error model.
    fn target(&self, _x: f32, red: Red) -> DD {
        self.target2(red)
    }

    fn ideal(&self, r: f64) -> DD {
        log1p_dd(r).mul(INVLN2)
    }

    fn emit_c(&self, coeffs: &[f64], exc: &[(u32, f64)], header: &str) -> String {
        let n = self.name();
        let p = format!("mathri_cellpoly_{n}");
        let tab = |s: &mut String, name: &str, t: &[u64; 128], what: &str| {
            *s += &format!("/* {what} */\n");
            *s += &format!("static const uint64_t {p}_{name}[128] = {{\n");
            for row in t.chunks(4) {
                *s += "   ";
                for w in row {
                    *s += &format!(" 0x{w:016x},");
                }
                *s += "\n";
            }
            *s += "};\n\n";
        };
        let mut s = String::new();
        s += header;
        s += "#include <stdint.h>\n#include <string.h>\n\n";
        tab(&mut s, "R", &TR, "R[j] ≈ 1/z on the interval j, a multiple of 2^-28 (1 around z = 1).");
        tab(&mut s, "LH", &TLH, "Lh[j], a multiple of 2^-44: Lh[j] + Ll[j] is -log2 R[j] within 2^-90.");
        tab(&mut s, "LL", &TLL, "Ll[j].");
        if !exc.is_empty() {
            s += &format!("/* The exceptions: inputs and a binary64 inside the cell of {} on the 25-bit grid. */\n",
                if self.e { "log x" } else { "log2 x" });
            s += &format!("static const uint32_t {p}_EX[{}] = {{", exc.len());
            for (i, (w, _)) in exc.iter().enumerate() {
                s += if i % 6 == 0 { "\n   " } else { "" };
                s += &format!(" 0x{w:08x},");
            }
            s += "\n};\n";
            s += &format!("static const double {p}_EZ[{}] = {{", exc.len());
            for (i, (_, z)) in exc.iter().enumerate() {
                s += if i % 3 == 0 { "\n   " } else { "" };
                s += &format!(" {},", hexf(*z));
            }
            s += "\n};\n\n";
        }
        s += &format!("static double {p}_d(uint64_t b) {{\n  double d;\n  memcpy(&d, &b, 8);\n  return d;\n}}\n\n");
        s += &format!("float {p}(float x) {{\n");
        s += "  uint32_t ux;\n";
        s += "  memcpy(&ux, &x, 4);\n";
        s += "  /* zero, negative, +inf, NaN */\n";
        s += "  if (ux - 1 >= 0x7f7fffffu) {\n";
        s += "    if ((ux & 0x7fffffff) == 0) return -1.0f / 0.0f;\n";
        s += "    if (ux == 0x7f800000) return x;\n";
        s += "    return (x - x) / (x - x);\n";
        s += "  }\n";
        s += &format!("  /* log{} 1 = +0 in every mode */\n", if self.e { "" } else { "2" });
        s += "  if (ux == 0x3f800000) return 0.0f;\n";
        if !exc.is_empty() {
            s += &format!("  for (int i = 0; i < {}; i++)\n", exc.len());
            s += &format!("    if (ux == {p}_EX[i]) return (float){p}_EZ[i];\n");
        }
        s += "  double xd = x;\n";
        s += "  uint64_t ix;\n";
        s += "  memcpy(&ix, &xd, 8);\n";
        s += "  uint64_t u = ix + 0x19955555555555u;   /* 2^62 - OFF, OFF the word of 0.7 */\n";
        s += "  uint64_t kk = u >> 52;                 /* k + 1024 */\n";
        s += "  unsigned j = (unsigned)(u >> 45) & 127;\n";
        s += &format!("  double z = {p}_d(ix - (kk << 52) + 0x4000000000000000u); /* x = 2^k z */\n");
        s += &format!("  double r = z * {p}_d({p}_R[j]) - 1.0;   /* exact, |r| <= 1/256 */\n");
        s += &format!("  double s0 = ((double)kk - 1024.0) + {p}_d({p}_LH[j]); /* exact */\n");
        s += &horner_c(self.powers(), coeffs, "r");
        s += &format!("  double y = s0 + (q + {p}_d({p}_LL[j]));\n");
        if self.e {
            s += &format!("  return (float)({} * y);\n", hexf(LN2));
        } else {
            s += "  return (float)y;\n";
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
        // λ[j] against Lh[j] + Ll[j]
        for j in 0..128 {
            let lh_ll = DD::new(f64::from_bits(TLH[j])).add(DD::new(f64::from_bits(TLL[j])));
            let l = Log::new(false).lam[j];
            assert!(l.sub(lh_ll).to_f64().abs() < 2f64.powi(-89), "{j}");
        }
        assert_eq!(TR[76], 1f64.to_bits());
        assert_eq!(TLH[76], 0);
        assert_eq!(TLL[76], 0);
        // log2 of 3/2 through the target at x = 1.5
        let f = Log::new(false);
        let x = 1.5f32;
        let red = f.reduce(x, Mode::RN);
        let v = Log::a(red).add(f.target(x, red));
        let want = DD::new(0.5849625007211562).add(DD::new(-5.224490061390109e-18)); // log2(1.5)
        assert!(v.sub(want).to_f64().abs() < 1e-30, "{v:?}");
    }

    #[test]
    fn parse() {
        for x in [1.0, -0.75, std::f64::consts::LN_2, -1.0 / 3.0, 1e-300, 12345.678] {
            assert_eq!(parse_f64(&hexf(x)), x);
        }
        assert_eq!(parse_f64("0.5"), 0.5);
    }

    #[test]
    fn reduction() {
        let f = Log::new(false);
        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200_000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let x = f32::from_bits(1 + (seed as u32) % 0x7f7f_ffff);
            let red = f.reduce(x, Mode::RN);
            assert!(red.r.abs() <= 1.0 / 256.0, "{x}");
            for m in MODES {
                assert_eq!(f.reduce(x, m), red);
            }
            // x = 2^k (1 + w)/R exactly, checked in double-double
            let (j, k) = Log::jk(red);
            let z = DD::new(1.0).add(DD::new(red.r)).div_d(f64::from_bits(TR[j]));
            let xx = z.mul_d(2f64.powi(k as i32));
            assert!(xx.sub(DD::new(x as f64)).to_f64().abs() <= 1e-30 * x as f64, "{x}");
        }
    }
}
