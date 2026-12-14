//! Binary64 arithmetic in each IEEE 754 rounding mode, emulated exactly in round-to-nearest, and
//! double-double arithmetic for the real values of the polynomials.
//!
//! The generated programs run in whatever mode the caller left, so the generator evaluates each
//! of them as the hardware would in that mode. Every operation here is the correctly rounded
//! result in its mode: the round-to-nearest result `s` and the sign of the exact error `e`
//! (error-free transformations) determine the directed roundings. This needs no change of the
//! floating-point environment, which Rust (like C without `-frounding-math`) does not promise to
//! respect.

// The operations serve every family; a build with one family uses only some of them.
#![allow(dead_code)]

/// The rounding attributes of Lean's `Mode` (FloatLib's `IEEERoundingMode`): the four of the
/// hardware, ties away from zero (`RA`, IEEE 754's roundTiesToAway) and away from zero (`AW`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    RN,
    RD,
    RU,
    RZ,
    RA,
    AW,
}

pub const MODES: [Mode; 6] = [Mode::RN, Mode::RD, Mode::RU, Mode::RZ, Mode::RA, Mode::AW];

#[inline]
pub fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let bb = s - a;
    let e = (a - (s - bb)) + (b - bb);
    (s, e)
}

#[inline]
pub fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    (p, a.mul_add(b, -p))
}

/// The rounding in mode `m` of the exact value `s + e`, where `s` is its rounding to nearest.
#[inline]
fn dir64(s: f64, e: f64, m: Mode) -> f64 {
    match m {
        Mode::RN => s,
        Mode::RD => {
            if e < 0.0 {
                s.next_down()
            } else {
                s
            }
        }
        Mode::RU => {
            if e > 0.0 {
                s.next_up()
            } else {
                s
            }
        }
        Mode::RZ => {
            if s > 0.0 && e < 0.0 {
                s.next_down()
            } else if s < 0.0 && e > 0.0 {
                s.next_up()
            } else {
                s
            }
        }
        Mode::RA => {
            // a tie: the exact value is halfway to the neighbour n toward it
            if e != 0.0 {
                let n = if e > 0.0 { s.next_up() } else { s.next_down() };
                if n - s == 2.0 * e && n.abs() > s.abs() {
                    return n;
                }
            }
            s
        }
        Mode::AW => {
            if s > 0.0 {
                dir64(s, e, Mode::RU)
            } else {
                dir64(s, e, Mode::RD)
            }
        }
    }
}

/// `a + b` rounded in mode `m`. The sign of an exact zero sum is not modeled (`-0` in RD): the
/// generated programs never add to zero.
#[inline]
pub fn add(a: f64, b: f64, m: Mode) -> f64 {
    let (s, e) = two_sum(a, b);
    dir64(s, e, m)
}

/// `a - b` rounded in mode `m`.
#[inline]
pub fn sub(a: f64, b: f64, m: Mode) -> f64 {
    add(a, -b, m)
}

/// `a * b` rounded in mode `m`, for products whose error `two_prod` represents (no underflow).
#[inline]
pub fn mul(a: f64, b: f64, m: Mode) -> f64 {
    let (p, e) = two_prod(a, b);
    dir64(p, e, m)
}

/// The conversion of `y` to binary32 in mode `m`, with binary32's subnormals and overflow.
#[inline]
pub fn cvt32(y: f64, m: Mode) -> f32 {
    let f = y as f32; // round to nearest even
    if f.is_nan() || f as f64 == y {
        return f;
    }
    // y - f is exact: |y - f| is at most half a binary32 ulp of y, and both lie in one binade or
    // next to each other (or f = 0); an infinite f leaves e = -inf with the right sign.
    let e = y - f as f64;
    match m {
        Mode::RN => f,
        Mode::RD => {
            if e < 0.0 {
                f.next_down()
            } else {
                f
            }
        }
        Mode::RU => {
            if e > 0.0 {
                f.next_up()
            } else {
                f
            }
        }
        Mode::RZ => {
            if y > 0.0 && e < 0.0 {
                f.next_down()
            } else if y < 0.0 && e > 0.0 {
                f.next_up()
            } else {
                f
            }
        }
        Mode::RA => {
            let n = if e > 0.0 { f.next_up() } else { f.next_down() };
            if n as f64 - f as f64 == 2.0 * e && n.abs() > f.abs() {
                n
            } else {
                f
            }
        }
        Mode::AW => cvt32(y, if y > 0.0 { Mode::RU } else { Mode::RD }),
    }
}

/// The binary32 grid as consecutive integers (`±0` are both 0).
#[inline]
pub fn ord32(x: f32) -> i64 {
    let u = x.to_bits();
    if u >> 31 != 0 {
        -((u & 0x7fff_ffff) as i64)
    } else {
        u as i64
    }
}

#[inline]
pub fn of_ord32(o: i64) -> f32 {
    if o < 0 {
        f32::from_bits(0x8000_0000 | (-o) as u32)
    } else {
        f32::from_bits(o as u32)
    }
}

/// A double-double `hi + lo`, |lo| ≤ ulp(hi)/2.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DD {
    pub hi: f64,
    pub lo: f64,
}

impl DD {
    pub const fn new(x: f64) -> DD {
        DD { hi: x, lo: 0.0 }
    }

    pub fn add(self, b: DD) -> DD {
        let (s, e) = two_sum(self.hi, b.hi);
        let (t, f) = two_sum(self.lo, b.lo);
        let (s, e) = fast_two_sum(s, e + t);
        let (s, e) = fast_two_sum(s, e + f);
        DD { hi: s, lo: e }
    }

    pub fn neg(self) -> DD {
        DD {
            hi: -self.hi,
            lo: -self.lo,
        }
    }

    pub fn sub(self, b: DD) -> DD {
        self.add(b.neg())
    }

    pub fn mul_d(self, b: f64) -> DD {
        let (p, e) = two_prod(self.hi, b);
        let (s, e) = fast_two_sum(p, e + self.lo * b);
        DD { hi: s, lo: e }
    }

    /// `self·b`, within about 2^-104 relative.
    pub fn mul(self, b: DD) -> DD {
        self.mul_d(b.hi).add(self.mul_d(b.lo))
    }

    /// `self / b`, within about 2^-104 relative.
    pub fn div_d(self, b: f64) -> DD {
        let q1 = self.hi / b;
        let r = self.sub(DD::new(q1).mul_d(b));
        let q2 = r.hi / b;
        let (s, e) = fast_two_sum(q1, q2);
        DD { hi: s, lo: e }
    }

    pub fn to_f64(self) -> f64 {
        self.hi + self.lo
    }

    pub fn lt(self, b: DD) -> bool {
        self.sub(b).hi < 0.0
    }
}

#[inline]
fn fast_two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    (s, b - (s - a))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Dekker's product: exact without FMA (no overflow or underflow here).
    fn dekker(a: f64, b: f64) -> (f64, f64) {
        let split = |x: f64| {
            let c = 134217729.0 * x; // 2^27 + 1
            let hi = c - (c - x);
            (hi, x - hi)
        };
        let p = a * b;
        let ((ah, al), (bh, bl)) = (split(a), split(b));
        (p, ((ah * bh - p) + ah * bl + al * bh) + al * bl)
    }

    /// `mul_add` must be a true FMA at run time: MinGW's libm `fma`, which it calls without the
    /// target feature, is not exact (see `.cargo/config.toml`).
    #[test]
    fn two_prod_exact() {
        let mut x: u64 = 0x9e3779b97f4a7c15;
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let a = f64::from_bits(0x3fe0000000000000 | (x >> 12));
            let b = f64::from_bits(0x3f80000000000000 | (x & 0xfffffffffffff));
            let (a, b) = (std::hint::black_box(a), std::hint::black_box(b));
            assert_eq!(two_prod(a, b), dekker(a, b), "{a:e} * {b:e}");
        }
        let (a, b) = (std::hint::black_box(0.01), std::hint::black_box(0.01 * 0.01));
        assert_eq!(two_prod(a, b), dekker(a, b));
    }

    #[test]
    fn directed_add() {
        let a = 1.0;
        let b = f64::EPSILON / 4.0; // 2^-54
        assert_eq!(add(a, b, Mode::RN), 1.0);
        assert_eq!(add(a, b, Mode::RD), 1.0);
        assert_eq!(add(a, b, Mode::RU), 1.0f64.next_up());
        assert_eq!(add(a, -b, Mode::RD), 1.0f64.next_down());
        assert_eq!(add(a, -b, Mode::RZ), 1.0f64.next_down());
        assert_eq!(add(a, -b, Mode::RU), 1.0);
        assert_eq!(add(a, -b, Mode::AW), 1.0);
        assert_eq!(add(-a, -b, Mode::AW), -(1.0f64.next_up()));
        // 1 + 2^-53 is a tie
        assert_eq!(add(a, f64::EPSILON / 2.0, Mode::RN), 1.0);
        assert_eq!(add(a, f64::EPSILON / 2.0, Mode::RA), 1.0f64.next_up());
    }

    #[test]
    fn directed_cvt() {
        let y = 1.0 + 2f64.powi(-30);
        assert_eq!(cvt32(y, Mode::RN), 1.0);
        assert_eq!(cvt32(y, Mode::RU), 1.0f32.next_up());
        assert_eq!(cvt32(1.0 - 2f64.powi(-30), Mode::RD), 1.0f32.next_down());
        assert_eq!(cvt32(2f64.powi(200), Mode::RD), f32::MAX);
        assert_eq!(cvt32(2f64.powi(200), Mode::RU), f32::INFINITY);
        assert_eq!(cvt32(2f64.powi(-200), Mode::RU), f32::from_bits(1));
        assert_eq!(cvt32(2f64.powi(-200), Mode::RN), 0.0);
        assert_eq!(cvt32(2f64.powi(-150), Mode::RN), 0.0); // the tie goes to the even +0
        assert_eq!(cvt32(2f64.powi(-150), Mode::RA), f32::from_bits(1));
        assert_eq!(cvt32(-1.0 - 2f64.powi(-30), Mode::AW), -1.0f32.next_up());
        assert_eq!(cvt32(1.0 + 2f64.powi(-24), Mode::RA), 1.0f32.next_up());
        assert_eq!(cvt32(1.0 + 2f64.powi(-24), Mode::RN), 1.0);
    }
}
