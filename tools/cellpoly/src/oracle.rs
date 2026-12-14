//! The correctly rounded results, from mathri's reference tables (tests/reftab.h): for each input
//! word, RN(f(x)) and the side of f(x) against it, which give the result in every mode.

use crate::fp::{Mode, of_ord32, ord32};
use std::ffi::CString;
use std::os::raw::{c_char, c_int};

unsafe extern "C" {
    fn cellpoly_reftab_load(func: *const c_char);
    fn cellpoly_reftab_get(x: f32, rn: *mut f32, side: *mut c_int) -> c_int;
}

pub struct Oracle(());

#[derive(Clone, Copy, Debug)]
pub struct Exact {
    /// f(x) rounded to nearest even binary32.
    pub rn: f32,
    /// The side of f(x) against `rn`: +1 above, -1 below, 0 if f(x) = rn.
    pub side: i32,
}

impl Oracle {
    /// Loads `$MATHRI_REFTAB/FUNC.rt` (exits with a message if it is missing or stale). Only one
    /// table can be loaded at a time.
    pub fn load(func: &str) -> Oracle {
        let c = CString::new(func).unwrap();
        unsafe { cellpoly_reftab_load(c.as_ptr()) };
        Oracle(())
    }

    pub fn get(&self, x: f32) -> Option<Exact> {
        let mut rn = 0f32;
        let mut side: c_int = 0;
        let ok = unsafe { cellpoly_reftab_get(x, &mut rn, &mut side) };
        (ok != 0).then_some(Exact { rn, side })
    }
}

impl Exact {
    /// The open interval between consecutive binary32 values and midpoints that holds f(x), or
    /// None if f(x) is a binary32 value. Its ends are binary64 values.
    pub fn cell(self) -> Option<(f64, f64)> {
        if self.side == 0 {
            return None;
        }
        let rn = self.rn as f64;
        let o = of_ord32(ord32(self.rn) + self.side as i64) as f64;
        let mid = (rn + o) / 2.0; // exact: a binary32 midpoint fits in binary64
        Some(if self.side > 0 { (rn, mid) } else { (mid, rn) })
    }

    /// f(x) rounded to binary32 in mode `m` (as `reftab_dir`: a zero below a positive value is
    /// +0, above a negative one -0).
    pub fn round(self, m: Mode) -> f32 {
        if self.side == 0 {
            return self.rn;
        }
        let o = of_ord32(ord32(self.rn) + self.side as i64);
        let (mut rd, mut ru) = if self.side > 0 {
            (self.rn, o)
        } else {
            (o, self.rn)
        };
        if rd == 0.0 {
            rd = 0.0;
        }
        if ru == 0.0 {
            ru = -0.0;
        }
        match m {
            Mode::RN => self.rn,
            Mode::RD => rd,
            Mode::RU => ru,
            Mode::RZ => {
                if rd.is_sign_negative() {
                    ru
                } else {
                    rd
                }
            }
            // f(x) is no midpoint (side ≠ 0 only where f(x) is irrational)
            Mode::RA => self.rn,
            Mode::AW => {
                if rd.is_sign_negative() {
                    rd
                } else {
                    ru
                }
            }
        }
    }
}
