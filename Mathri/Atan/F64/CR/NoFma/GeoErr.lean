/-
The error of the first stage of `asin` and `acos` on cells of `x²` without FMA (`Mathri.Atan.F64.CR.NoFma.GeoFn`),
on real numbers: `r = RN(m·q)` is within `7.3·2^-53·|r| + 2^-69·|x|` of `x·T·Q` (`geo_realN`), the `|x|` from
the halves of `x`. The test is that with FMA (`Mathri.Atan.Geo.geo_test`).
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.F64

set_option exponentiation.threshold 2000

/-- **The error of `r`**, relative to `r`. -/
theorem geo_realN {x T t m q Q r : ℝ} (hx0 : 1 / 2 ^ 60 ≤ |x|) (hQ : |Q| ≤ 2 ^ 4)
    (et : |t - T| ≤ 21 / 10 / 9007199254740992 * |T| + 1 / 2 ^ 74)
    (em : |m - x * t| ≤ 1 / 9007199254740992 * |x * t| + 1 / 2 ^ 300)
    (eq : |q - Q| ≤ 31 / 10 / 9007199254740992 * |Q|)
    (er : |r - m * q| ≤ 1 / 9007199254740992 * |m * q| + 1 / 2 ^ 300) :
    |r - x * (T * Q)| ≤ 73 / 10 / 9007199254740992 * |r| + 1 / 2 ^ 69 * |x| := by
  have a0 := abs_nonneg (x * T)
  have ax := abs_nonneg x
  have hxt : |x * (t - T)| ≤ 21 / 10 / 9007199254740992 * |x * T| + 1 / 2 ^ 74 * |x| := by
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left et ax
    linarith only [k1]
  have hxt2 : |x * t| ≤ |x * T| + |x * (t - T)| := by
    have := abs_add_le (x * T) (x * (t - T)); rwa [show x * T + x * (t - T) = x * t by ring] at this
  have hm : |m - x * T| ≤ 31001 / 10000 / 9007199254740992 * |x * T| + 11 / 10 / 2 ^ 74 * |x| := by
    have := abs_add_le (m - x * t) (x * (t - T))
    rw [show m - x * t + x * (t - T) = m - x * T by ring] at this
    linarith only [this, em, hxt, hxt2, a0, hx0]
  have hQ0 := abs_nonneg Q
  have hq : |q| ≤ 1000001 / 1000000 * |Q| := by
    have := abs_le_of_sub eq; linarith only [this, hQ0]
  have hP0 : 0 ≤ |x * T| * |Q| := mul_nonneg a0 hQ0
  have hxQ : |x| * |Q| ≤ |x| * 2 ^ 4 := mul_le_mul_of_nonneg_left hQ ax
  have hM : |m * q - x * (T * Q)| ≤ 62002 / 10000 / 9007199254740992 * (|x * T| * |Q|) + 12 / 10 / 2 ^ 70 * |x| := by
    have e : m * q - x * (T * Q) = (m - x * T) * q + x * T * (q - Q) := by ring
    have k := abs_add_le ((m - x * T) * q) (x * T * (q - Q))
    have k1 : |(m - x * T) * q| ≤
        (31001 / 10000 / 9007199254740992 * |x * T| + 11 / 10 / 2 ^ 74 * |x|) * (1000001 / 1000000 * |Q|) :=
      pm hm hq
    have k2 : |x * T * (q - Q)| ≤ |x * T| * (31 / 10 / 9007199254740992 * |Q|) := pm le_rfl eq
    rw [e]
    linarith only [k, k1, k2, hP0, hxQ, ax]
  have hPe : |x * (T * Q)| = |x * T| * |Q| := by rw [← mul_assoc, abs_mul]
  rw [← hPe] at hM
  have hP := abs_nonneg (x * (T * Q))
  have hr0 := abs_nonneg r
  have hMr : |m * q| ≤ 1000001 / 1000000 * |r| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (m * q) r
    rw [abs_sub_comm] at this
    linarith only [this, er, hr0]
  have hPM : |x * (T * Q)| ≤ 1000001 / 1000000 * |m * q| + 13 / 10 / 2 ^ 70 * |x| := by
    have := abs_sub_abs_le_abs_sub (x * (T * Q)) (m * q)
    rw [abs_sub_comm] at this
    linarith only [this, hM, hP, ax]
  have k := abs_add_le (r - m * q) (m * q - x * (T * Q))
  rw [sub_add_sub_cancel] at k
  linarith only [k, er, hM, hPM, hMr, hr0, hx0, ax]

end Mathri.Atan.Geo
