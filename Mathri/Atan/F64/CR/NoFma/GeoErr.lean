/-
The error of the first stage of `asin` and `acos` on cells of `x²` without FMA (`Mathri.Atan.F64.CR.NoFma.GeoFn`),
on real numbers: `r = RN(m·q)` is within `7.4·2^-53·|r| + 2^-69·|x|` of `x·T·Q` (`geo_realN`), the `|x|` from
the halves of `x`; `geo_realN_of` has any error of `t`. The test is that with FMA (`Mathri.Atan.Geo.geo_test`).
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.F64

set_option exponentiation.threshold 2000

/-- **The error of `r`**, relative to `r`, and what the error `δ` of `t` that is not relative to `T` gives. -/
theorem geo_realN_of {x T t m q Q r δ κ : ℝ} (hx0 : 1 / 2 ^ 60 ≤ |x|)
    (hδ : 1 / 2 ^ 200 ≤ δ) (hκ : δ * |Q| ≤ κ) (hκ0 : 1 / 2 ^ 200 ≤ κ)
    (et : |t - T| ≤ 21 / 10 / 9007199254740992 * |T| + δ)
    (em : |m - x * t| ≤ 1 / 9007199254740992 * |x * t| + 1 / 2 ^ 300)
    (eq : |q - Q| ≤ 32 / 10 / 9007199254740992 * |Q|)
    (er : |r - m * q| ≤ 1 / 9007199254740992 * |m * q| + 1 / 2 ^ 300) :
    |r - x * (T * Q)| ≤ 74 / 10 / 9007199254740992 * |r| + 2 * κ * |x| := by
  have a0 := abs_nonneg (x * T)
  have ax := abs_nonneg x
  have hxt : |x * (t - T)| ≤ 21 / 10 / 9007199254740992 * |x * T| + δ * |x| := by
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left et ax
    linarith only [k1]
  have hδx : 1 / 2 ^ 200 * (1 / 2 ^ 60) ≤ δ * |x| :=
    mul_le_mul hδ hx0 (by norm_num) (le_trans (by norm_num) hδ)
  have hκx : 1 / 2 ^ 200 * (1 / 2 ^ 60) ≤ κ * |x| :=
    mul_le_mul hκ0 hx0 (by norm_num) (le_trans (by norm_num) hκ0)
  have hxt2 : |x * t| ≤ |x * T| + |x * (t - T)| := by
    have := abs_add_le (x * T) (x * (t - T)); rwa [show x * T + x * (t - T) = x * t by ring] at this
  have hm : |m - x * T| ≤ 31001 / 10000 / 9007199254740992 * |x * T| + 11 / 10 * (δ * |x|) := by
    have := abs_add_le (m - x * t) (x * (t - T))
    rw [show m - x * t + x * (t - T) = m - x * T by ring] at this
    linarith only [this, em, hxt, hxt2, a0, hδx]
  have hQ0 := abs_nonneg Q
  have hq : |q| ≤ 1000001 / 1000000 * |Q| := by
    have := abs_le_of_sub eq; linarith only [this, hQ0]
  have hP0 : 0 ≤ |x * T| * |Q| := mul_nonneg a0 hQ0
  have hxQ : δ * |Q| * |x| ≤ κ * |x| := mul_le_mul_of_nonneg_right hκ ax
  have hM : |m * q - x * (T * Q)| ≤ 63002 / 10000 / 9007199254740992 * (|x * T| * |Q|) +
      12 / 10 * (κ * |x|) := by
    have e : m * q - x * (T * Q) = (m - x * T) * q + x * T * (q - Q) := by ring
    have k := abs_add_le ((m - x * T) * q) (x * T * (q - Q))
    have k1 : |(m - x * T) * q| ≤
        (31001 / 10000 / 9007199254740992 * |x * T| + 11 / 10 * (δ * |x|)) * (1000001 / 1000000 * |Q|) :=
      pm hm hq
    have k2 : |x * T * (q - Q)| ≤ |x * T| * (32 / 10 / 9007199254740992 * |Q|) := pm le_rfl eq
    rw [e]
    linarith only [k, k1, k2, hP0, hxQ, hκx]
  have hPe : |x * (T * Q)| = |x * T| * |Q| := by rw [← mul_assoc, abs_mul]
  rw [← hPe] at hM
  have hP := abs_nonneg (x * (T * Q))
  have hr0 := abs_nonneg r
  have hMr : |m * q| ≤ 1000001 / 1000000 * |r| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (m * q) r
    rw [abs_sub_comm] at this
    linarith only [this, er, hr0]
  have hPM : |x * (T * Q)| ≤ 1000001 / 1000000 * |m * q| + 13 / 10 * (κ * |x|) := by
    have := abs_sub_abs_le_abs_sub (x * (T * Q)) (m * q)
    rw [abs_sub_comm] at this
    linarith only [this, hM, hP, hκx]
  have k := abs_add_le (r - m * q) (m * q - x * (T * Q))
  rw [sub_add_sub_cancel] at k
  linarith only [k, er, hM, hPM, hMr, hr0, hκx]

/-- The same for `|x| ≤ 1`. -/
theorem geo_realN {x T t m q Q r : ℝ} (hx0 : 1 / 2 ^ 60 ≤ |x|) (hQ : |Q| ≤ 2 ^ 4)
    (et : |t - T| ≤ 21 / 10 / 9007199254740992 * |T| + 1 / 2 ^ 74)
    (em : |m - x * t| ≤ 1 / 9007199254740992 * |x * t| + 1 / 2 ^ 300)
    (eq : |q - Q| ≤ 32 / 10 / 9007199254740992 * |Q|)
    (er : |r - m * q| ≤ 1 / 9007199254740992 * |m * q| + 1 / 2 ^ 300) :
    |r - x * (T * Q)| ≤ 74 / 10 / 9007199254740992 * |r| + 1 / 2 ^ 69 * |x| :=
  (geo_realN_of (κ := 1 / 2 ^ 70) hx0 (by norm_num) (by linarith only [hQ]) (by norm_num) et em eq er).trans_eq
    (by norm_num)

/-- The sum of the errors of `asin` and `atan`, on real numbers: `P + pl ≈ xc = x·c_0`, `a = c_0·|x|`, `V` what
`r` stands for, `b` its error that is not relative. -/
theorem sum_realN {P pl r L xc V f a b B : ℝ}
    (eL : |L - (pl + r)| ≤ 1 / 9007199254740992 * |pl + r| + 1 / 2 ^ 300)
    (E : |r - V| ≤ 74 / 10 / 9007199254740992 * |r| + b)
    (bl : |xc - P| ≤ 1 / 2 ^ 25 * a) (el : |pl - (xc - P)| ≤ 1 / 2 ^ 77 * a)
    (hB : |xc + V - f| ≤ B) (hP : (1 - 1 / 2 ^ 25) * a ≤ |P|) (hb : b ≤ 1 / 2 ^ 67 * a)
    (hBa : B ≤ 8 / 10 / 2 ^ 60 * a) (ha : 1 / 2 ^ 62 ≤ a) :
    |P + L - f| ≤ 85 / 10 / 9007199254740992 * |L| + 9 / 10 / 2 ^ 60 * |P| := by
  have l0 := abs_nonneg L
  have k0 : |pl| ≤ 11 / 10 / 2 ^ 25 * a := by
    have := abs_le_of_sub el; linarith only [this, bl, ha]
  have k1 : |pl + r| ≤ 1000001 / 1000000 * |L| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (pl + r) L
    rw [abs_sub_comm] at this
    linarith only [this, eL, l0]
  have k2 : |r| ≤ |pl + r| + |pl| := by
    have := abs_sub (pl + r) pl; rwa [add_sub_cancel_left] at this
  have e : P + L - f = (L - (pl + r)) + (r - V) + (pl - (xc - P)) + (xc + V - f) := by ring
  have k := abs_add4 (L - (pl + r)) (r - V) (pl - (xc - P)) (xc + V - f)
  rw [e]
  linarith only [k, eL, E, el, hB, hb, hBa, k0, k1, k2, hP, ha, l0]

/-- The sum of the errors of `acos`: `s + se = C - P`, `C + Cl ≈ H = π/2`, `A` the arcsine. -/
theorem acos_realN {P pl r L xc V A C Cl H s se y1 y2 a X : ℝ}
    (eL : |L - (y1 + y2)| ≤ 1 / 9007199254740992 * |y1 + y2| + 1 / 2 ^ 300)
    (e1 : |y1 - (se - pl)| ≤ 1 / 9007199254740992 * |se - pl| + 1 / 2 ^ 300)
    (e2 : |y2 - (Cl - r)| ≤ 1 / 9007199254740992 * |Cl - r| + 1 / 2 ^ 300)
    (E : |r - V| ≤ 74 / 10 / 9007199254740992 * |r| + 1 / 2 ^ 69 * X) (h1 : X ≤ 1)
    (bl : |xc - P| ≤ 1 / 2 ^ 25 * a) (el : |pl - (xc - P)| ≤ 1 / 2 ^ 77 * a) (ha : a ≤ 2)
    (hB : |xc + V - A| ≤ 8 / 10 / 2 ^ 61) (vse : se = C - P - s) (hse : |se| ≤ 1 / 2 ^ 51)
    (hCl : |Cl| ≤ 1 / 2 ^ 52) (hpi : |C + Cl - H| ≤ 1 / 2 ^ 90) :
    |s + L - (H - A)| ≤ 95 / 10 / 9007199254740992 * |L| + 9 / 10 / 2 ^ 61 := by
  have l0 := abs_nonneg L
  have k0 : |pl| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub el; linarith only [this, bl, ha]
  have k1 := abs_sub se pl
  have k2 : |y1| ≤ 1 / 2 ^ 22 := by have := abs_le_of_sub e1; linarith only [this, k1, k0, hse]
  have k3 : |y1 + y2| ≤ 1000001 / 1000000 * |L| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (y1 + y2) L
    rw [abs_sub_comm] at this
    linarith only [this, eL, l0]
  have k4 : |y2| ≤ |y1 + y2| + |y1| := by
    have := abs_sub (y1 + y2) y1; rwa [add_sub_cancel_left] at this
  have k5 : |Cl - r| ≤ 1000001 / 1000000 * |y2| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (Cl - r) y2
    rw [abs_sub_comm (Cl - r) y2] at this
    linarith only [this, e2, abs_nonneg y2]
  have k6 : |r| ≤ |Cl - r| + |Cl| := by
    have := abs_sub (Cl - r) Cl; rwa [sub_sub_cancel_left, abs_neg] at this
  have e : s + L - (H - A) = ((L - (y1 + y2)) + (y1 - (se - pl)) + (y2 - (Cl - r)) - (r - V)) +
      (-(pl - (xc - P)) + (C + Cl - H) - (xc + V - A)) := by rw [vse]; ring
  have z1 := abs_add_le ((L - (y1 + y2)) + (y1 - (se - pl)) + (y2 - (Cl - r)) - (r - V))
    (-(pl - (xc - P)) + (C + Cl - H) - (xc + V - A))
  have z2 := abs_sub ((L - (y1 + y2)) + (y1 - (se - pl)) + (y2 - (Cl - r))) (r - V)
  have z3 := abs_add_three (L - (y1 + y2)) (y1 - (se - pl)) (y2 - (Cl - r))
  have z4 := abs_sub (-(pl - (xc - P)) + (C + Cl - H)) (xc + V - A)
  have z5 := abs_add_le (-(pl - (xc - P))) (C + Cl - H)
  rw [abs_neg] at z5
  rw [e]
  linarith only [z1, z2, z3, z4, z5, eL, e1, e2, E, el, hB, hpi, ha, h1, hse, hCl, k0, k1, k2, k3, k4, k5, k6, l0]

end Mathri.Atan.Geo
