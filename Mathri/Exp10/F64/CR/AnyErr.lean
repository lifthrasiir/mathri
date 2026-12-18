/-
The error of `exp10_cr`'s fast path in the caller's mode (`Mathri.Exp10.a10Ker`), on real numbers.
In a directed mode the reduction leaves `|z|` up to about `log10 2/4096` (not half of it), and every
operation is within `2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.F64.weakM`).

* `a10Approx`: `z·(c1 + c2·z + c3·z² + c4·z³)` within `0.335·2^-64` of `e^(z·L) - 1` on
  `|z| ≤ 1/13590`, for coefficients within `2^-52`, `2^-50`, `2^-50`, `2^-48` of `L^i/i!`.
* `a10P_real`: the polynomial of three FMAs, within `2.311·2^-52` of the exact one.
* `a10Main_real`: `th + fl` within `27·th/2^66` of `T·e^(zt·L)`, and `|fl| ≤ th/2^12`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64

/-- **The approximation** on `|z| ≤ 1/13590`. -/
theorem a10Approx {z L c1 c2 c3 c4 : ℝ} (hz : |z| ≤ 1 / 13590) (hL : |L| ≤ 23026 / 10000)
    (hc1 : |c1 - L| ≤ 1 / 2 ^ 52) (hc2 : |c2 - L ^ 2 / 2| ≤ 1 / 2 ^ 50)
    (hc3 : |c3 - L ^ 3 / 6| ≤ 1 / 2 ^ 50) (hc4 : |c4 - L ^ 4 / 24| ≤ 1 / 2 ^ 48) :
    |z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1)| ≤
      335 / 1000 / 2 ^ 64 := by
  have hw : |z * L| ≤ 1 / 13590 * (23026 / 10000) := pm hz hL
  have hb := Real.exp_bound (x := z * L) (by linarith only [hw]) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have h5 : |z * L| ^ 5 ≤ (1 / 13590 * (23026 / 10000)) ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg _) hw 5
  have hz2 : |z ^ 2| ≤ (1 / 13590) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (1 / 13590) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z ^ 4| ≤ (1 / 13590) ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have b1 := pm hz hc1
  have b2 := pm hz2 hc2
  have b3 := pm hz3 hc3
  have b4 := pm hz4 hc4
  have e : z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1) =
      -(Real.exp (z * L) - (1 + z * L + (z * L) ^ 2 / 2 + (z * L) ^ 3 / 6 + (z * L) ^ 4 / 24)) +
        (z * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6) +
          z ^ 4 * (c4 - L ^ 4 / 24)) := by ring
  rw [e]
  have t1 := abs_add_le (-(Real.exp (z * L) -
    (1 + z * L + (z * L) ^ 2 / 2 + (z * L) ^ 3 / 6 + (z * L) ^ 4 / 24)))
    (z * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6) + z ^ 4 * (c4 - L ^ 4 / 24))
  rw [abs_neg] at t1
  have t2 := abs_add4 (z * (c1 - L)) (z ^ 2 * (c2 - L ^ 2 / 2)) (z ^ 3 * (c3 - L ^ 3 / 6))
    (z ^ 4 * (c4 - L ^ 4 / 24))
  have hb' : |Real.exp (z * L) - (1 + z * L + (z * L) ^ 2 / 2 + (z * L) ^ 3 / 6 + (z * L) ^ 4 / 24)|
      ≤ |z * L| ^ 5 / 100 := by
    rw [abs_mul]; linarith only [hb]
  linarith only [t1, t2, hb', h5, b1, b2, b3, b4]

set_option maxHeartbeats 1000000 in
/-- **The polynomial in any mode**: `q4 = fma(z, c4, c3)`, `q2 = fma(z, q4, c2)`,
`p = fma(z, q2, c1)`. -/
theorem a10P_real {z c1 c2 c3 c4 q4 q2 p : ℝ} (hz : |z| ≤ 1 / 13590)
    (hc1 : |c1| ≤ 23026 / 10000) (hc2 : |c2| ≤ 2651 / 1000) (hc3 : |c3| ≤ 2035 / 1000)
    (hc4 : |c4| ≤ 1172 / 1000)
    (e4 : |q4 - (z * c4 + c3)| ≤ 1 / 4503599627370496 * |z * c4 + c3| + 1 / 2 ^ 199)
    (e2 : |q2 - (z * q4 + c2)| ≤ 1 / 4503599627370496 * |z * q4 + c2| + 1 / 2 ^ 199)
    (ep : |p - (z * q2 + c1)| ≤ 1 / 4503599627370496 * |z * q2 + c1| + 1 / 2 ^ 199) :
    |p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 2311 / 1000 / 2 ^ 52 ∧
      |c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 23029 / 10000 := by
  have a4' : |z * c4| ≤ 1 / 13590 * (1172 / 1000) := pm hz hc4
  have a4 : |z * c4 + c3| ≤ 1 / 13590 * (1172 / 1000) + 2035 / 1000 :=
    (abs_add_le _ _).trans (by linarith only [a4', hc3])
  have d4 : |q4 - (z * c4 + c3)| ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left a4 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e4, this]
  have hq4 : |q4| ≤ 2036 / 1000 := by have := abs_le_of_sub d4; linarith only [this, a4]
  have a2' : |z * q4| ≤ 1 / 13590 * (2036 / 1000) := pm hz hq4
  have a2 : |z * q4 + c2| ≤ 1 / 13590 * (2036 / 1000) + 2651 / 1000 :=
    (abs_add_le _ _).trans (by linarith only [a2', hc2])
  have d2 : |q2 - (z * q4 + c2)| ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left a2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e2, this]
  have hq2 : |q2| ≤ 2652 / 1000 := by have := abs_le_of_sub d2; linarith only [this, a2]
  have ap' : |z * q2| ≤ 1 / 13590 * (2652 / 1000) := pm hz hq2
  have ap : |z * q2 + c1| ≤ 1 / 13590 * (2652 / 1000) + 23026 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [ap', hc1])
  have dp : |p - (z * q2 + c1)| ≤ 1 / 4503599627370496 * (1 / 13590 * (2652 / 1000) +
      23026 / 10000) + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left ap (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ep, this]
  have hz2 : |z ^ 2| ≤ (1 / 13590) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (1 / 13590) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have X2 := pm hz d2
  have X4 := pm hz2 d4
  have e : p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) = (p - (z * q2 + c1)) +
      z * (q2 - (z * q4 + c2)) + z ^ 2 * (q4 - (z * c4 + c3)) := by ring
  constructor
  · rw [e]
    have b1 := abs_add_le ((p - (z * q2 + c1)) + z * (q2 - (z * q4 + c2)))
      (z ^ 2 * (q4 - (z * c4 + c3)))
    have b2 := abs_add_le (p - (z * q2 + c1)) (z * (q2 - (z * q4 + c2)))
    linarith only [b1, b2, dp, X2, X4]
  · have b1 := pm hc2 hz
    have b2 := pm hc3 hz2
    have b3 := pm hc4 hz3
    have t1 := abs_add4 c1 (c2 * z) (c3 * z ^ 2) (c4 * z ^ 3)
    linarith only [t1, hc1, b1, b2, b3]

set_option maxHeartbeats 1000000 in
/-- `e^(z·L) - e^(zt·L)` for `z` within `0.61·2^-64` of `zt`. -/
theorem a10_dz {z zt L : ℝ} (hzz : |z - zt| ≤ 61 / 100 / 2 ^ 64) (hzt : |zt| ≤ 1 / 13600)
    (hL0 : 0 < L) (hL : L ≤ 23026 / 10000) :
    |Real.exp (z * L) - Real.exp (zt * L)| ≤ 1406 / 1000 / 2 ^ 64 ∧
      |Real.exp (zt * L) - 1| ≤ 1 / 5900 := by
  set d := (z - zt) * L with hdd
  have hdb : |d| ≤ 61 / 100 / 2 ^ 64 * (23026 / 10000) := by
    rw [hdd, abs_mul, abs_of_pos hL0]
    exact mul_le_mul hzz hL (by linarith only [hL0]) (by norm_num)
  have hd1 : |d| ≤ 1 := by linarith only [hdb]
  have h1 := Real.abs_exp_sub_one_sub_id_le hd1
  have hd2 : d ^ 2 ≤ |d| * (1 / 2 ^ 60) := by
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left (by linarith only [hdb]) (abs_nonneg _)
  have hed : |Real.exp d - 1| ≤ |d| * (1 + 1 / 2 ^ 60) := by
    have : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have e : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith only [h1])
    linarith only [this, hd2]
  have hw : |zt * L| ≤ 1 / 13600 * (23026 / 10000) := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul hzt hL hL0.le (by norm_num)
  have h2 := Real.abs_exp_sub_one_sub_id_le (show |zt * L| ≤ 1 by linarith only [hw])
  have hw2 : (zt * L) ^ 2 ≤ |zt * L| * (1 / 1000) := by
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw]) (abs_nonneg _)
  have hE1 : |Real.exp (zt * L) - 1| ≤ 1 / 5900 := by
    have e : Real.exp (zt * L) - 1 = (Real.exp (zt * L) - 1 - zt * L) + zt * L := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [h2, hw2, hw]
  have hezt : |Real.exp (zt * L)| ≤ 1 + 1 / 5900 := by
    have := abs_le_of_sub hE1; rw [abs_one] at this; exact this
  have e2 : Real.exp (z * L) - Real.exp (zt * L) = Real.exp (zt * L) * (Real.exp d - 1) := by
    rw [hdd, mul_sub, ← Real.exp_add]; ring_nf
  refine ⟨?_, hE1⟩
  rw [e2]
  have := pm hezt (hed.trans (mul_le_mul_of_nonneg_right hdb (by norm_num)))
  linarith only [this]

set_option maxHeartbeats 1000000 in
/-- **The kernel's error in any mode**, on real numbers: `T` the exact table value, `zt` the
exact reduced argument, `Pex` the exact polynomial, `tz` and `fl` the roundings of `th·z` and of
the FMA `tz·p + tl`. -/
theorem a10Main_real {th tl T z zt L P Pex tz fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (2 + th) / 2 ^ 52 + 1 / 2 ^ 98)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 96)
    (hz : |z| ≤ 1 / 13590) (hzz : |z - zt| ≤ 61 / 100 / 2 ^ 64) (hzt : |zt| ≤ 1 / 13600)
    (hL0 : 0 < L) (hL : L ≤ 23026 / 10000)
    (hP : |P - Pex| ≤ 2311 / 1000 / 2 ^ 52) (hPa : |Pex| ≤ 23029 / 10000)
    (hE : |z * Pex - (Real.exp (z * L) - 1)| ≤ 335 / 1000 / 2 ^ 64)
    (etz : |tz - th * z| ≤ 1 / 4503599627370496 * |th * z| + 1 / 2 ^ 199)
    (efl : |fl - (tz * P + tl)| ≤ 1 / 4503599627370496 * |tz * P + tl| + 1 / 2 ^ 199) :
    |th + fl - T * Real.exp (zt * L)| ≤ 27 * th / 2 ^ 66 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hzth : |th * z| ≤ th * (1 / 13590) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hPb : |P| ≤ 23030 / 10000 := by have := abs_le_of_sub hP; linarith only [this, hPa]
  have hsm : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by linarith only [h1]
  have etz' : |tz - th * z| ≤ th * (1 / 13590) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzth (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [etz, this]
  have htz : |tz| ≤ th * (1 / 13589) := by
    have := abs_le_of_sub etz'; linarith only [this, hzth, hsm, h1]
  have htzP : |tz * P| ≤ th * (1 / 13589) * (23030 / 10000) := pm htz hPb
  have htl2 : |tl| ≤ th / 2 ^ 50 := by
    have : (2 + th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ th / 2 ^ 50 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [h1]
    linarith only [htl, this]
  have hS : |tz * P + tl| ≤ th * (1 / 13589) * (23030 / 10000) + th / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [htzP, htl2])
  have efl' : |fl - (tz * P + tl)| ≤ (th * (1 / 13589) * (23030 / 10000) + th / 2 ^ 50) /
      4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [efl, this]
  obtain ⟨hdz, hEz⟩ := a10_dz hzz hzt hL0 hL
  set Ez := Real.exp (zt * L) - 1 with hEzd
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 5900 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  have X1 : |(tz - th * z) * P| ≤ (th * (1 / 13590) / 4503599627370496 + 1 / 2 ^ 199) *
      (23030 / 10000) := pm etz' hPb
  have X2 : |th * z * (P - Pex)| ≤ th * (1 / 13590) * (2311 / 1000 / 2 ^ 52) := pm hzth hP
  have X3 : |th * (z * Pex - (Real.exp (z * L) - 1))| ≤ th * (335 / 1000 / 2 ^ 64) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have X4 : |th * (Real.exp (z * L) - Real.exp (zt * L))| ≤ th * (1406 / 1000 / 2 ^ 64) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hdz hth0.le
  have X5 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 96 * (1 + 1 / 5900) := pm hH hEz1
  have X6 : |tl * Ez| ≤ ((2 + th) / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 5900) := pm htl hEz
  have e : th + fl - T * Real.exp (zt * L) = (fl - (tz * P + tl)) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - (Real.exp (z * L) - 1)) +
      th * (Real.exp (z * L) - Real.exp (zt * L)) + (th + tl - T) * (1 + Ez) - tl * Ez := by
    rw [hEzd]; ring
  have hsum : |th + fl - T * Real.exp (zt * L)| ≤ |fl - (tz * P + tl)| + |(tz - th * z) * P| +
      |th * z * (P - Pex)| + |th * (z * Pex - (Real.exp (z * L) - 1))| +
      |th * (Real.exp (z * L) - Real.exp (zt * L))| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (tz * P + tl)) + (tz - th * z) * P + th * z * (P - Pex) +
      th * (z * Pex - (Real.exp (z * L) - 1)) + th * (Real.exp (z * L) - Real.exp (zt * L)) +
      (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (tz * P + tl)) + (tz - th * z) * P + th * z * (P - Pex) +
      th * (z * Pex - (Real.exp (z * L) - 1)) + th * (Real.exp (z * L) - Real.exp (zt * L)))
      ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (tz * P + tl)) + (tz - th * z) * P + th * z * (P - Pex) +
      th * (z * Pex - (Real.exp (z * L) - 1))) (th * (Real.exp (z * L) - Real.exp (zt * L)))
    have a4 := abs_add4 (fl - (tz * P + tl)) ((tz - th * z) * P) (th * z * (P - Pex))
      (th * (z * Pex - (Real.exp (z * L) - 1)))
    linarith only [a1, a2, a3, a4]
  have hsmall : (1 : ℝ) / 2 ^ 96 ≤ th * (1 / 2 ^ 96) := by linarith only [h1]
  constructor
  · linarith only [hsum, efl', X1, X2, X3, X4, X5, X6, hsmall, hsm, h1]
  · have := abs_le_of_sub efl'
    linarith only [this, hS, h1, hsm]

end Mathri.Exp10
