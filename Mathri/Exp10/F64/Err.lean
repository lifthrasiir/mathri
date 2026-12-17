/-
The error of the binary64 `exp10` kernel (`Mathri.Exp10.e10Ker64`), on real numbers.

`th + tl ≈ T = 2^(i0/64 + i1/4096)` as in `exp2`, `z ≈ zt = x - k·log10 2/4096` with
`|z| ≤ 3.675·10^-5`, `p ≈ Pex = c1 + c2·z + c3·z² + c4·z³ ≈ (10^z - 1)/z`, and
`fl = RN(RN(th·z)·p + tl)` (one FMA). Every error is relative to `th ≥ 1`, so one bound
covers the whole binade: about `45·10^-21·th` against the `44·2^-69 ≈ 74.5·10^-21` of `exp2`'s
kernels (`Mathri.Exp2.E64KerOK`).
-/
module

import Mathri.Exp2.F64.Err
public import Mathri.F64.Err
public import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The kernel's error**, on real numbers: `T` is `T0·T1`, `Ez` is `10^zt - 1`, `Pex` the exact
polynomial; `eA` and `eD` are the two roundings of `th·z` and of the FMA. -/
theorem e10Main_real {th tl T z p Pex Ez tz fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 70)
    (hz : |z| ≤ 3675 / 10 ^ 8)
    (hpp : |p - Pex| ≤ 256 / 10 ^ 18)
    (hPa : |Pex| ≤ 23027 / 10000)
    (hE : |z * Pex - Ez| ≤ 166 / 10 ^ 22)
    (eA : |tz - th * z| ≤ 1 / 9007199254740992 * |th * z| + 1 / 2 ^ 200)
    (eD : |fl - (tz * p + tl)| ≤ 1 / 9007199254740992 * |tz * p + tl| + 1 / 2 ^ 200) :
    |th + fl - T * (1 + Ez)| ≤ 44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |fl| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have hth0 : (0 : ℝ) < th := by linarith only [h1]
  have hzth : |th * z| ≤ th * (3675 / 10 ^ 8) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hpa : |p| ≤ 23028 / 10000 := by
    have := abs_le_of_sub hpp; linarith only [this, hPa]
  have htz : |tz| ≤ th * (3675 / 10 ^ 8) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eA; linarith only [this, hzth]
  have htzp : |tz * p| ≤
      (th * (3675 / 10 ^ 8) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200) * (23028 / 10000) :=
    pm htz hpa
  have hS : |tz * p + tl| ≤
      (th * (3675 / 10 ^ 8) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200) * (23028 / 10000) +
        ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) :=
    (abs_add_le _ _).trans (by linarith only [htzp, htl])
  have hzP : |z * Pex| ≤ 3675 / 10 ^ 8 * (23027 / 10000) := pm hz hPa
  have hEz : |Ez| ≤ 84625 / 10 ^ 9 := by
    have := abs_le_of_sub (show |Ez - z * Pex| ≤ 166 / 10 ^ 22 by rw [abs_sub_comm]; exact hE)
    linarith only [this, hzP]
  have XB : |(tz - th * z) * p| ≤
      (1 / 9007199254740992 * (th * (3675 / 10 ^ 8)) + 1 / 2 ^ 200) * (23028 / 10000) :=
    pm (by linarith only [eA, hzth]) hpa
  have XC : |th * z * (p - Pex)| ≤ th * (3675 / 10 ^ 8) * (256 / 10 ^ 18) := pm hzth hpp
  have XD : |th * (z * Pex - Ez)| ≤ th * (166 / 10 ^ 22) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have hEz1 : |1 + Ez| ≤ 1 + 84625 / 10 ^ 9 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hEz])
  have XE : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 70 * (1 + 84625 / 10 ^ 9) := pm hH hEz1
  have XF : |tl * Ez| ≤ ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) * (84625 / 10 ^ 9) := pm htl hEz
  have e : th + fl - T * (1 + Ez) = (fl - (tz * p + tl)) + (tz - th * z) * p +
      th * z * (p - Pex) + th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez) - tl * Ez := by ring
  have hT : th - (1 + 2 * th) / 2 ^ 53 - 1 / 2 ^ 100 - 1 / 2 ^ 70 ≤ T := by
    have a1 := (abs_le.1 hH).2; have a2 := (abs_le.1 htl).1; linarith only [a1, a2]
  have hT0 : 0 ≤ T := by linarith only [hT, h1]
  have hTE : T * (1 - 84625 / 10 ^ 9) ≤ T * (1 + Ez) := by
    apply mul_le_mul_of_nonneg_left _ hT0
    have := (abs_le.1 hEz).1; linarith only [this]
  have hsum : |th + fl - T * (1 + Ez)| ≤ |fl - (tz * p + tl)| + |(tz - th * z) * p| +
      |th * z * (p - Pex)| + |th * (z * Pex - Ez)| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (tz * p + tl)) + (tz - th * z) * p + th * z * (p - Pex) +
      th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (tz * p + tl)) + (tz - th * z) * p + th * z * (p - Pex) +
      th * (z * Pex - Ez)) ((th + tl - T) * (1 + Ez))
    have a4 := abs_add4 (fl - (tz * p + tl)) ((tz - th * z) * p) (th * z * (p - Pex))
      (th * (z * Pex - Ez))
    linarith only [a1, a2, a4]
  constructor
  · linarith only [hsum, eD, hS, XB, XC, XD, XE, XF, hTE, hT, h1]
  · have := abs_le_of_sub eD
    linarith only [this, hS, hTE, hT, h1]

set_option maxHeartbeats 1000000 in
/-- The polynomial `p = c1 + z·(c2 + z·(c3 + z·c4))`, rounded at each step, against the exact one
`c1 + c2·z + c3·z² + c4·z³`. -/
theorem e10P_real {z c1 c2 c3 c4 q4 q3 q2 q1 q0 p : ℝ} (hz : |z| ≤ 3675 / 10 ^ 8)
    (hc1 : |c1| ≤ 23026 / 10000) (hc2 : |c2| ≤ 2651 / 1000) (hc3 : |c3| ≤ 2035 / 1000)
    (hc4 : |c4| ≤ 1172 / 1000)
    (e4 : |q4 - z * c4| ≤ 1 / 9007199254740992 * |z * c4| + 1 / 2 ^ 200)
    (e3 : |q3 - (c3 + q4)| ≤ 1 / 9007199254740992 * |c3 + q4| + 1 / 2 ^ 200)
    (e2 : |q2 - z * q3| ≤ 1 / 9007199254740992 * |z * q3| + 1 / 2 ^ 200)
    (e1 : |q1 - (c2 + q2)| ≤ 1 / 9007199254740992 * |c2 + q2| + 1 / 2 ^ 200)
    (e0 : |q0 - z * q1| ≤ 1 / 9007199254740992 * |z * q1| + 1 / 2 ^ 200)
    (ep : |p - (c1 + q0)| ≤ 1 / 9007199254740992 * |c1 + q0| + 1 / 2 ^ 200) :
    |p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 256 / 10 ^ 18 ∧
      |c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 23027 / 10000 := by
  have hz2 : |z ^ 2| ≤ (3675 / 10 ^ 8) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (3675 / 10 ^ 8) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have a4 : |z * c4| ≤ 3675 / 10 ^ 8 * (1172 / 1000) := pm hz hc4
  have d4 : |q4 - z * c4| ≤ 1 / 2 ^ 66 := by linarith only [e4, a4]
  have hq4 : |q4| ≤ 5 / 100000 := by have := abs_le_of_sub e4; linarith only [this, a4]
  have a3 : |c3 + q4| ≤ 2035 / 1000 + 5 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc3, hq4])
  have d3 : |q3 - (c3 + q4)| ≤ 1 / 2 ^ 51 := by linarith only [e3, a3]
  have hq3 : |q3| ≤ 2036 / 1000 := by have := abs_le_of_sub e3; linarith only [this, a3]
  have a2 : |z * q3| ≤ 3675 / 10 ^ 8 * (2036 / 1000) := pm hz hq3
  have d2 : |q2 - z * q3| ≤ 1 / 2 ^ 65 := by linarith only [e2, a2]
  have hq2 : |q2| ≤ 8 / 100000 := by have := abs_le_of_sub e2; linarith only [this, a2]
  have a1 : |c2 + q2| ≤ 2651 / 1000 + 8 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc2, hq2])
  have d1 : |q1 - (c2 + q2)| ≤ 1 / 2 ^ 51 := by linarith only [e1, a1]
  have hq1 : |q1| ≤ 2652 / 1000 := by have := abs_le_of_sub e1; linarith only [this, a1]
  have a0 : |z * q1| ≤ 3675 / 10 ^ 8 * (2652 / 1000) := pm hz hq1
  have d0 : |q0 - z * q1| ≤ 1 / 2 ^ 65 := by linarith only [e0, a0]
  have hq0 : |q0| ≤ 10 / 100000 := by have := abs_le_of_sub e0; linarith only [this, a0]
  have ap : |c1 + q0| ≤ 23026 / 10000 + 10 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc1, hq0])
  have dp : |p - (c1 + q0)| ≤ 1 / 9007199254740992 * (23026 / 10000 + 10 / 100000) +
      1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left ap (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  have X4 := pm hz2 d4
  have X3 := pm hz2 d3
  have X2 := pm hz d2
  have X1 := pm hz d1
  have e : p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) = z ^ 2 * (q4 - z * c4) +
      z ^ 2 * (q3 - (c3 + q4)) + z * (q2 - z * q3) + z * (q1 - (c2 + q2)) + (q0 - z * q1) +
      (p - (c1 + q0)) := by ring
  constructor
  · rw [e]
    have b1 := abs_add4 (z ^ 2 * (q4 - z * c4)) (z ^ 2 * (q3 - (c3 + q4))) (z * (q2 - z * q3))
      (z * (q1 - (c2 + q2)))
    have b2 := abs_add_le (z ^ 2 * (q4 - z * c4) + z ^ 2 * (q3 - (c3 + q4)) + z * (q2 - z * q3) +
      z * (q1 - (c2 + q2)) + (q0 - z * q1)) (p - (c1 + q0))
    have b3 := abs_add_le (z ^ 2 * (q4 - z * c4) + z ^ 2 * (q3 - (c3 + q4)) + z * (q2 - z * q3) +
      z * (q1 - (c2 + q2))) (q0 - z * q1)
    linarith only [b1, b2, b3, X4, X3, X2, X1, d0, dp]
  · have b1 := pm hc2 hz
    have b2 := pm hc3 hz2
    have b3 := pm hc4 hz3
    have t1 := abs_add4 c1 (c2 * z) (c3 * z ^ 2) (c4 * z ^ 3)
    linarith only [t1, hc1, b1, b2, b3]

/-- The polynomial against `10^z - 1 = e^(z·log 10) - 1`: Taylor's bound, and the coefficients
within `2^-52`, `2^-50`, `2^-50`, `2^-48` of `L^i/i!`, `L = log 10`. -/
theorem e10Approx {z L c1 c2 c3 c4 : ℝ} (hz : |z| ≤ 3675 / 10 ^ 8) (hL : |L| ≤ 23026 / 10000)
    (hc1 : |c1 - L| ≤ 1 / 2 ^ 52) (hc2 : |c2 - L ^ 2 / 2| ≤ 1 / 2 ^ 50)
    (hc3 : |c3 - L ^ 3 / 6| ≤ 1 / 2 ^ 50) (hc4 : |c4 - L ^ 4 / 24| ≤ 1 / 2 ^ 48) :
    |z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1)| ≤ 83 / 10 ^ 22 := by
  have hw : |z * L| ≤ 3675 / 10 ^ 8 * (23026 / 10000) := pm hz hL
  have hb := Real.exp_bound (x := z * L) (by linarith only [hw]) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have h5 : |z * L| ^ 5 ≤ (3675 / 10 ^ 8 * (23026 / 10000)) ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg _) hw 5
  have hz2 : |z ^ 2| ≤ (3675 / 10 ^ 8) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (3675 / 10 ^ 8) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z ^ 4| ≤ (3675 / 10 ^ 8) ^ 4 := by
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

/-- The computed `z` against the exact `zt`: `10^z - 10^zt` is about `log 10·(z - zt)`. -/
theorem e10_hE {z zt L Pex : ℝ} (hzz : |z - zt| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 72)
    (hzt : |zt| ≤ 3675 / 10 ^ 8) (hL0 : 0 < L) (hL : L ≤ 23026 / 10000)
    (hA : |z * Pex - (Real.exp (z * L) - 1)| ≤ 83 / 10 ^ 22) :
    |z * Pex - (Real.exp (zt * L) - 1)| ≤ 166 / 10 ^ 22 := by
  set d := (z - zt) * L with hdd
  have hdb : |d| ≤ (1 / 2 ^ 68 + 1 / 2 ^ 72) * (23026 / 10000) := by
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
  have hw : |zt * L| ≤ 1 / 10000 := by
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hzt hL hL0.le (by norm_num)
    linarith only [this]
  have hezt : |Real.exp (zt * L)| ≤ 1 + 1 / 4096 := by
    have h2 := Real.abs_exp_sub_one_le (show |zt * L| ≤ 1 by linarith only [hw])
    have h3 := abs_le_of_sub h2
    rw [abs_one] at h3; linarith only [h3, h2, hw]
  have e2 : Real.exp (z * L) - Real.exp (zt * L) = Real.exp (zt * L) * (Real.exp d - 1) := by
    rw [hdd, mul_sub, ← Real.exp_add]; ring_nf
  have hdiff : |Real.exp (z * L) - Real.exp (zt * L)| ≤ (1 + 1 / 4096) *
      ((1 / 2 ^ 68 + 1 / 2 ^ 72) * (23026 / 10000) * (1 + 1 / 2 ^ 60)) := by
    rw [e2]
    exact pm hezt (hed.trans (mul_le_mul_of_nonneg_right hdb (by norm_num)))
  have e : z * Pex - (Real.exp (zt * L) - 1) = (z * Pex - (Real.exp (z * L) - 1)) +
      (Real.exp (z * L) - Real.exp (zt * L)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hA, hdiff]

end Mathri.Exp10
