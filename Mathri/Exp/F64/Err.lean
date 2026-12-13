/-
The error of the binary64 `exp` kernel (`Mathri.Exp.efKer64`), on real numbers.

As in `exp2` (`Mathri.Exp2.e64Main_real`), `th + tl ≈ T = 2^(i0/64 + i1/4096)` and
`fl = RN(RN(th·z)·(1 + s)) + tl` (the product by an FMA), but in natural units: `z ≈ x - k·log 2/4096`
with `|z| ≤ 0.7/8192`, and `1 + s ≈ (e^z - 1)/z` with `|s| ≤ 1/20000`. As `1 + s` is not rounded, the
error of the polynomial is small; the reduction's error is in `Ez`'s bound `3·2^-68`.
-/
module

import Mathri.Exp2.F64.Err
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The kernel's error**, on real numbers: `T` is `T0·T1`, `Ez` is `e^z - 1` (of the exact reduced
argument), `sex` the exact polynomial; each other hypothesis is one operation. -/
theorem ef64Main_real {th tl T z s sex Ez tz m fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 70)
    (hz : |z| ≤ 7 / 81920)
    (hss : |s - sex| ≤ 1 / 2 ^ 66)
    (hsa : |sex| ≤ 1 / 20000)
    (hE : |z * (1 + sex) - Ez| ≤ 3 / 2 ^ 68)
    (eA : |tz - th * z| ≤ 1 / 9007199254740992 * |th * z| + 1 / 2 ^ 200)
    (eA' : |tz - th * z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200)
    (eC : |m - tz * (1 + s)| ≤ 1 / 9007199254740992 * |tz * (1 + s)| + 1 / 2 ^ 78)
    (eC' : |tz * (1 + s)| ≤ 1 / 8192 - 1 / 2 ^ 70 → |m - tz * (1 + s)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 78)
    (eD : |fl - (m + tl)| ≤ 1 / 9007199254740992 * |m + tl| + 1 / 2 ^ 200)
    (eD' : |m + tl| ≤ 1 / 8192 → |fl - (m + tl)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200) :
    |th + fl - T * (1 + Ez)| ≤ 44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |fl| ≤ T * (1 + Ez) / 2 ^ 12 := by
  set P := 1 + s with hPd
  set Pex := 1 + sex with hPexd
  have hPP : |P - Pex| ≤ 1 / 2 ^ 66 := by rw [hPd, hPexd]; simpa using hss
  have hPa : |Pex| ≤ 20001 / 20000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hsa])
  have hzth : |th * z| ≤ th * (7 / 81920) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < th by linarith only [h1])]
    exact mul_le_mul_of_nonneg_left hz (by linarith only [h1])
  have hzP : |z * Pex| ≤ 7 / 81920 * (20001 / 20000) := pm hz hPa
  have hEz : |Ez| ≤ 1 / 11600 := by
    have := abs_le_of_sub (show |Ez - z * Pex| ≤ 3 / 2 ^ 68 by rw [abs_sub_comm]; exact hE)
    linarith only [this, hzP]
  have hPa' : |P| ≤ 20002 / 20000 := by have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htz : |tz| ≤ th * (7 / 81920) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eA; linarith only [this, hzth]
  have htzP : |tz * P| ≤ (th * (7 / 81920) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (20002 / 20000) :=
    pm htz hPa'
  have hma : |m| ≤ (th * (7 / 81920) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (20002 / 20000) *
      (1 + 1 / 2 ^ 53) + 1 / 2 ^ 78 := by
    have := abs_le_of_sub eC; linarith only [this, htzP]
  have hmtl : |m + tl| ≤ (th * (7 / 81920) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (20002 / 20000) *
      (1 + 1 / 2 ^ 53) + 1 / 2 ^ 78 + ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) :=
    (abs_add_le _ _).trans (by linarith only [hma, htl])
  have X1 : |(tz - th * z) * P| ≤ (1 / 2 ^ 53 * (th * (7 / 81920)) + 1 / 2 ^ 200) * (20002 / 20000) :=
    pm (by linarith only [eA, hzth]) hPa'
  have X1' : |(tz - th * z) * P| ≤ (1 / 2 ^ 66 + 1 / 2 ^ 200) * (20002 / 20000) := pm eA' hPa'
  have X2 : |th * z * (P - Pex)| ≤ th * (7 / 81920) * (1 / 2 ^ 66) := pm hzth hPP
  have X3 : |th * (z * Pex - Ez)| ≤ th * (3 / 2 ^ 68) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < th by linarith only [h1])]
    exact mul_le_mul_of_nonneg_left hE (by linarith only [h1])
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 11600 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 70 * (1 + 1 / 11600) := pm hH hEz1
  have X5 : |tl * Ez| ≤ ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) * (1 / 11600) := pm htl hEz
  have e : th + fl - T * (1 + Ez) = (fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez) - tl * Ez := by ring
  have hT : th - (1 + 2 * th) / 2 ^ 53 - 1 / 2 ^ 100 - 1 / 2 ^ 70 ≤ T := by
    have a1 := (abs_le.1 hH).2; have a2 := (abs_le.1 htl).1; linarith only [a1, a2]
  have hT0 : 0 ≤ T := by linarith only [hT, h1]
  have hTE : T * (1 - 1 / 11600) ≤ T * (1 + Ez) := by
    apply mul_le_mul_of_nonneg_left _ hT0
    have := (abs_le.1 hEz).1; linarith only [this]
  have hsum : |th + fl - T * (1 + Ez)| ≤ |fl - (m + tl)| + |m - tz * P| + |(tz - th * z) * P| +
      |th * z * (P - Pex)| + |th * (z * Pex - Ez)| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P + th * z * (P - Pex) +
      th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - Ez)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex)) (th * (z * Pex - Ez))
    have a4 := abs_add4 (fl - (m + tl)) (m - tz * P) ((tz - th * z) * P) (th * z * (P - Pex))
    linarith only [a1, a2, a3, a4]
  constructor
  · rcases le_or_gt th (357 / 250) with hs | hs
    · have hC := eC' (by linarith only [htzP, hs])
      have hD := eD' (by linarith only [hmtl, hs])
      linarith only [hsum, hC, hD, X1, X2, X3, X4, X5, hTE, hT, h1, hs]
    · linarith only [hsum, eC, htzP, eD, hmtl, X1', X2, X3, X4, X5, hTE, hT, h1, hs]
  · have := abs_le_of_sub eD
    linarith only [this, hmtl, hTE, hT, h1]

set_option maxHeartbeats 1000000 in
/-- The polynomial `q = z·(C2 + z·(C3 + z·C4))`, rounded at each step, against the exact one
`c2·z + c3·z² + c4·z³`. -/
theorem ef64P_real {z c2 c3 c4 q4 q3 q2 q1 q : ℝ} (hz : |z| ≤ 7 / 81920) (hc2 : |c2| ≤ 1 / 2)
    (hc3 : |c3| ≤ 17 / 100) (hc4 : |c4| ≤ 1 / 20)
    (e4 : |q4 - z * c4| ≤ 1 / 9007199254740992 * |z * c4| + 1 / 2 ^ 200)
    (e3 : |q3 - (c3 + q4)| ≤ 1 / 9007199254740992 * |c3 + q4| + 1 / 2 ^ 200)
    (e2 : |q2 - z * q3| ≤ 1 / 9007199254740992 * |z * q3| + 1 / 2 ^ 200)
    (e1 : |q1 - (c2 + q2)| ≤ 1 / 9007199254740992 * |c2 + q2| + 1 / 2 ^ 200)
    (e0 : |q - z * q1| ≤ 1 / 9007199254740992 * |z * q1| + 1 / 2 ^ 200) :
    |q - (c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 66 ∧
      |c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 1 / 20000 := by
  have hz2 : |z ^ 2| ≤ (7 / 81920) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (7 / 81920) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have a4 : |z * c4| ≤ 7 / 81920 * (1 / 20) := pm hz hc4
  have d4 : |q4 - z * c4| ≤ 1 / 2 ^ 70 := by linarith only [e4, a4]
  have hq4 : |q4| ≤ 1 / 100000 := by have := abs_le_of_sub e4; linarith only [this, a4]
  have a3 : |c3 + q4| ≤ 17 / 100 + 1 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc3, hq4])
  have d3 : |q3 - (c3 + q4)| ≤ 1 / 2 ^ 55 := by linarith only [e3, a3]
  have hq3 : |q3| ≤ 171 / 1000 := by have := abs_le_of_sub e3; linarith only [this, a3]
  have a2 : |z * q3| ≤ 7 / 81920 * (171 / 1000) := pm hz hq3
  have d2 : |q2 - z * q3| ≤ 1 / 2 ^ 69 := by linarith only [e2, a2]
  have hq2 : |q2| ≤ 2 / 100000 := by have := abs_le_of_sub e2; linarith only [this, a2]
  have a1 : |c2 + q2| ≤ 1 / 2 + 2 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc2, hq2])
  have d1 : |q1 - (c2 + q2)| ≤ 1 / 9007199254740992 * (1 / 2 + 2 / 100000) + 1 / 2 ^ 200 := by
    linarith only [e1, a1]
  have hq1 : |q1| ≤ 1 / 2 + 3 / 100000 := by have := abs_le_of_sub e1; linarith only [this, a1]
  have a0 : |z * q1| ≤ 7 / 81920 * (1 / 2 + 3 / 100000) := pm hz hq1
  have d0 : |q - z * q1| ≤ 1 / 9007199254740992 * (7 / 81920 * (1 / 2 + 3 / 100000)) +
      1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left a0 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [e0, this]
  have X4 := pm hz2 d4
  have X3 := pm hz2 d3
  have X2 := pm hz d2
  have X1 := pm hz d1
  have e : q - (c2 * z + c3 * z ^ 2 + c4 * z ^ 3) = z ^ 2 * (q4 - z * c4) + z ^ 2 * (q3 - (c3 + q4)) +
      z * (q2 - z * q3) + z * (q1 - (c2 + q2)) + (q - z * q1) := by ring
  constructor
  · rw [e]
    have := abs_add4 (z ^ 2 * (q4 - z * c4)) (z ^ 2 * (q3 - (c3 + q4))) (z * (q2 - z * q3))
      (z * (q1 - (c2 + q2)))
    have := abs_add_le (z ^ 2 * (q4 - z * c4) + z ^ 2 * (q3 - (c3 + q4)) + z * (q2 - z * q3) +
      z * (q1 - (c2 + q2))) (q - z * q1)
    linarith only [this, ‹|z ^ 2 * (q4 - z * c4) + z ^ 2 * (q3 - (c3 + q4)) + z * (q2 - z * q3) +
      z * (q1 - (c2 + q2))| ≤ _›, X4, X3, X2, X1, d0]
  · have b1 := pm hc2 hz
    have b2 := pm hc3 hz2
    have b3 := pm hc4 hz3
    have := abs_add_le (c2 * z + c3 * z ^ 2) (c4 * z ^ 3)
    have := abs_add_le (c2 * z) (c3 * z ^ 2)
    linarith only [this, ‹|c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ _›, b1, b2, b3]

/-- The polynomial against `e^z - 1`: Taylor's bound, and the coefficients `1/6` and `1/24`
within `2^-50`. -/
theorem ef64Approx {z c3 c4 : ℝ} (hz : |z| ≤ 7 / 81920) (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50)
    (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50) :
    |z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp z - 1)| ≤ 1 / 2 ^ 72 := by
  have hb := Real.exp_bound (x := z) (by linarith only [hz]) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have h5 : |z| ^ 5 ≤ (7 / 81920) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have hz3 : |z ^ 3| ≤ (7 / 81920) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z ^ 4| ≤ (7 / 81920) ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have b3 := pm hz3 hc3
  have b4 := pm hz4 hc4
  have e : z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp z - 1) =
      -(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) + z ^ 3 * (c3 - 1 / 6) +
        z ^ 4 * (c4 - 1 / 24) := by ring
  rw [e]
  have t1 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) +
    z ^ 3 * (c3 - 1 / 6)) (z ^ 4 * (c4 - 1 / 24))
  have t2 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)))
    (z ^ 3 * (c3 - 1 / 6))
  rw [abs_neg] at t2
  have hb' : |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)| ≤ |z| ^ 5 / 100 := by
    convert hb using 2; ring
  linarith only [t1, t2, hb', h5, b3, b4]

/-- The computed `z` against the exact `zt`: `e^z - e^zt` is about `z - zt`. -/
theorem ef64_hE {z zt Pex : ℝ} (hzz : |z - zt| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 72) (hzt : |zt| ≤ 1 / 8192)
    (hA : |z * Pex - (Real.exp z - 1)| ≤ 1 / 2 ^ 72) :
    |z * Pex - (Real.exp zt - 1)| ≤ 3 / 2 ^ 68 := by
  set d := z - zt with hdd
  have hd1 : |d| ≤ 1 := by linarith only [hzz]
  have h1 := Real.abs_exp_sub_one_sub_id_le hd1
  have hd2 : d ^ 2 ≤ |d| * (1 / 2 ^ 66) := by
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left (by linarith only [hzz]) (abs_nonneg _)
  have hed : |Real.exp d - 1| ≤ |d| * (1 + 1 / 2 ^ 66) := by
    have := abs_sub_abs_le_abs_sub (Real.exp d - 1) d
    have : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have e : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith only [h1])
    linarith only [this, hd2]
  have hezt : |Real.exp zt| ≤ 1 + 1 / 4096 := by
    have := Real.abs_exp_sub_one_le (show |zt| ≤ 1 by linarith only [hzt])
    have := abs_le_of_sub this
    rw [abs_one] at this; linarith only [this, ‹|Real.exp zt - 1| ≤ _›, hzt]
  have e2 : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp d - 1) := by
    rw [hdd, mul_sub, ← Real.exp_add]; ring_nf
  have hdiff : |Real.exp z - Real.exp zt| ≤ (1 + 1 / 4096) * ((1 / 2 ^ 67 + 1 / 2 ^ 72) *
      (1 + 1 / 2 ^ 66)) := by
    rw [e2]
    exact pm hezt (hed.trans (mul_le_mul_of_nonneg_right hzz (by norm_num)))
  have e : z * Pex - (Real.exp zt - 1) = (z * Pex - (Real.exp z - 1)) +
      (Real.exp z - Real.exp zt) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hA, hdiff]

end Mathri.Exp
