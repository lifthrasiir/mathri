/-
The error of `exp2_cr`'s fast path in the caller's mode (`Mathri.Exp2.a2Ker`), on real numbers. In a
directed mode the reduction leaves `|z|` up to `2^-12` (not `2^-13`), and every operation is within
`2^-52·|z| + 2^-199` of its exact result (`Mathri.F64.weakM`).

* `a2Approx`: `z·(c1 + c2·z + c3·z² + c4·z³)` within `2^-66` of `2^z - 1` on `|z| ≤ 1/4095`, under
  `a2PolyOK` (checked on the coefficients by `decide`).
* `a2P_real`: the polynomial `P` in any mode, within `0.7·2^-52 + 2^-62` of the exact one.
* `a2Main_real`: `th + fl` within `27·th/2^66` of `T·2^zt`, and `|fl| ≤ th/2^12`.
-/
module

public import Mathri.Exp2.F64.Table
public import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64

/-- The polynomial's coefficients against Taylor's, to `2^-67` over `|z| ≤ 1/4095`. -/
def a2PolyOK (c1 c2 c3 c4 : ℚ) : Bool :=
  decide (1 / 4095 * e64D c1 1 1 + (1 / 4095) ^ 2 * e64D c2 2 2 + (1 / 4095) ^ 3 * e64D c3 3 6 +
    (1 / 4095) ^ 4 * e64D c4 4 24 ≤ 1 / 2 ^ 67)

private theorem a2Term {z : ℝ} (hz : |z| ≤ 1 / 4095) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 4095) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

private theorem a2PolyOK_spec {c1 c2 c3 c4 : ℚ} (h : a2PolyOK c1 c2 c3 c4 = true) {z : ℝ}
    (hz : |z| ≤ 1 / 4095) {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
      z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)| ≤ 1 / 2 ^ 67 := by
  unfold a2PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have t1 := a2Term hz c1 1 1 (by norm_num) hL
  have t2 := a2Term hz c2 2 2 (by norm_num) hL
  have t3 := a2Term hz c3 3 6 (by norm_num) hL
  have t4 := a2Term hz c4 4 24 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4
  have a1 := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  have a2 := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
  have a3 := abs_add_le (z * ((c1 : ℝ) - L)) (z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
  linarith only [h', t1, t2, t3, t4, a1, a2, a3]

private theorem exp_taylor4' {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)| ≤ |t| ^ 5 * (1 / 100) := by
  have h := Real.exp_bound ht (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  convert h using 2

/-- **The approximation** on `|z| ≤ 1/4095`: `z·(c1 + c2·z + c3·z² + c4·z³)` against `2^z - 1`. -/
theorem a2Approx {c1 c2 c3 c4 : ℚ} (h : a2PolyOK c1 c2 c3 c4 = true) {z : ℝ}
    (hz : |z| ≤ 1 / 4095) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - ((2 : ℝ) ^ z - 1)| ≤ 1 / 2 ^ 66 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h2]
  have hob := a2PolyOK_spec h hz (L := L) ⟨h1, h2⟩
  set t := z * L with ht
  have hta : |t| ≤ 7 / 40950 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |z| * L ≤ 1 / 4095 * (7 / 10) := mul_le_mul hz hLh hL0.le (by norm_num)
      _ = 7 / 40950 := by norm_num
  have hT := exp_taylor4' (t := t) (hta.trans (by norm_num))
  have hT5 : |t| ^ 5 * (1 / 100) ≤ 1 / 2 ^ 69 := by
    have : |t| ^ 5 ≤ (7 / 40950) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hta 5
    calc |t| ^ 5 * (1 / 100) ≤ (7 / 40950) ^ 5 * (1 / 100) := by gcongr
      _ ≤ 1 / 2 ^ 69 := by norm_num
  rw [Mathri.Real.two_rpow_eq]
  have e : z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1) =
      (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
        z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) := by
    rw [ht]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith only [hob, hT, hT5]

set_option maxHeartbeats 1000000 in
/-- **The polynomial in any mode**: `m4 = z·c4`, `a3 = c3 + m4`, `zz = z·z`, `m2 = zz·a3`,
`m1 = z·c2`, `s = m1 + m2`, `P = c1 + s`, each rounded. -/
theorem a2P_real {z c1 c2 c3 c4 m4 a3 zz m2 m1 s P : ℝ} (hz : |z| ≤ 1 / 4095)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (e4 : |m4 - z * c4| ≤ 1 / 4503599627370496 * |z * c4| + 1 / 2 ^ 199)
    (e3 : |a3 - (c3 + m4)| ≤ 1 / 4503599627370496 * |c3 + m4| + 1 / 2 ^ 199)
    (ezz : |zz - z * z| ≤ 1 / 4503599627370496 * |z * z| + 1 / 2 ^ 199)
    (e2 : |m2 - zz * a3| ≤ 1 / 4503599627370496 * |zz * a3| + 1 / 2 ^ 199)
    (e1 : |m1 - z * c2| ≤ 1 / 4503599627370496 * |z * c2| + 1 / 2 ^ 199)
    (es : |s - (m1 + m2)| ≤ 1 / 4503599627370496 * |m1 + m2| + 1 / 2 ^ 199)
    (eP : |P - (c1 + s)| ≤ 1 / 4503599627370496 * |c1 + s| + 1 / 2 ^ 199) :
    |P - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 6932 / 10000 / 2 ^ 52 + 1 / 2 ^ 62 ∧
      |c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 6933 / 10000 := by
  have hzc4 : |z * c4| ≤ 1 / 4095 * (1 / 64) := pm hz h4
  have hm4 : |m4| ≤ 1 / 4095 * (1 / 64) * 2 := by
    have := abs_le_of_sub e4
    have b := mul_le_mul_of_nonneg_left hzc4 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzc4, b]
  have hs3 : |c3 + m4| ≤ 1 / 16 + 1 / 4095 * (1 / 64) * 2 :=
    (abs_add_le _ _).trans (by linarith only [h3, hm4])
  have ha3 : |a3| ≤ 1 / 15 := by
    have := abs_le_of_sub e3
    have b := mul_le_mul_of_nonneg_left hs3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hs3, b]
  have hzz' : |z * z| ≤ 1 / 4095 * (1 / 4095) := pm hz hz
  have hzza : |zz| ≤ 1 / 4095 * (1 / 4095) * 2 := by
    have := abs_le_of_sub ezz
    have b := mul_le_mul_of_nonneg_left hzz' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzz', b]
  have hzza3 : |zz * a3| ≤ 1 / 4095 * (1 / 4095) * 2 * (1 / 15) := pm hzza ha3
  have hm2 : |m2| ≤ 1 / 4095 * (1 / 4095) * 2 * (1 / 15) * 2 := by
    have := abs_le_of_sub e2
    have b := mul_le_mul_of_nonneg_left hzza3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzza3, b]
  have hzc2 : |z * c2| ≤ 1 / 4095 * (1 / 4) := pm hz h2
  have hm1 : |m1| ≤ 1 / 4095 * (1 / 4) * 2 := by
    have := abs_le_of_sub e1
    have b := mul_le_mul_of_nonneg_left hzc2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzc2, b]
  have hm12 : |m1 + m2| ≤ 1 / 4095 * (1 / 4) * 2 + 1 / 4095 * (1 / 4095) * 2 * (1 / 15) * 2 :=
    (abs_add_le _ _).trans (by linarith only [hm1, hm2])
  have hsa : |s| ≤ 1 / 4000 := by
    have := abs_le_of_sub es
    have b := mul_le_mul_of_nonneg_left hm12 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hm12, b]
  have hc1s : |c1 + s| ≤ 6931472 / 10000000 + 1 / 4000 :=
    (abs_add_le _ _).trans (by linarith only [h1, hsa])
  -- the errors, outermost first
  have dP : |P - (c1 + s)| ≤ (6931472 / 10000000 + 1 / 4000) / 4503599627370496 + 1 / 2 ^ 199 := by
    have b := mul_le_mul_of_nonneg_left hc1s (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [eP, b]
  have ds : |s - (m1 + m2)| ≤ 1 / 2 ^ 64 := by
    have b := mul_le_mul_of_nonneg_left hm12 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [es, b]
  have d1 : |m1 - z * c2| ≤ 1 / 2 ^ 65 := by
    have b := mul_le_mul_of_nonneg_left hzc2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e1, b]
  have d2 : |m2 - zz * a3| ≤ 1 / 2 ^ 76 := by
    have b := mul_le_mul_of_nonneg_left hzza3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e2, b]
  have dzz : |(zz - z * z) * a3| ≤ (1 / 4503599627370496 * (1 / 4095 * (1 / 4095)) + 1 / 2 ^ 199) *
      (1 / 15) := by
    refine pm ?_ ha3
    have b := mul_le_mul_of_nonneg_left hzz' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ezz, b]
  have d3 : |z * z * (a3 - (c3 + m4))| ≤ 1 / 4095 * (1 / 4095) *
      (1 / 4503599627370496 * (1 / 16 + 1 / 4095 * (1 / 64) * 2) + 1 / 2 ^ 199) := by
    refine pm hzz' ?_
    have b := mul_le_mul_of_nonneg_left hs3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e3, b]
  have d4 : |z * z * (m4 - z * c4)| ≤ 1 / 4095 * (1 / 4095) *
      (1 / 4503599627370496 * (1 / 4095 * (1 / 64)) + 1 / 2 ^ 199) := by
    refine pm hzz' ?_
    have b := mul_le_mul_of_nonneg_left hzc4 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e4, b]
  constructor
  · have e : P - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) = (P - (c1 + s)) + (s - (m1 + m2)) +
        (m1 - z * c2) + (m2 - zz * a3) + (zz - z * z) * a3 + z * z * (a3 - (c3 + m4)) +
        z * z * (m4 - z * c4) := by ring
    rw [e]
    have a1 := abs_add_le ((P - (c1 + s)) + (s - (m1 + m2)) + (m1 - z * c2) + (m2 - zz * a3) +
      (zz - z * z) * a3 + z * z * (a3 - (c3 + m4))) (z * z * (m4 - z * c4))
    have a2 := abs_add_le ((P - (c1 + s)) + (s - (m1 + m2)) + (m1 - z * c2) + (m2 - zz * a3) +
      (zz - z * z) * a3) (z * z * (a3 - (c3 + m4)))
    have a3' := abs_add_le ((P - (c1 + s)) + (s - (m1 + m2)) + (m1 - z * c2) + (m2 - zz * a3))
      ((zz - z * z) * a3)
    have a4 := abs_add4 (P - (c1 + s)) (s - (m1 + m2)) (m1 - z * c2) (m2 - zz * a3)
    linarith only [a1, a2, a3', a4, dP, ds, d1, d2, dzz, d3, d4]
  · have hz2 : |c2 * z| ≤ 1 / 4 * (1 / 4095) := by rw [mul_comm]; exact (pm hz h2).trans (by
      norm_num)
    have hz3 : |c3 * z ^ 2| ≤ 1 / 16 * (1 / 4095 * (1 / 4095)) := by
      rw [sq]; exact pm h3 hzz'
    have hz4 : |c4 * z ^ 3| ≤ 1 / 64 * (1 / 4095 * (1 / 4095) * (1 / 4095)) := by
      rw [pow_succ, sq]; exact pm h4 (pm hzz' hz)
    have := abs_add4 c1 (c2 * z) (c3 * z ^ 2) (c4 * z ^ 3)
    linarith only [this, h1, hz2, hz3, hz4]

set_option maxHeartbeats 1000000 in
/-- **The kernel's error in any mode**, on real numbers: `T` the exact table value, `zt` the exact
reduced argument, `Pex` the exact polynomial, `tz`, `w`, `fl` the roundings of `th·z`, `tz·P` and
`w + tl`. -/
theorem a2Main_real {th tl T z zt P Pex tz w fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (2 + th) / 2 ^ 52 + 1 / 2 ^ 98)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 96)
    (hz : |z| ≤ 1 / 4095) (hzz : |z - zt| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 199) (hzt : |zt| ≤ 1 / 4096)
    (hP : |P - Pex| ≤ 6932 / 10000 / 2 ^ 52 + 1 / 2 ^ 62) (hPa : |Pex| ≤ 6933 / 10000)
    (hE : |z * Pex - ((2 : ℝ) ^ z - 1)| ≤ 1 / 2 ^ 66)
    (etz : |tz - th * z| ≤ 1 / 4503599627370496 * |th * z| + 1 / 2 ^ 199)
    (ew : |w - tz * P| ≤ 1 / 4503599627370496 * |tz * P| + 1 / 2 ^ 199)
    (efl : |fl - (w + tl)| ≤ 1 / 4503599627370496 * |w + tl| + 1 / 2 ^ 199) :
    |th + fl - T * (2 : ℝ) ^ zt| ≤ 27 * th / 2 ^ 66 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hzth : |th * z| ≤ th * (1 / 4095) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hPb : |P| ≤ 6934 / 10000 := by have := abs_le_of_sub hP; linarith only [this, hPa]
  have hsm : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by linarith only [h1]
  -- tz
  have etz' : |tz - th * z| ≤ th * (1 / 4095) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzth (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [etz, this]
  have htz : |tz| ≤ th * (1 / 4094) := by
    have := abs_le_of_sub etz'; linarith only [this, hzth, hsm, h1]
  -- w
  have htzP : |tz * P| ≤ th * (1 / 4094) * (6934 / 10000) := pm htz hPb
  have ew' : |w - tz * P| ≤ th * (1 / 4094) * (6934 / 10000) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left htzP (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ew, this]
  have hw : |w| ≤ th * (1 / 5900) := by
    have := abs_le_of_sub ew'; linarith only [this, htzP, hsm, h1]
  -- fl
  have htl2 : |tl| ≤ th / 2 ^ 50 := by
    have : (2 + th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ th / 2 ^ 50 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [h1]
    linarith only [htl, this]
  have hwtl : |w + tl| ≤ th * (1 / 5900) + th / 2 ^ 50 := (abs_add_le _ _).trans (by
    linarith only [hw, htl2])
  have efl' : |fl - (w + tl)| ≤ (th * (1 / 5900) + th / 2 ^ 50) / 4503599627370496 +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hwtl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [efl, this]
  -- `2^z` against `2^zt`
  set Ez := (2 : ℝ) ^ zt - 1 with hEzd
  have hl := Real.log_two_lt_d9
  have hzl : |zt * Real.log 2| ≤ 1 / 4096 * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    exact mul_le_mul hzt (by norm_num at hl ⊢; linarith only [hl]) Mathri.Real.log2_pos.le
      (by norm_num)
  have h2zt : (2 : ℝ) ^ zt ≤ 1 + 1 / 2000 := by
    have hb := Real.abs_exp_sub_one_le (x := zt * Real.log 2) (hzl.trans (by norm_num))
    rw [Mathri.Real.two_rpow_eq]; have := (abs_le.1 hb).2; linarith only [this, hzl]
  have h2zt0 : 0 < (2 : ℝ) ^ zt := Real.rpow_pos_of_pos (by norm_num) _
  have hdz : |(2 : ℝ) ^ z - (2 : ℝ) ^ zt| ≤ (1 + 1 / 2000) * (6932 / 10000 * (1 / 2 ^ 64 +
      1 / 2 ^ 199) * (1 + 1 / 2 ^ 20)) := by
    have e : (2 : ℝ) ^ z - (2 : ℝ) ^ zt = (2 : ℝ) ^ zt * ((2 : ℝ) ^ (z - zt) - 1) := by
      rw [mul_sub, ← Mathri.Real.two_rpow_add]; ring_nf
    rw [e, abs_mul, abs_of_pos h2zt0]
    refine mul_le_mul h2zt ?_ (abs_nonneg _) (by norm_num)
    rw [Mathri.Real.two_rpow_eq]
    set d := (z - zt) * Real.log 2 with hdd
    have hda : |d| ≤ 6932 / 10000 * (1 / 2 ^ 64 + 1 / 2 ^ 199) := by
      rw [hdd, abs_mul, abs_of_pos Mathri.Real.log2_pos, mul_comm]
      exact mul_le_mul (by norm_num at hl ⊢; linarith only [hl]) hzz (abs_nonneg _) (by norm_num)
    have hd1 : |d| ≤ 1 := hda.trans (by norm_num)
    have h := Real.abs_exp_sub_one_sub_id_le hd1
    have hd2 : d ^ 2 ≤ |d| * (1 / 2 ^ 20) := by
      rw [sq, ← abs_mul_abs_self]
      exact mul_le_mul_of_nonneg_left (hda.trans (by norm_num)) (abs_nonneg _)
    have : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have e2 : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
      rw [e2]; exact (abs_add_le _ _).trans (by linarith only [h])
    have h3 := mul_le_mul_of_nonneg_right hda (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 20)
    linarith only [this, hd2, h3]
  have hEz : |Ez| ≤ 1 / 5898 := by
    have hzP : |z * Pex| ≤ 1 / 4095 * (6933 / 10000) := pm hz hPa
    have e : Ez = ((2 : ℝ) ^ zt - (2 : ℝ) ^ z) + ((2 : ℝ) ^ z - 1 - z * Pex) + z * Pex := by
      rw [hEzd]; ring
    rw [e]
    have a1 := abs_add_le (((2 : ℝ) ^ zt - (2 : ℝ) ^ z) + ((2 : ℝ) ^ z - 1 - z * Pex)) (z * Pex)
    have a2 := abs_add_le ((2 : ℝ) ^ zt - (2 : ℝ) ^ z) ((2 : ℝ) ^ z - 1 - z * Pex)
    have hdz' : |(2 : ℝ) ^ zt - (2 : ℝ) ^ z| ≤ (1 + 1 / 2000) * (6932 / 10000 * (1 / 2 ^ 64 +
        1 / 2 ^ 199) * (1 + 1 / 2 ^ 20)) := by rw [abs_sub_comm]; exact hdz
    have hE' : |(2 : ℝ) ^ z - 1 - z * Pex| ≤ 1 / 2 ^ 66 := by rw [abs_sub_comm]; exact hE
    linarith only [a1, a2, hdz', hE', hzP]
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 5000 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  -- the sum
  have X1 : |(tz - th * z) * P| ≤ (th * (1 / 4095) / 4503599627370496 + 1 / 2 ^ 199) *
      (6934 / 10000) := pm etz' hPb
  have X2 : |th * z * (P - Pex)| ≤ th * (1 / 4095) * (6932 / 10000 / 2 ^ 52 + 1 / 2 ^ 62) :=
    pm hzth hP
  have X3 : |th * (z * Pex - ((2 : ℝ) ^ z - 1))| ≤ th * (1 / 2 ^ 66) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have X3' : |th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)| ≤ th * ((1 + 1 / 2000) * (6932 / 10000 *
      (1 / 2 ^ 64 + 1 / 2 ^ 199) * (1 + 1 / 2 ^ 20))) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hdz hth0.le
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 96 * (1 + 1 / 5000) := pm hH hEz1
  have X5 : |tl * Ez| ≤ ((2 + th) / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 5898) := pm htl hEz
  have e : th + fl - T * (2 : ℝ) ^ zt = (fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt) + (th + tl - T) * (1 + Ez) - tl * Ez := by
    rw [hEzd]; ring
  have hsum : |th + fl - T * (2 : ℝ) ^ zt| ≤ |fl - (w + tl)| + |w - tz * P| +
      |(tz - th * z) * P| + |th * z * (P - Pex)| + |th * (z * Pex - ((2 : ℝ) ^ z - 1))| +
      |th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1))) (th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt))
    have a4 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex)) (th * (z * Pex - ((2 : ℝ) ^ z - 1)))
    have a5 := abs_add4 (fl - (w + tl)) (w - tz * P) ((tz - th * z) * P) (th * z * (P - Pex))
    linarith only [a1, a2, a3, a4, a5]
  have hsmall : (1 : ℝ) / 2 ^ 96 ≤ th * (1 / 2 ^ 96) := by linarith only [h1]
  constructor
  · linarith only [hsum, efl', ew', X1, X2, X3, X3', X4, X5, hsmall, hsm, h1]
  · have := abs_le_of_sub efl'
    linarith only [this, hwtl, h1, hsm]

end Mathri.Exp2
