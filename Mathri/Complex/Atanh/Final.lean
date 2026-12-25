/-
The two parts of `atanh (x + iy)` in binary64 before the rounding to the target format: the terms of
`Mathri.Complex.Atanh.Core` with their scale (`±1/4` on the logarithm, `1/2` on the angle) and sign,
against the parts of `atanhC`.
-/
module

public import Mathri.Complex.Atanh.Core
public import Mathri.Complex.Atanh.Real
public import Mathri.Log1p.Spec
public import Mathri.Atan2.Spec
import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Complex.Atanh

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

private theorem val_lt {y : Binary64} (hy : Fin64 y) : |val y| < 2 ^ (1024 : ℤ) :=
  (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ hy).trans_lt
    (lt_of_eq_of_lt F64.posMax_eq (by
      rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (971 : ℤ) * 2 ^ (53 : ℤ) by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)))

/-- A product with a constant of at most `1/2`: one more unit of `2^-53`, one more least subnormal. -/
theorem scale_ok {P c : Binary64} {L k j : ℝ} (hc : Fin64 c) (hcb : |val c| ≤ 1 / 2)
    (hk : k ≤ 1 / 100) (hj : 0 ≤ j)
    (hP : Fin64 P ∧ |val P - L| ≤ k * |L| + j * 2 ^ (-1074 : ℤ)) :
    Fin64 (P * c) ∧ |val (P * c) - L * val c| ≤
      (k + 101 / 100 * 2 ^ (-53 : ℤ)) * |L * val c| + (1 + j) * 2 ^ (-1074 : ℤ) := by
  have hb : |val P * val c| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul (val_lt hP.1).le hcb (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hf := F64.mul_fin hP.1 hc hb
  have h := rn_abs_err ⟨hf, F64.mul_val hf⟩
  refine ⟨hf, ?_⟩
  have h1 : |val P * val c - L * val c| ≤ k * |L * val c| + 1 / 2 * (j * 2 ^ (-1074 : ℤ)) := by
    rw [← sub_mul, abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_right hP.2 (abs_nonneg (val c))
    have a2 := mul_le_mul_of_nonneg_left hcb
      (show 0 ≤ j * (2 : ℝ) ^ (-1074 : ℤ) by positivity)
    linarith only [a1, a2]
  have h2 : |val P * val c| ≤ |val P * val c - L * val c| + |L * val c| := by
    have := abs_add_le (val P * val c - L * val c) (L * val c)
    rwa [sub_add_cancel] at this
  have h3 := abs_add_le (val (P * c) - val P * val c) (val P * val c - L * val c)
  rw [sub_add_sub_cancel] at h3
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 := by norm_num
  have hu0 : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  have he : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-53 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  have hv := abs_nonneg (L * val c)
  generalize |L * val c| = v at *
  have hje := mul_nonneg hj he.le
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h1 v)) hu0.le
  have h5 := mul_le_mul_of_nonneg_right hk (mul_nonneg hu0.le hv)
  have h6 := mul_le_mul_of_nonneg_right hu hje
  linarith only [h, h1, h3, h4, h5, h6, hje]

/-- `reF` times `±1/4`. -/
theorem reW_ok {l : Binary64 → Binary64} (hl : Log1p.Log1pSpec64CR l) {a y c : Binary64}
    (h : Dom a y) (hc : Fin64 c) {x : ℝ} (hx : |x| = val a)
    (hv : val c = (if x < 0 then -1 else 1) / 4) :
    Fin64 (reF l a y * c) ∧ |val (reF l a y * c) - (atanhC ⟨x, val y⟩).re| ≤
      78 / 10 * 2 ^ (-53 : ℤ) * |(atanhC ⟨x, val y⟩).re| + 4 * 2 ^ (-1074 : ℤ) := by
  have hne : ¬ (|x| = 1 ∧ val y = 0) := by
    rintro ⟨h1, h2⟩
    rcases h.gap with g | g
    · exact g (hx ▸ h1)
    · rw [h2, abs_zero] at g; exact absurd g (not_le.2 (by positivity))
  have hr := re_ok hl h
  have hq := qA_nonneg x (val y)
  have hL : 0 ≤ Real.log (1 + 4 * val a / ((1 - val a) ^ 2 + val y ^ 2)) := by
    rw [qA, hx] at hq; exact Real.log_nonneg (by linarith only [hq])
  have hcb : |val c| ≤ 1 / 2 := by rw [hv]; split_ifs <;> norm_num
  have h1 := scale_ok hc hcb (k := 67 / 10 * 2 ^ (-53 : ℤ)) (j := 3) (by norm_num) (by norm_num)
    ⟨hr.1, by rw [abs_of_nonneg hL]; exact hr.2⟩
  have e : (atanhC ⟨x, val y⟩).re =
      Real.log (1 + 4 * val a / ((1 - val a) ^ 2 + val y ^ 2)) * val c := by
    rw [atanhC_re hne, reA, qA, hx, hv]; ring
  rw [e]
  refine ⟨h1.1, h1.2.trans ?_⟩
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (le_of_eq (by norm_num))
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem half_spec : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- Half of `angF`. -/
theorem imW_ok {t : Binary64 → Binary64 → Binary64} (ht : Atan2.Atan2Spec64CR t) {a y : Binary64}
    (h : Dom a y) (h0 : val y ≠ 0) {x : ℝ} (hx : |x| = val a) :
    Fin64 (angF t a y * d64 0x3fe0000000000000) ∧
      |val (angF t a y * d64 0x3fe0000000000000) - (atanhC ⟨x, val y⟩).im| ≤
      66 / 10 * 2 ^ (-53 : ℤ) * |(atanhC ⟨x, val y⟩).im| + 2 * 2 ^ (-1074 : ℤ) := by
  have hr := ang_ok ht h h0
  set A := ang ((1 - val a) * (1 + val a) - val y ^ 2) (2 * |val y|) with hA
  have hA0 : 0 < A := ang_pos _ _
  have habs : |(if val y < 0 then (-1 : ℝ) else 1) * A| = A := by
    split_ifs
    · rw [neg_one_mul, abs_neg, abs_of_pos hA0]
    · rw [one_mul, abs_of_pos hA0]
  have h1 := scale_ok half_spec.1 (by rw [half_spec.2]; norm_num)
    (L := (if val y < 0 then -1 else 1) * A) (k := 55 / 10 * 2 ^ (-53 : ℤ)) (j := 1)
    (by norm_num) (by norm_num) ⟨hr.1, by rw [habs, one_mul]; exact hr.2⟩
  have e : (atanhC ⟨x, val y⟩).im =
      (if val y < 0 then -1 else 1) * A * val (d64 0x3fe0000000000000) := by
    rw [half_spec.2, hA]
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [atanhC_im_neg hn, hx, ite_eq_left hn, abs_of_neg hn]; ring
    · rw [atanhC_im hp, hx, ite_eq_right (not_lt.2 hp.le), abs_of_pos hp]; ring
  rw [e]
  refine ⟨h1.1, h1.2.trans ?_⟩
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (le_of_eq (by norm_num))
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Mathri.Complex.Atanh
