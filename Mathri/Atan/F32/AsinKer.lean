/-
The binary32 `asin` and `acos` kernels (`Mathri.Atan.asinKerF`, `Mathri.Atan.acosKerF`): within
`atB` of `arcsin |x|` and of `arccos x`.
-/
module

public import Mathri.Atan.F32.AsinRed
import Mathri.Atan.F32.OutErr

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ofW wordOf)

/-- The core on `q`, against `arctan Q`, without an addition. -/
theorem out_K {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    {Q : ℝ} (h : QOk q Q) :
    Fin64 (atKF W q) ∧ |val (atKF W q) - Real.arctan Q| ≤ atB (Real.arctan Q) := by
  obtain ⟨hf, h0, h1, hη, hq, hQ0, -⟩ := h
  obtain ⟨kf, hK⟩ := atK_q hI hf h0 h1 hη
  refine ⟨kf, ?_⟩
  have hu := u_eq
  have hb := atK_rel hQ0 h0 hq (by rw [hu]; norm_num) (by rw [hu]; norm_num) hK
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  unfold atB
  rw [hu] at hb
  linarith only [hb, hA0]

/-- The bounds of `K` and of the constant, for the finiteness of the last addition. -/
private theorem out_bounds {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    {Q : ℝ} (h : QOk q Q) {C : Binary64} {c0 : ℝ} (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc1 : c0 ≤ Real.pi) :
    Fin64 (atKF W q) ∧ |val (atKF W q) - Real.arctan (val q)| ≤ 7 * u * Real.arctan (val q) ∧
      |val (atKF W q)| ≤ 2 ∧ |val C| ≤ 8 := by
  obtain ⟨hf, h0, h1, hη, -, -, -⟩ := h
  obtain ⟨kf, hK⟩ := atK_q hI hf h0 h1 hη
  have hA0 : 0 ≤ Real.arctan (val q) := Real.arctan_nonneg.2 h0
  have hA1 := Mathri.Real.arctan_le_pi_div_four h1
  have hp := Real.pi_le_four
  have hu := u_eq
  refine ⟨kf, hK, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (atKF W q)) (Real.arctan (val q))
    rw [abs_of_nonneg hA0] at this
    rw [hu] at hK
    linarith only [this, hK, hA0, hA1, hp]
  · have := abs_sub_abs_le_abs_sub (val C) c0
    have hc := abs_le.1 hC
    have hc0 : 0 ≤ c0 := by
      have := abs_nonneg (val C - c0)
      linarith only [this, hC]
    rw [abs_of_nonneg hc0] at this
    linarith only [this, hC, hc0, hc1, hp]

/-- **`C - K`**, with `c₀ ∈ [π/2, π]`. -/
theorem out_sub {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    {Q : ℝ} (h : QOk q Q) {C : Binary64} {c0 : ℝ} (hCf : Fin64 C)
    (hC : |val C - c0| ≤ c0 / 2 ^ 54) (hc0 : Real.pi / 2 ≤ c0) (hc1 : c0 ≤ Real.pi) :
    Fin64 (C - atKF W q) ∧
      |val (C - atKF W q) - (c0 - Real.arctan Q)| ≤ atB (c0 - Real.arctan Q) := by
  obtain ⟨kf, hK, hKb, hCb⟩ := out_bounds hI h hC hc1
  obtain ⟨-, h0, -, -, hq, hQ0, hQ1⟩ := h
  have hrf : Fin64 (C - atKF W q) := sub_fin hCf kf (by
    have := abs_sub (val C) (val (atKF W q))
    rw [big1023]; linarith only [this, hKb, hCb, show (10 : ℝ) ≤ 2 ^ 1023 by norm_num])
  refine ⟨hrf, ?_⟩
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hA1 := Mathri.Real.arctan_le_pi_div_four hQ1
  have hp := Real.pi_gt_three
  have hη := η_tiny
  have hu := u_eq
  have hb := at_out_real (F := c0 - Real.arctan Q) (r := val (C - atKF W q)) hQ0 h0 hq (by rw [hu]; norm_num)
    (by rw [hu]; norm_num) hK (Or.inr rfl) hC (by ring) (by linarith only [hA1, hc0])
    (by linarith only [hA1, hc0])
    (by linarith only [hA1, hc0, hp, hη, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 by norm_num])
    (by rw [show val C + -1 * val (atKF W q) = val C - val (atKF W q) by ring, sub_val hrf];
        exact roundAt_err _)
  unfold atB
  rw [hu] at hb
  linarith only [hb, hA1, hc0, hp]

/-- **`C + K`**, with `c₀ ∈ [π/2, π]`. -/
theorem out_add {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    {Q : ℝ} (h : QOk q Q) {C : Binary64} {c0 : ℝ} (hCf : Fin64 C)
    (hC : |val C - c0| ≤ c0 / 2 ^ 54) (hc0 : Real.pi / 2 ≤ c0) (hc1 : c0 ≤ Real.pi) :
    Fin64 (C + atKF W q) ∧
      |val (C + atKF W q) - (c0 + Real.arctan Q)| ≤ atB (c0 + Real.arctan Q) := by
  obtain ⟨kf, hK, hKb, hCb⟩ := out_bounds hI h hC hc1
  obtain ⟨-, h0, -, -, hq, hQ0, hQ1⟩ := h
  have hrf : Fin64 (C + atKF W q) := add_fin hCf kf (by
    have := abs_add_le (val C) (val (atKF W q))
    rw [big1023]; linarith only [this, hKb, hCb, show (10 : ℝ) ≤ 2 ^ 1023 by norm_num])
  refine ⟨hrf, ?_⟩
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hp := Real.pi_gt_three
  have hη := η_tiny
  have hu := u_eq
  have hb := at_out_real (F := c0 + Real.arctan Q) (r := val (C + atKF W q)) hQ0 h0 hq (by rw [hu]; norm_num)
    (by rw [hu]; norm_num) hK (Or.inl rfl) hC (by ring) (by linarith only [hA0, hc0, hp])
    (by linarith only [hA0, hc0, hp])
    (by linarith only [hA0, hc0, hp, hη, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 by norm_num])
    (by rw [show val C + 1 * val (atKF W q) = val C + val (atKF W q) by ring, add_val hrf];
        exact roundAt_err _)
  unfold atB
  rw [hu] at hb
  linarith only [hb, hA0, hc0, hp]

/-- `a = |x|` and its binary32 grid. -/
theorem abs_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (ofW (wordOf x &&& 0x7fffffff#32)) ∧
      val (ofW (wordOf x &&& 0x7fffffff#32)) = |F32.val x| ∧
      F32.OnGrid (val (ofW (wordOf x &&& 0x7fffffff#32))) := by
  obtain ⟨haf, hav⟩ := ofW_spec hx
  refine ⟨haf, hav, ?_⟩
  rw [hav, ← F32.val_abs hx]; exact F32.onGrid_val (F32.abs_fin hx)

/-- **The `asin` kernel.** -/
theorem asinKer_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    Fin64 (asinKerF W (wordOf x &&& 0x7fffffff#32)) ∧
      |val (asinKerF W (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        atB (Real.arcsin (|F32.val x|)) := by
  obtain ⟨haf, hav, hg⟩ := abs_spec hx
  have hp := Real.pi_gt_three
  unfold asinKerF; dsimp only
  split_ifs with ht
  · have hlo := thr_lo hx ht
    have hQ := small_q haf hg (hav ▸ abs_nonneg _) (hav ▸ hlo)
    rw [hav] at hQ
    rw [Mathri.Real.arcsin_eq_atan_div (abs_nonneg _) (by linarith only [hlo])]
    exact out_K hI hQ
  · have hhi := thr_hi hx ht
    have hQ := large_q haf hg (hav ▸ hhi) (hav ▸ h1)
    rw [hav] at hQ
    rw [Mathri.Real.arcsin_eq_pi_div_two_sub (by linarith only [hhi])]
    exact out_sub hI hQ wPI2_spec.1 wPI2_spec.2 le_rfl (by linarith only [hp])

/-- **The `acos` kernel.** -/
theorem acosKer_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    Fin64 (acosKerF W (wordOf x)) ∧
      |val (acosKerF W (wordOf x)) - Real.arccos (F32.val x)| ≤ atB (Real.arccos (F32.val x)) := by
  obtain ⟨haf, hav, hg⟩ := abs_spec hx
  have hp := Real.pi_gt_three
  unfold acosKerF; dsimp only
  split_ifs with ht hs hs
  · have hlo := thr_lo hx ht
    have hQ := small_q haf hg (hav ▸ abs_nonneg _) (hav ▸ hlo)
    rw [hav] at hQ
    rw [← abs_of_nonneg (sign_nonneg hs),
      Mathri.Real.arccos_eq_pi_div_two_sub (abs_nonneg _) (by linarith only [hlo])]
    exact out_sub hI hQ wPI2_spec.1 wPI2_spec.2 le_rfl (by linarith only [hp])
  · have hlo := thr_lo hx ht
    have hQ := small_q haf hg (hav ▸ abs_nonneg _) (hav ▸ hlo)
    rw [hav] at hQ
    have e : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (sign_nonpos hs), neg_neg]
    rw [e, Real.arccos_neg,
      Mathri.Real.arccos_eq_pi_div_two_sub (abs_nonneg _) (by linarith only [hlo]),
      show Real.pi - (Real.pi / 2 - Real.arctan (|F32.val x| / √(1 - |F32.val x| ^ 2))) =
        Real.pi / 2 + Real.arctan (|F32.val x| / √(1 - |F32.val x| ^ 2)) by ring]
    exact out_add hI hQ wPI2_spec.1 wPI2_spec.2 le_rfl (by linarith only [hp])
  · have hhi := thr_hi hx ht
    have hQ := large_q haf hg (hav ▸ hhi) (hav ▸ h1)
    rw [hav] at hQ
    rw [← abs_of_nonneg (sign_nonneg hs),
      Mathri.Real.arccos_eq_atan_div (by linarith only [hhi])]
    exact out_K hI hQ
  · have hhi := thr_hi hx ht
    have hQ := large_q haf hg (hav ▸ hhi) (hav ▸ h1)
    rw [hav] at hQ
    have e : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (sign_nonpos hs), neg_neg]
    rw [e, Real.arccos_neg, Mathri.Real.arccos_eq_atan_div (by linarith only [hhi])]
    have hc := wPI_spec.2
    exact out_sub hI hQ wPI_spec.1 hc (by linarith only [hp]) le_rfl

end Mathri.Atan
