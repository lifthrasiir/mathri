/-
What the word programs of the binary64 `atan`/`asin`/`acos` accurate path need of the word `w`
holds on their domains, for data that passes `ArcAccInst`: `ArcPreAtan` for `2^-27 ≤ |x| < 2^54`,
`ArcPreAsin` for `2^-26 ≤ |x| < 1`, `ArcPreAcos` for `2^-55 ≤ |x| < 1`. The value `V` that
`arcOut` rounds is within `2^-130·f·F` of `f·F`, `f ∈ [2^-50, 3.9]` (`arc_comb_id`, `arc_comb_sub`,
`arc_comb_add`), hence in `[2^134, 2^192)`; the arguments of `θ` come from the bounds on `S`
(`arc_sqrt_rel`, `arc_sq_lo`, `arc_sq_hi`). No axiom of the table-maker's dilemma is used.
-/
module

public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Atan.F64.CR.AccSpecSin
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.CR.AccSpecSq
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The range of `V` -/

private theorem arc_vrange {V : ℕ} {f : ℝ} (hf0 : 1 / 2 ^ 50 ≤ f) (hf1 : f ≤ 39 / 10)
    (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130) : 2 ^ 134 ≤ V ∧ V < 2 ^ 192 := by
  have hV' := abs_le.1 hV
  constructor
  · have : (2 : ℝ) ^ 134 ≤ V := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  · have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this

theorem arc_v_id {θ : ℕ} {φ : ℝ} (hφ0 : 1 / 2 ^ 28 ≤ φ) (hφ1 : φ ≤ π / 4)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) : 2 ^ 134 ≤ θ ∧ θ < 2 ^ 192 := by
  have hpi := pi_lt_d2
  exact arc_vrange (le_trans (by norm_num) hφ0) (by linarith only [hφ1, hpi]) (arc_comb_id hφ0 hθ)

theorem arc_v_sub {θ P : ℕ} {φ c : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c) (hc1 : c ≤ π)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |(P : ℝ) - c * 2 ^ 190| ≤ 2) :
    2 ^ 134 ≤ P - θ ∧ P - θ < 2 ^ 192 := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  obtain ⟨hle, hV⟩ := arc_comb_sub hφ1 hc0 hθ hP
  have hle' : θ ≤ P := by exact_mod_cast hle
  rw [← Nat.cast_sub hle'] at hV
  exact arc_vrange (by linarith only [hφ1, hc0, hpi3]) (by linarith only [hc1, hφ0, hpi]) hV

theorem arc_v_add {θ P : ℕ} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 4)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - π / 2 * 2 ^ 190| ≤ 2) : 2 ^ 134 ≤ P + θ ∧ P + θ < 2 ^ 192 := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  have hV := arc_comb_add hφ0 le_rfl hθ hP
  rw [← Nat.cast_add] at hV
  exact arc_vrange (by linarith only [hφ0, hpi3]) (by linarith only [hφ1, hpi]) hV

theorem arc_pi' {D : ArcAccData} (hD : ArcAccInst D) :
    |(D.PI2 : ℝ) - π / 2 * 2 ^ 190| ≤ 2 ∧ |((2 * D.PI2 : ℕ) : ℝ) - π * 2 ^ 190| ≤ 2 := by
  have h := abs_le.1 hD.pi
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h.1, h.2]

/-! ## `atan` -/

/-- **`ArcPreAtan` on the domain of `atan`'s accurate path.** -/
theorem arcPreAtan_of {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    ArcPreAtan D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨-, hE1, -, hM, hA, -⟩ := arc_word hx (le_trans (by norm_num) hlo)
  obtain ⟨hw1, hw2⟩ := arc_word_one hx
  have hapos : 0 < |val x| := lt_of_lt_of_le (by norm_num) hlo
  unfold ArcPreAtan atanV
  split_ifs with h
  · have ha1 := hw1 h
    have hA0 : 0 < arcA (ExecFloat.Binary.toNatBits x) := by
      have : (0 : ℝ) < arcA (ExecFloat.Binary.toNatBits x) := by rw [hA]; positivity
      exact_mod_cast this
    have hAF : arcA (ExecFloat.Binary.toNatBits x) ≤ aF := by
      have : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) ≤ 2 ^ 190 := by
        rw [hA]; exact mul_le_of_le_one_left (by positivity) ha1
      unfold aF; exact_mod_cast this
    have ht : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) / (aF : ℕ) = |val x| := by
      rw [hA]; push_cast; field_simp
    have hθ := arc_theta_gen hD le_rfl (by unfold aF; norm_num) hA0 hAF ht hapos ha1
      (by rw [sub_self, abs_zero]; positivity)
    exact arc_v_id (arc_atan_lb hlo) (Mathri.Real.arctan_le_pi_div_four ha1) (by linarith only [hθ])
  · have ha1 := hw2 h
    obtain ⟨hX, hX2, hY, hYX, ht⟩ := arc_word_big hE1 hM ha1 hhi
    have hi0 : 0 < |val x|⁻¹ := inv_pos.2 hapos
    have hi1 : |val x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
    have hθ := arc_theta_gen hD hX hX2 hY hYX ht hi0 hi1 (by rw [sub_self, abs_zero]; positivity)
    exact arc_v_sub (arctan_nonneg.2 hi0.le) (Mathri.Real.arctan_le_pi_div_four hi1) le_rfl
      (by linarith only [pi_pos]) (by linarith only [hθ]) (arc_pi' hD).1

/-! ## The arguments of `θ` in `asin` and `acos` -/

/-- `A ≤ F - 2^137`, and the arguments of `θ` on each side of `RN(1/√2)`. -/
private theorem arc_sin_args {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} {a : ℝ} (hA : (A : ℝ) = a * 2 ^ 190)
    (ha0 : 1 / 2 ^ 55 ≤ a) (ha1 : a ≤ 1 - 1 / 2 ^ 53) :
    A + 2 ^ 137 ≤ aF ∧
      (a ≤ 1592262918131443 / 2 ^ 51 →
        aF ≤ 2 * arcSqrt D A ∧ 2 * arcSqrt D A < 2 * aF ∧ 2 * A ≤ 2 * arcSqrt D A) ∧
      (6369051672525773 / 2 ^ 53 ≤ a → aF ≤ 2 * A ∧ 2 * A < 2 * aF ∧ 2 * arcSqrt D A ≤ 2 * A) := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hs := arc_sqrt_rel hD hA hapos ha1
  set S := arcSqrt D A
  have hS : (S : ℝ) / 2 ^ 190 * 2 ^ 190 = S := by field_simp
  refine ⟨?_, fun hlo => ?_, fun hhi => ?_⟩
  · have : (A : ℝ) + 2 ^ 137 ≤ 2 ^ 190 := by
      rw [hA]
      have : a * 2 ^ 190 ≤ (1 - 1 / 2 ^ 53) * 2 ^ 190 := mul_le_mul_of_nonneg_right ha1 (by positivity)
      linarith only [this]
    unfold aF; exact_mod_cast this
  · obtain ⟨h1, h2, h3, -, -, -⟩ := arc_sq_lo ha0 hlo rfl hs
    refine ⟨?_, ?_, ?_⟩
    · have : (2 : ℝ) ^ 190 ≤ 2 * S := by linarith only [hS, h1]
      unfold aF; exact_mod_cast this
    · have h2' : (S : ℝ) / 2 ^ 190 * 2 ^ 190 < 1 * 2 ^ 190 := mul_lt_mul_of_pos_right h2 (by positivity)
      have : (2 : ℝ) * S < 2 * 2 ^ 190 := by linarith only [hS, h2']
      unfold aF; exact_mod_cast this
    · have h3' : a * 2 ^ 190 ≤ (S : ℝ) / 2 ^ 190 * 2 ^ 190 := mul_le_mul_of_nonneg_right h3 (by positivity)
      have : (A : ℝ) ≤ S := by rw [hA]; linarith only [hS, h3']
      have : A ≤ S := by exact_mod_cast this
      omega
  · obtain ⟨-, h2, -, -, -⟩ := arc_sq_hi hhi ha1 rfl hs
    refine ⟨?_, ?_, ?_⟩
    · have : (2 : ℝ) ^ 190 ≤ 2 * A := by rw [hA]; linarith only [hhi]
      unfold aF; exact_mod_cast this
    · have : (2 : ℝ) * A < 2 * 2 ^ 190 := by rw [hA]; linarith only [ha1]
      unfold aF; exact_mod_cast this
    · have h2' : (S : ℝ) / 2 ^ 190 * 2 ^ 190 ≤ a * 2 ^ 190 := mul_le_mul_of_nonneg_right h2 (by positivity)
      have : (S : ℝ) ≤ A := by rw [hA]; linarith only [hS, h2']
      have : S ≤ A := by exact_mod_cast this
      omega

/-- `ArcPreSin` for `2^-55 ≤ |x| < 1`. -/
theorem arcPreSin_of {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) : ArcPreSin D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨hn, -, -, -, hA, -⟩ := arc_word hx hlo
  have ha1 := arc_word_lt1 hx hhi hn
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  obtain ⟨h0, hl, hh⟩ := arc_sin_args hD hA hlo ha1
  refine ⟨h0, ?_⟩
  unfold arcSinXY
  split_ifs with h
  · exact hl (hw1 h)
  · exact hh (hw2 h)

end Mathri.Atan
