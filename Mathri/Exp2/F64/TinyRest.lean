/-
What `exp2_cr` and `exp2_in` run outside their fast path (`Mathri.Exp2.tinyCR`, `tinyIn`) keeps the
promise of the program `slow` they call.
-/
module

public import Mathri.Exp2.F64.Rest
public import Mathri.Exp2.Spec
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word below which `x` is tiny. -/
def wTiny2 : BitVec 64 := 0x3c90000000000000#64

/-- An input that is not tiny: a non-finite one, or `|x| ≥ 2^-54`. -/
private theorem not_tiny {x : Binary64} (h : Fin64 x → 1 / 2 ^ 54 ≤ |val x|) : ¬ tinyT wTiny2 x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_54 ht
  exact absurd (h hf) (not_le.2 hl)

/-- `|x·log 2| < 2^-54`. -/
private theorem mulL {X : ℝ} (h : |X| < 1 / 2 ^ 54) : |X * Real.log 2| < 1 / 2 ^ 54 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [abs_mul, abs_of_pos (by linarith only [h1] : 0 < Real.log 2)]
  nlinarith only [h, h1, h2, abs_nonneg X]

theorem tinyCR_spec {slow : Fn1D} (hS : Exp2Spec64CR slow.run) (nm : String) :
    Exp2Spec64CR (tinyCR wTiny2 slow nm).run := by
  obtain ⟨hcr, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 1 / 2 ^ 54 ≤ |val x|) → (tinyCR wTiny2 slow nm).run x = slow.run x :=
    fun x h => by rw [tinyCR_run, ite_eq_right (not_tiny h)]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyCR_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_54 ht
      rw [Mathri.Real.two_rpow_eq]; exact tinyCR_exp (mulL hl)
    · exact hcr x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inl (by norm_num at h ⊢; linarith only [h])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by norm_num at h ⊢; linarith only [h])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (nan_not_fin hx))]; exact hnan x hx
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hninf

/-- The word below which `x` is tiny for `in`: `23/16·2^-53`, under `2^-53/log 2`. -/
def wTinyI2 : BitVec 64 := 0x3ca7000000000000#64

private theorem wordAbs_in : wordAbs (0x3ca7000000000000#64).toNat = 23 / 16 / 2 ^ 53 := by
  change wordAbs 0x3ca7000000000000 = _
  unfold wordAbs; norm_num

/-- An input that is not tiny for `in`. -/
private theorem not_tinyI {x : Binary64} (h : Fin64 x → 23 / 16 / 2 ^ 53 ≤ |val x|) : ¬ tinyT wTinyI2 x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
  exact absurd (h hf) (not_le.2 hl)

private theorem mulLI {X : ℝ} (h : |X| < 23 / 16 / 2 ^ 53) : |X * Real.log 2| < 1 / 2 ^ 53 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [abs_mul, abs_of_pos (by linarith only [h1] : 0 < Real.log 2)]
  have := mul_le_mul h.le h2.le (by linarith only [h1]) (by norm_num)
  norm_num at this ⊢; linarith only [this]

theorem tinyIn_spec {slow : Fn1DI} (hS : Exp2Spec64In slow.run) (nm : String) :
    Exp2Spec64In (tinyIn wTinyI2 slow nm).run := by
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → (tinyIn wTinyI2 slow nm).run x = slow.run x :=
    fun x h => by rw [tinyIn_run, ite_eq_right (not_tinyI fun hf => absurd hf h)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyIn_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
      rw [Mathri.Real.two_rpow_eq]
      exact tinyEnds_exp hx Mathri.Real.log2_pos (mulLI hl)
    · exact hin x hx
  · rw [hslow x (nan_not_fin hx)]; exact hnan x hx
  · rw [hslow _ (by decide)]; exact hinf
  · rw [hslow _ (by decide)]; exact hninf

end Mathri.Exp2
