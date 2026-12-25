/-
What `exp_cr` and `exp_in` run outside their fast path (`Mathri.Exp2.tinyCR`, `tinyIn`) keeps the
promise of the program `slow` they call.
-/
module

public import Mathri.Exp2.F64.Rest
public import Mathri.Exp.Spec
import Mathri.F64.Err
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word below which `x` is tiny. -/
def wTinyE : BitVec 64 := 0x3c90000000000000#64

/-- An input that is not tiny: a non-finite one, or `|x| ≥ 2^-54`. -/
private theorem not_tiny {x : Binary64} (h : Fin64 x → 1 / 2 ^ 54 ≤ |val x|) : ¬ tinyT wTinyE x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_54 ht
  exact absurd (h hf) (not_le.2 hl)

theorem tinyCR_spec {slow : Fn1D} (hS : ExpSpec64CR slow.run) (nm : String) :
    ExpSpec64CR (tinyCR wTinyE slow nm).run := by
  obtain ⟨hcr, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 1 / 2 ^ 54 ≤ |val x|) → (tinyCR wTinyE slow nm).run x = slow.run x :=
    fun x h => by rw [tinyCR_run, ite_eq_right (not_tiny h)]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyCR_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_54 ht
      exact tinyCR_exp hl
    · exact hcr x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inl (by have := Real.log_two_gt_d9; norm_num at h ⊢; linarith only [h, this])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by have := Real.log_two_gt_d9; norm_num at h ⊢; linarith only [h, this])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (nan_not_fin hx))]; exact hnan x hx
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hninf

/-- The word below which `x` is tiny for `in`: `2^-53`. -/
def wTinyIE : BitVec 64 := 0x3ca0000000000000#64

private theorem wordAbs_in : wordAbs (0x3ca0000000000000#64).toNat = 1 / 2 ^ 53 := by
  change wordAbs 0x3ca0000000000000 = _
  unfold wordAbs; norm_num

/-- An input that is not tiny for `in`. -/
private theorem not_tinyI {x : Binary64} (h : Fin64 x → 1 / 2 ^ 53 ≤ |val x|) : ¬ tinyT wTinyIE x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
  exact absurd (h hf) (not_le.2 hl)

theorem tinyIn_spec {slow : Fn1DI} (hS : ExpSpec64In slow.run) (nm : String) :
    ExpSpec64In (tinyIn wTinyIE slow nm).run := by
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → (tinyIn wTinyIE slow nm).run x = slow.run x :=
    fun x h => by rw [tinyIn_run, ite_eq_right (not_tinyI fun hf => absurd hf h)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyIn_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
      have := tinyEnds_exp hx one_pos (by rwa [mul_one])
      rwa [mul_one] at this
    · exact hin x hx
  · rw [hslow x (nan_not_fin hx)]; exact hnan x hx
  · rw [hslow _ (by decide)]; exact hinf
  · rw [hslow _ (by decide)]; exact hninf

end Mathri.Exp
