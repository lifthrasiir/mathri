/-
What `exp10_cr` and `exp10_in` run outside their fast path (`Mathri.Exp2.tinyCR`, `tinyIn`) keeps the
promise of the program `slow` they call.
-/
module

public import Mathri.Exp2.F64.Rest
public import Mathri.Exp10.Spec
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word below which `x` is tiny. -/
def wTiny10 : BitVec 64 := 0x3c70000000000000#64

/-- An input that is not tiny: a non-finite one, or `|x| ≥ 2^-56`. -/
private theorem not_tiny {x : Binary64} (h : Fin64 x → 1 / 2 ^ 56 ≤ |val x|) : ¬ tinyT wTiny10 x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_56 ht
  exact absurd (h hf) (not_le.2 hl)

/-- `10^x` and `|x·log 10| < 2^-54`. -/
private theorem mulL {X : ℝ} (h : |X| < 1 / 2 ^ 56) :
    (10 : ℝ) ^ X = Real.exp (X * Real.log 10) ∧ |X * Real.log 10| < 1 / 2 ^ 54 := by
  refine ⟨by rw [Real.rpow_def_of_pos (by norm_num), mul_comm], ?_⟩
  have h2 : Real.log 10 ≤ 3 := by
    have := ln10_mem.2; unfold ln10Hi at this; push_cast at this; norm_num at this ⊢; linarith only [this]
  rw [abs_mul, abs_of_pos log10_pos]
  nlinarith only [h, h2, abs_nonneg X, log10_pos]

theorem tinyCR_spec {slow : Fn1D} (hS : Exp10Spec64CR slow.run) (nm : String) :
    Exp10Spec64CR (tinyCR wTiny10 slow nm).run := by
  obtain ⟨hcr, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 1 / 2 ^ 56 ≤ |val x|) → (tinyCR wTiny10 slow nm).run x = slow.run x :=
    fun x h => by rw [tinyCR_run, ite_eq_right (not_tiny h)]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyCR_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_56 ht
      rw [(mulL hl).1]; exact tinyCR_exp (mulL hl).2
    · exact hcr x hx h
  · refine (hslow x (fun _ => le_abs.2 (.inl ?_))).trans (hhi x hx h)
    have := le_mul_log10_iff.1 h
    obtain ⟨-, hA⟩ := log2_10_mem
    have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
    by_contra hc
    push Not at hc
    norm_num at hc
    nlinarith only [this, hc, hA, hA0]
  · refine (hslow x (fun _ => le_abs.2 (.inr ?_))).trans (hlo x hx h)
    have := mul_log10_le_iff.1 h
    obtain ⟨-, hA⟩ := log2_10_mem
    have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
    by_contra hc
    push Not at hc
    norm_num at hc
    nlinarith only [this, hc, hA, hA0]
  · rw [hslow x (fun hf => absurd hf (nan_not_fin hx))]; exact hnan x hx
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow _ (fun hf => absurd hf (by decide))]; exact hninf

/-- The word below which `x` is tiny for `in`: `111/64·2^-55`, under `2^-53/log 10`. -/
def wTinyI10 : BitVec 64 := 0x3c8bc00000000000#64

private theorem wordAbs_in : wordAbs (0x3c8bc00000000000#64).toNat = 111 / 64 / 2 ^ 55 := by
  change wordAbs 0x3c8bc00000000000 = _
  unfold wordAbs; norm_num

/-- An input that is not tiny for `in`. -/
private theorem not_tinyI {x : Binary64} (h : Fin64 x → 111 / 64 / 2 ^ 55 ≤ |val x|) : ¬ tinyT wTinyI10 x := fun ht => by
  obtain ⟨hf, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
  exact absurd (h hf) (not_le.2 hl)

private theorem mulLI {X : ℝ} (h : |X| < 111 / 64 / 2 ^ 55) : |X * Real.log 10| < 1 / 2 ^ 53 := by
  have h2 : Real.log 10 ≤ 23026 / 10000 := by
    have := ln10_mem.2; unfold ln10Hi at this; push_cast at this; norm_num at this ⊢; linarith only [this]
  rw [abs_mul, abs_of_pos log10_pos]
  have := mul_le_mul h.le h2 log10_pos.le (by norm_num)
  norm_num at this ⊢; linarith only [this]

theorem tinyIn_spec {slow : Fn1DI} (hS : Exp10Spec64In slow.run) (nm : String) :
    Exp10Spec64In (tinyIn wTinyI10 slow nm).run := by
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → (tinyIn wTinyI10 slow nm).run x = slow.run x :=
    fun x h => by rw [tinyIn_run, ite_eq_right (not_tinyI fun hf => absurd hf h)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [tinyIn_run]
    split_ifs with ht
    · obtain ⟨-, hl⟩ := tinyT_lt (by decide) (by decide) wordAbs_in ht
      rw [show (10 : ℝ) ^ val x = Real.exp (val x * Real.log 10) by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]]
      exact tinyEnds_exp hx log10_pos (mulLI hl)
    · exact hin x hx
  · rw [hslow x (nan_not_fin hx)]; exact hnan x hx
  · rw [hslow _ (by decide)]; exact hinf
  · rw [hslow _ (by decide)]; exact hninf

end Mathri.Exp10
