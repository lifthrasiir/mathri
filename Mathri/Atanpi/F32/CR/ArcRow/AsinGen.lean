/-
`mathri_asinpif_cr` (docs/asinpif.md, "Rows"): in round-to-nearest one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), and the program of
`Mathri.Atanpi.F32.CR.AsinGen` elsewhere and in the other rounding modes, called as
a cold function. Correctly rounded in every rounding mode under `Mathri.TMD.asinpif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.ArcRow.Rows
public import Mathri.Atanpi.F32.CR.AsinGen

@[expose] public section

namespace Mathri.Atanpi.F32.CR.ArcRow.AsinGen

open Mathri.IR Mathri.Atanpi Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_asinpif_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_asinpif_cr" "asinpif_cr_slow"
    (ir Data.T none (CR.AsinGen.fn.cold "asinpif_cr_slow" (v# 1))) CR.AsinGen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T none CR.AsinGen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ _ (fun _ _ => rfl) x

private theorem fast {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound .nearest (asinpiR (F32.val x)) (model Data.T none CR.AsinGen.fn.run x) := by
  have F := fast_range h
  unfold asinpiR
  have := asin_isRound φ_ok (by positivity) (by decide) rows CR.AsinGen.fn.run F.1 h.1 h.2 near_asin ?_
  · rwa [one_div_mul_eq_div] at this
  · obtain ⟨f, v, b⟩ := abs32_word h.1 h.2
    obtain ⟨-, -, -, -, -, A, A1⟩ := arg_spec h.1 h.2
    have := Mathri.TMD.asinpif_cell _ f (by rw [v]; exact lt_of_lt_of_le (by norm_num) A) (by rw [v]; exact lt_of_le_of_lt A1 (by norm_num))
    rw [b] at this
    unfold Mathri.TMD.asinpifCellB at this
    rw [v] at this
    unfold AxCell
    simp only [one_div_mul_eq_div] at this ⊢
    exact this

/-- **`mathri_asinpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinpif_cell`. -/
theorem spec (m : Mode) : AsinpiSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T none CR.AsinGen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have hs := CR.AsinGen.spec .nearest
    rw [show CR.AsinGen.fn.runM .nearest = CR.AsinGen.fn.run from funext CR.AsinGen.fn.runM_nearest] at hs
    rw [e]
    refine ⟨fun x hx h1 h0 => ?_, ⟨fun x hx => by
      rw [model_slow _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2.1 x hx, fun x hx h0 => by
      rw [model_slow _ _ _ (fun h => (fast_range h).2.1 h0)]; exact hs.2.2.1 x hx h0,
      by rw [model_slow _ _ _ (by decide)]; exact hs.2.2.2.1,
      by rw [model_slow _ _ _ (by decide)]; exact hs.2.2.2.2⟩⟩
    by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact fast h
    · rw [model_slow _ _ _ h]; exact hs.1 x hx h1 h0
  · rw [show fn.runM m = CR.AsinGen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CR.AsinGen.spec m

/-- `mathri_asinpif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinpifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.ArcRow.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    asinpiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.ArcRow.AsinGen
