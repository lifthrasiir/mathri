/-
`mathri_asinf_cr` (docs/asinf.md, "Rows"): in round-to-nearest one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), and the program of
`Mathri.Atan.F32.CR.CellPoly.SqAsinGen` elsewhere and in the other rounding modes, called as
a cold function. Correctly rounded in every rounding mode under `Mathri.TMD.asinf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Rows
public import Mathri.Atan.F32.CR.CellPoly.SqAsinGen

@[expose] public section

namespace Mathri.Atan.F32.CR.ArcRow.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_asinf_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_asinf_cr" "asinf_cr_slow"
    (ir Data.T none (CellPoly.SqAsinGen.fn.cold "asinf_cr_slow" (v# 1))) CellPoly.SqAsinGen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T none CellPoly.SqAsinGen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ _ (fun _ _ => rfl) x

private theorem fast {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound .nearest (Real.arcsin (F32.val x)) (model Data.T none CellPoly.SqAsinGen.fn.run x) := by
  have F := fast_range h
  have := asin_isRound φ_ok one_pos (by decide) rows CellPoly.SqAsinGen.fn.run F.1 h.1 h.2 near_asin ?_
  · rwa [one_mul] at this
  · obtain ⟨f, v, b⟩ := abs32_word h.1 h.2
    obtain ⟨-, -, -, -, -, A, A1⟩ := arg_spec h.1 h.2
    have := Mathri.TMD.asinf_cell _ f (by rw [v]; exact le_trans (by norm_num) A) (by rw [v]; exact lt_of_le_of_lt A1 (by norm_num))
    rw [b] at this
    unfold Mathri.TMD.asinfCellB at this
    rw [v] at this
    unfold AxCell
    simp only [one_mul] at this ⊢
    exact this

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mode) : AsinSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T none CellPoly.SqAsinGen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have hs := CellPoly.SqAsinGen.spec .nearest
    rw [show CellPoly.SqAsinGen.fn.runM .nearest = CellPoly.SqAsinGen.fn.run from funext CellPoly.SqAsinGen.fn.runM_nearest] at hs
    rw [e]
    refine ⟨fun x hx h1 h0 => ?_, ⟨fun x hx => by
      rw [model_slow _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2.1 x hx, fun x hx h0 => by
      rw [model_slow _ _ _ (fun h => (fast_range h).2.1 h0)]; exact hs.2.2 x hx h0⟩⟩
    by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact fast h
    · rw [model_slow _ _ _ h]; exact hs.1 x hx h1 h0
  · rw [show fn.runM m = CellPoly.SqAsinGen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CellPoly.SqAsinGen.spec m

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.ArcRow.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    asinSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.ArcRow.AsinGen
