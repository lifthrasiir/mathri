/-
`mathri_acosf_cr` (docs/acosf.md, "Rows"): in round-to-nearest one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), and the program of
`Mathri.Atan.F32.CR.CellPoly.SqAcosGen` elsewhere and in the other rounding modes, called as
a cold function. Correctly rounded in every rounding mode under `Mathri.TMD.acosf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Rows
public import Mathri.Atan.F32.CR.CellPoly.SqAcosGen

@[expose] public section

namespace Mathri.Atan.F32.CR.ArcRow.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_acosf_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_acosf_cr" "acosf_cr_slow"
    (ir Data.T (some φ.H) (CellPoly.SqAcosGen.fn.cold "acosf_cr_slow" (v# 1))) CellPoly.SqAcosGen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T (some φ.H) CellPoly.SqAcosGen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ _ (fun _ _ => rfl) x

private theorem fast {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound .nearest (Real.arccos (F32.val x)) (model Data.T (some φ.H) CellPoly.SqAcosGen.fn.run x) := by
  have F := fast_range h
  have := acos_isRound φ_ok one_pos (by decide) rows CellPoly.SqAcosGen.fn.run F.1 h.1 h.2 near_acos ?_
  · rwa [one_mul] at this
  · have := Mathri.TMD.acosf_cell x F.1 (F.2.1) F.2.2.2
    unfold Mathri.TMD.acosfCellB at this
    unfold AxCell
    simp only [one_mul] at this ⊢
    exact this

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mode) : AcosSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T (some φ.H) CellPoly.SqAcosGen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have hs := CellPoly.SqAcosGen.spec .nearest
    rw [show CellPoly.SqAcosGen.fn.runM .nearest = CellPoly.SqAcosGen.fn.run from funext CellPoly.SqAcosGen.fn.runM_nearest] at hs
    rw [e]
    refine ⟨fun x hx h1 => ?_, fun x hx => by
      rw [model_slow _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2 x hx⟩
    by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact fast h
    · rw [model_slow _ _ _ h]; exact hs.1 x hx h1
  · rw [show fn.runM m = CellPoly.SqAcosGen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CellPoly.SqAcosGen.spec m

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.ArcRow.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    acosSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.ArcRow.AcosGen
