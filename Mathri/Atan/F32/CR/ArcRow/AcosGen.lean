/-
`mathri_acosf_cr` (docs/acosf.md, "Rows"): in every rounding mode one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), a short one below
(`Mathri.Atan.ArcRow.acosRestIR`), and for the other inputs that of `Mathri.Atan.F32.CR.CellPoly.SqAcosGen`, called as a
cold function. Correctly rounded in every rounding mode under `Mathri.TMD.acosf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Rows
public import Mathri.Atan.F32.CR.ArcRow.SmallSpec
public import Mathri.Atan.F32.CR.CellPoly.SqAcosGen

@[expose] public section

namespace Mathri.Atan.F32.CR.ArcRow.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_acosf_cr`. -/
def fn : Fn1 :=
  ⟨"mathri_acosf_cr", ir Data.T (some φ.H) (acosRestIR (CellPoly.SqAcosGen.fn.cold "acosf_cr_slow" (v# 1)))⟩

theorem fn_runM (m : Mode) (x : Binary32) :
    fn.runM m x = model m Data.T (some φ.H) (acosRest m (CellPoly.SqAcosGen.fn.runM m)) x :=
  (ir_evalM m (by decide +kernel) _ _ x).trans
    (congrArg (fun f => model m Data.T (some φ.H) f x) (funext fun x => acosRestIR_evalM m _ x))

set_option maxRecDepth 100000 in
private theorem near_small : ∀ m, nearPosS m (acosSmall m) Mathri.TMD.acosfCellNear = true := by
  intro m; cases m <;> decide +kernel

private theorem fast (m : Mode) {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (Real.arccos (F32.val x)) (model m Data.T (some φ.H) (acosRest m (CellPoly.SqAcosGen.fn.runM m)) x) := by
  have F := fast_range h
  have := acos_isRound φ_ok one_pos (by decide) rows (acosRest m (CellPoly.SqAcosGen.fn.runM m)) F.1 h.1 h.2 m (near_acos m) ?_
  · rwa [one_mul] at this
  · have := Mathri.TMD.acosf_cell x F.1 (F.2.1) F.2.2.2
    unfold Mathri.TMD.acosfCellB at this
    unfold AxCell
    simp only [one_mul] at this ⊢
    exact this

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mode) : AcosSpec32RM m (fn.runM m) := by
  have hs := acosRest_spec m (CellPoly.SqAcosGen.spec m) (near_small m)
  rw [show fn.runM m = model m Data.T (some φ.H) (acosRest m (CellPoly.SqAcosGen.fn.runM m)) from funext (fn_runM m)]
  refine ⟨fun x hx h1 => ?_, fun x hx => by
    rw [model_rest _ _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2 x hx⟩
  by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · exact fast m h
  · rw [model_rest _ _ _ _ h]; exact hs.1 x hx h1

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.ArcRow.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    acosSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.ArcRow.AcosGen
