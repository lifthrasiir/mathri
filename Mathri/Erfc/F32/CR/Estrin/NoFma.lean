/-
`mathri_erfcf_cr` without FMA (docs/erfcf.md): the cells of `Mathri.Erfc.F32.CR.Estrin.Gen` and their checks, each
step of Estrin's scheme a product and a sum; elsewhere, and in the modes other than round-to-nearest, the program
of `Mathri.Erfc.F32.CR.Gen`. Correctly rounded in every rounding mode under `Mathri.TMD.erfcf_cell`.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F32.CR.Gen

@[expose] public section

namespace Mathri.Erfc.F32.CR.Estrin.NoFma

open Mathri.Erf Mathri.Erfc FloatLib.Floats

/-- What runs outside the cells: a constant where it rounds as the result, else the program of every mode. -/
def slow : Mathri.IR.Fn1 := erfcfShellFn CR.Gen.fn "erfcf_cr_nf_slow" "erfcf_cr_nf_shell"

set_option maxRecDepth 100000 in
/-- The inputs the axiom lists give what the program of every mode gives. -/
theorem same : (Mathri.TMD.erfcfCellNear.all fun p =>
    estSameOK ⟨5, 125, 221, Data.T, false⟩ slow p.1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zeros : (estSameOK ⟨5, 125, 221, Data.T, false⟩ slow 0 &&
    estSameOK ⟨5, 125, 221, Data.T, false⟩ slow (2 ^ 31)) = true := by decide +kernel

theorem ok : EstErfcOK false Data.T Mathri.TMD.erfcfCellNear slow := ⟨Gen.cells, same, zeros⟩

/-- `mathri_erfcf_cr`, without FMA. -/
def fn : Mathri.IR.Fn1 := estFn ⟨5, 125, 221, Data.T, false⟩ "erfcf_cr_nf_shell" slow "mathri_erfcf_cr"

/-- **`mathri_erfcf_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.erfcf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfcSpec32RM m (fn.runM m) :=
  estErfc_spec ok Mathri.TMD.erfcf_cell (fun m => erfcfShellFn_spec (CR.Gen.spec m) _ _) _ _ m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x) :
    Mathri.F32.IsRound m (FloatLib.Numerics.erfc (Mathri.F32.val x)) (fn.runM m x) :=
  isRound_of_spec (spec m) x hx

/-- `mathri_erfcf_cr` without FMA in round-to-nearest, as the family promises (`Mathri.Erfc.erfcf`). -/
def cr : CertifiedErfcfCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F32.CR.Estrin.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ erfcSpec32CR_of_RM (spec .nearest)

end Mathri.Erfc.F32.CR.Estrin.NoFma
