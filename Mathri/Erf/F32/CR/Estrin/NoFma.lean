/-
`mathri_erff_cr` without FMA (docs/erff.md): the cells of `Mathri.Erf.F32.CR.Estrin.Gen` and their checks, each step
of Estrin's scheme a product and a sum; elsewhere, and in the modes other than round-to-nearest, the program of
`Mathri.Erf.F32.CR.Gen`. Correctly rounded in every rounding mode under `Mathri.TMD.erff_cell`.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F32.CR.Gen

@[expose] public section

namespace Mathri.Erf.F32.CR.Estrin.NoFma

open Mathri.Erf FloatLib.Floats

/-- What runs outside the cells: a constant where it rounds as the result, else the program of every mode. -/
def slow : Mathri.IR.Fn1 := erffShellFn CR.Gen.fn "erff_cr_nf_slow" "erff_cr_nf_shell"

set_option maxRecDepth 100000 in
/-- The inputs the axiom lists give what the program of every mode gives. -/
theorem same : (Mathri.TMD.erffCellNear.all fun p =>
    estSameOK ⟨4, 62, 125, Data.T, false⟩ slow p.1 &&
      estSameOK ⟨4, 62, 125, Data.T, false⟩ slow (p.1 + 2 ^ 31)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zeros : (estSameOK ⟨4, 62, 125, Data.T, false⟩ slow 0 &&
    estSameOK ⟨4, 62, 125, Data.T, false⟩ slow (2 ^ 31)) = true := by decide +kernel

theorem ok : EstErfOK false Data.T Mathri.TMD.erffCellNear slow :=
  ⟨Gen.cells, Gen.ok.zero, same, zeros⟩

/-- `mathri_erff_cr`, without FMA. -/
def fn : Mathri.IR.Fn1 := estFn ⟨4, 62, 125, Data.T, false⟩ "erff_cr_nf_shell" slow "mathri_erff_cr"

/-- **`mathri_erff_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.erff_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfSpec32RM m (fn.runM m) :=
  estErf_spec ok Mathri.TMD.erff_cell (fun m => erffShellFn_spec (CR.Gen.spec m) _ _) _ _ m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x)
    (hf : FloatLib.Numerics.erf (Mathri.F32.val x) ≠ 0) :
    Mathri.F32.IsRound m (FloatLib.Numerics.erf (Mathri.F32.val x)) (fn.runM m x) :=
  (spec m).1 x hx fun h => hf (by rw [h, FloatLib.Numerics.erf_zero])

/-- `mathri_erff_cr` without FMA in round-to-nearest, as the family promises (`Mathri.Erf.erff`). -/
def cr : CertifiedErffCR where
  fn := fn
  theorem_ := "Mathri.Erf.F32.CR.Estrin.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ erfSpec32CR_of_RM (spec .nearest)

end Mathri.Erf.F32.CR.Estrin.NoFma
