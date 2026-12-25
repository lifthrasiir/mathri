/-
What the SPMD versions of `mathri_erfcf_cr` run with FMA (docs/erfcf.md): the program of
`Mathri.Erfc.F32.CR.Estrin.Gen` inside the constants of `Mathri.Erfc.erfcfShellFn`, so that a vector whose
lanes all round a constant (`|x| < 2^-26`, `x ≥ 161/16`, `x ≤ -2009/512`) does not evaluate the cells. The
scalar version has no use for the tests: a tiny input lies in a cell. Correctly rounded in every rounding mode
under `Mathri.TMD.erfcf_cell`.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen

@[expose] public section

namespace Mathri.Erfc.F32.CR.Estrin.GenSpmd

open Mathri.Erfc FloatLib.Floats

/-- The SPMD versions' program of `mathri_erfcf_cr`, with FMA. -/
def fn : Mathri.IR.Fn1 := erfcfShellFn Gen.fn "erfcf_cr_cells" "mathri_erfcf_cr"

/-- **It is correctly rounded in every rounding mode**, under `Mathri.TMD.erfcf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfcSpec32RM m (fn.runM m) := erfcfShellFn_spec (Gen.spec m) _ _

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x) :
    Mathri.F32.IsRound m (FloatLib.Numerics.erfc (Mathri.F32.val x)) (fn.runM m x) :=
  isRound_of_spec (spec m) x hx

/-- In round-to-nearest, as the family promises (`Mathri.Erfc.erfcf`). -/
def cr : CertifiedErfcfCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F32.CR.Estrin.GenSpmd.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ erfcSpec32CR_of_RM (spec .nearest)

end Mathri.Erfc.F32.CR.Estrin.GenSpmd
