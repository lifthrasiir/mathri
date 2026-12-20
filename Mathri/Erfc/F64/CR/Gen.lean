/-
`mathri_erfc_cr` (docs/erfc.md): the binary64 `erfc`, correctly rounded in every rounding mode, on
the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd` (`Mathri.Erfc.ecfc_round`). It uses no
FMA, so it serves both ladders.
-/
module

public import Mathri.Erfc.F64.CR.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.CR.Gen

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_cr`. -/
def fn : Mathri.IR.Fn1D := ecfcFn

/-- **`mathri_erfc_cr` rounds `erfc x` in every rounding mode `m`**, on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x) :
    IsRound m (FloatLib.Numerics.erfc (val x)) (fn.runM m x) :=
  ecfc_isRound m hx

/-- `mathri_erfc_cr` in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfcCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.CR.Gen.cr"
  sound := ecfc_spec
  noFail := ecfc_noFail

end Mathri.Erfc.F64.CR.Gen
