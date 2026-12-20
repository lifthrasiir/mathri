/-
`mathri_erf_cr` (docs/erf.md): the binary64 `erf`, correctly rounded in every rounding mode, on
the axiom `Mathri.TMD.erf_tmd` (`Mathri.Erf.ecr_round`). It uses no FMA, so it serves both ladders.
-/
module

public import Mathri.Erf.F64.CR.Spec
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F64.CR.Gen

open Mathri.Erf Mathri.F64

/-- `mathri_erf_cr`. -/
def fn : Mathri.IR.Fn1D := ecrFn

/-- **`mathri_erf_cr` rounds `erf x` in every rounding mode `m`**, on the axiom
`Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x)
    (h0 : FloatLib.Numerics.erf (val x) ≠ 0) :
    IsRound m (FloatLib.Numerics.erf (val x)) (fn.runM m x) :=
  ecr_isRound m hx h0

/-- `mathri_erf_cr` in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfCR where
  fn := fn
  theorem_ := "Mathri.Erf.F64.CR.Gen.cr"
  sound := ecr_spec
  noFail := ecr_noFail

end Mathri.Erf.F64.CR.Gen
