/-
`mathri_erfc_cr` with FMA (docs/erfc.md): the binary64 `erfc`, correctly rounded in every rounding
mode, on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd` (`Mathri.Erfc.ecfcF_round`). The
fast path `7/16 ≤ x < 26.5` uses FMA (`Mathri.Erfc.cfIRF`); the other paths are those of the
FMA-free program.
-/
module

public import Mathri.Erfc.F64.CR.Fma.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.CR.GenFma

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_cr` with FMA. -/
def fn : Mathri.IR.Fn1D := ecfcFFn

/-- **`mathri_erfc_cr` with FMA rounds `erfc x` in every rounding mode `m`**, on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x) :
    IsRound m (FloatLib.Numerics.erfc (val x)) (fn.runM m x) :=
  ecfcF_isRound m hx

/-- `mathri_erfc_cr` with FMA in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfcCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.CR.GenFma.cr"
  sound := ecfcF_spec
  noFail := ecfcF_noFail


end Mathri.Erfc.F64.CR.GenFma
