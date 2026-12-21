/-
`mathri_erf_cr` with FMA (docs/erf.md): the binary64 `erf`, correctly rounded in every rounding
mode, on the axiom `Mathri.TMD.erf_tmd` (`Mathri.Erf.ecrF_spec`). The kernel uses FMA
(`Mathri.Erf.e64KerIRF`); the accurate path is that of the FMA-free program.
-/
module

public import Mathri.Erf.F64.CR.Fma.Spec
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F64.CR.GenFma

open Mathri.Erf Mathri.F64

/-- `mathri_erf_cr` with FMA. -/
def fn : Mathri.IR.Fn1D := ecrFFn

/-- **`mathri_erf_cr` with FMA rounds `erf x` in every rounding mode `m`**, on the axiom
`Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x)
    (h0 : FloatLib.Numerics.erf (val x) ≠ 0) :
    IsRound m (FloatLib.Numerics.erf (val x)) (fn.runM m x) :=
  ecrF_isRound m hx h0

/-- `mathri_erf_cr` with FMA in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfCR where
  fn := fn
  theorem_ := "Mathri.Erf.F64.CR.GenFma.cr"
  sound := ecrF_spec
  noFail := ecrF_noFail

end Mathri.Erf.F64.CR.GenFma
