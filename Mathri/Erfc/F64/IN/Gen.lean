/-
`mathri_erfc_in` without FMA (docs/erfc.md): the binary64 interval version of `erfc`, on the
kernels of `erfc_cr` and its accurate path (`Mathri.Erfc.ecfcInFn_spec`), on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. No `fail` node: the accurate path's cell word is
never `2^64 - 1`.
-/
module

public import Mathri.Erfc.F64.IN.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.IN.Gen

open Mathri.Erfc

/-- `mathri_erfc_in` without FMA. -/
def fn : Mathri.IR.Fn1DI := ecfcInFn

/-- `mathri_erfc_in` without FMA. -/
def erfc_inNoFma : CertifiedErfcIn where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.IN.Gen.erfc_inNoFma"
  sound := ecfcInFn_spec

end Mathri.Erfc.F64.IN.Gen
