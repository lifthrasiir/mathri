/-
`mathri_erf_in` without FMA (docs/erf.md): the binary64 interval version of `erf`, on the kernel
of `erf_p0` and the accurate path of `erf_cr` (`Mathri.Erf.erfIn_spec_of`), on the axiom
`Mathri.TMD.erf_tmd`. No `fail` node: the accurate path's cell word is never `0`.
-/
module

public import Mathri.Erf.F64.IN.Spec

@[expose] public section

namespace Mathri.Erf.F64.IN.Gen

open Mathri.Erf Mathri.F64
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks)

set_option maxRecDepth 8000

/-- `mathri_erf_in` without FMA. -/
def fn : Mathri.IR.Fn1DI :=
  erf64InFn (e64KerIR F64.Data.words) FastData.zE FastData.Ks "mathri_erf_in"

/-- `mathri_erf_in` without FMA. -/
def erf_inNoFma : CertifiedErfIn where
  fn := fn
  theorem_ := "Mathri.Erf.F64.IN.Gen.erf_inNoFma"
  sound := erfIn_spec_of e64Ker_LE fn fun x =>
    erfInFn_run (fun x => e64KerIR_evalM .nearest _ F64.Data.words x) _ _ _ x

end Mathri.Erf.F64.IN.Gen
