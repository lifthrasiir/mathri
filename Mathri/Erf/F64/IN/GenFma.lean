/-
`mathri_erf_in` with FMA (docs/erf.md): the kernel with FMA (`Mathri.Erf.e64KerIRF`, meeting the
bounds of the FMA-free one: `Mathri.Erf.e64KerF_LE`) in the program of `Mathri.Erf.F64.IN.Gen`,
with the same promise and the same axiom.
-/
module

public import Mathri.Erf.F64.CR.Fma.Spec
public import Mathri.Erf.F64.IN.Spec

@[expose] public section

namespace Mathri.Erf.F64.IN.GenFma

open Mathri.Erf Mathri.F64
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks)

set_option maxRecDepth 8000

/-- `mathri_erf_in` with FMA. -/
def fn : Mathri.IR.Fn1DI :=
  erf64InFn (e64KerIRF F64.Data.words) FastData.zE FastData.Ks "mathri_erf_in"

/-- `mathri_erf_in` with FMA. -/
def erf_in : CertifiedErfIn where
  fn := fn
  theorem_ := "Mathri.Erf.F64.IN.GenFma.erf_in"
  sound := erfIn_spec_of e64KerF_LE fn fun x =>
    erfInFn_run (fun x => e64KerIRF_evalM .nearest _ F64.Data.words x) _ _ _ x

end Mathri.Erf.F64.IN.GenFma
