/-
`mathri_cosm1_p0_spmd`: the binary64 `cos(x) - 1` of the SPMD versions of `mathri_cosm1_p0` with FMA, within an ulp on
every input, with no axiom (`Mathri.Special.Cosm1.F64.cdWFn`): its Payne–Hanek reduction is in binary64.
-/
module

public import Mathri.Special.Cosm1.F64.Wide
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Special.Cosm1.F64.P0.GenSpmd

open Mathri.Sin Mathri.Sin.F64.TableData

def certified : CertifiedCosm164 where
  fn := cdWFn T.ws "mathri_cosm1_p0_spmd"
  p := 0
  theorem_ := "Mathri.Special.Cosm1.F64.P0.GenSpmd.certified"
  sound := cdWFn_spec T_ok d1TabCR_ok _

end Mathri.Special.Cosm1.F64.P0.GenSpmd
