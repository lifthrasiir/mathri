/-
`mathri_tan_cr_spmd`: the correctly rounded binary64 `tan` of the SPMD versions of `mathri_tan_cr`, on every input
(`Mathri.Tan.tanCRvFn`): its first stage takes every finite `|x| ≥ 2^-27`, with a Payne–Hanek reduction in binary64,
and its second stage is that of `mathri_tan_cr`. Axiom: `Mathri.TMD.tan_tmd`.
-/
module

public import Mathri.Tan.F64.CR.GenDd
public import Mathri.Tan.F64.CR.Wide
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot

@[expose] public section

namespace Mathri.Tan.F64.CR.GenSpmd

open Mathri.Tan Mathri.Sin Mathri.Sin.F64.TableData

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tanCRvFn true T.ws "mathri_tan_cr_spmd" "tan_cr_stage2" "tan_cr_widev" GenDd.certified.fn
  theorem_ := "Mathri.Tan.F64.CR.GenSpmd.certified"
  sound := tanCRvFn_spec true T_ok d1TabCR_ok T_rot GenDd.certified.sound _ _ _

end Mathri.Tan.F64.CR.GenSpmd
