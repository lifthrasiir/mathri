/-
`mathri_exp10_cr_dd`: the binary64 `exp10` on a double-double kernel, correctly rounded in
round-to-nearest under the axiom `Mathri.TMD.exp10_tmd` (`Mathri.Exp10.e10CRFn64_spec`), on the
instance `Mathri.Exp10.F64.Inst`. `mathri_exp10_cr` calls it when its first stage fails
(`Mathri.Exp10.F64.CR.Gen`); by itself it is a work version. The accurate path is the binary64
`exp2`'s, on the reduction `x·log2 10` (`Mathri.Exp10.accE10`), but at `x = 23`.
-/
module

public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.CR.LinAcc
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp10.F64.CR.GenDd

open Mathri.Exp10

/-- `mathri_exp10_cr_dd`. -/
def certified : CertifiedExp10CR where
  fn := e10CRFn64 Mathri.Exp10.F64.Inst.E
    (accE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10_cr_dd"
  theorem_ := "Mathri.Exp10.F64.CR.GenDd.certified"
  sound := e10CRFn64_spec Mathri.Exp10.F64.Inst.inst (accE10_ir _ _)
    (accE10_spec Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK
      Mathri.Exp2.F64.Inst.linOK) _

end Mathri.Exp10.F64.CR.GenDd
