/-
The binary32 `rootn` with FMA on the binary64 kernel of `powf_cr`'s fast path (`Mathri.Rootn.F32.FastFns`):
`mathri_rootnf_cr`, `mathri_rootnf_in`, and `p0`, `p7` and `p14` for scalar code, in front of the programs of
`Mathri.Rootn.F32.CR.Gen`, `IN.Gen` and `P0.Inst`, which they call cold.
-/
module

public import Mathri.Rootn.F32.FastFns
public import Mathri.Rootn.F32.CR.Gen
public import Mathri.Rootn.F32.IN.Gen
public import Mathri.Rootn.F32.P0.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F32.FastInst

open Mathri.Pow.F32.Fast

def rootnf_cr : CertifiedRootnfCR :=
  rootnfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_cr" "rootnf_cr_full"
    "Mathri.Rootn.F32.FastInst.rootnf_cr" CR.Gen.rootnf_cr

def rootnf_in : CertifiedRootnfIn :=
  rootnfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_in" "rootnf_in_full"
    "Mathri.Rootn.F32.FastInst.rootnf_in" IN.Gen.rootnf_in

def rootnf_p0_f64 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p0_f64" "rootnf_p0_full"
    "Mathri.Rootn.F32.FastInst.rootnf_p0_f64" (t0_pn le_rfl) P0.Inst.rootnf_p0 (by decide)

def rootnf_p7 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p7" "rootnf_p0_full"
    "Mathri.Rootn.F32.FastInst.rootnf_p7" t7_pn P0.Inst.rootnf_p0 (by decide)

def rootnf_p14_f64 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p14_f64" "rootnf_p0_full"
    "Mathri.Rootn.F32.FastInst.rootnf_p14_f64" t14_pn P0.Inst.rootnf_p0 (by decide)

end Mathri.Rootn.F32.FastInst
