/-
The binary32 `rootn` without FMA on the binary64 kernel of `Mathri.Pow.F32.FastRed`: `cr`, `in`, `p0`, `p7` and
`p14` (`_f64`: the SPMD versions of `p14` are in binary32 arithmetic). They call the programs of
`Mathri.Rootn.F32.CR.Gen`, `IN.Gen` and `P0.NoFma` cold.
-/
module

public import Mathri.Rootn.F32.FastFns
public import Mathri.Rootn.F32.CR.Gen
public import Mathri.Rootn.F32.IN.Gen
public import Mathri.Rootn.F32.P0.NoFma
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F32.NoFma

open Mathri.Pow.F32.Fast


def rootnf_cr : CertifiedRootnfCR :=
  rootnfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_cr" "rootnf_cr_nofma_full"
    "Mathri.Rootn.F32.NoFma.rootnf_cr" CR.Gen.rootnf_cr true

def rootnf_in : CertifiedRootnfIn :=
  rootnfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_in" "rootnf_in_nofma_full"
    "Mathri.Rootn.F32.NoFma.rootnf_in" IN.Gen.rootnf_in true

def rootnf_p0_f64 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p0_f64" "rootnf_p0_nofma_full"
    "Mathri.Rootn.F32.NoFma.rootnf_p0_f64" (t0n_pn le_rfl) P0.NoFma.rootnf_p0 (by decide) true

def rootnf_p7 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p7" "rootnf_p0_nofma_full"
    "Mathri.Rootn.F32.NoFma.rootnf_p7" t7n_pn P0.NoFma.rootnf_p0 (by decide) true

def rootnf_p14_f64 : CertifiedRootnf :=
  rootnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_rootnf_p14_f64" "rootnf_p0_nofma_full"
    "Mathri.Rootn.F32.NoFma.rootnf_p14_f64" t14_pn P0.NoFma.rootnf_p0 (by decide) true

end Mathri.Rootn.F32.NoFma
