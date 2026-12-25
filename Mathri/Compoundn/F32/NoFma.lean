/-
The binary32 `compoundn` without FMA on the binary64 kernel of `Mathri.Pow.F32.FastRed`: `cr`, `in`, `p0`, `p7` and
`p14` (`_f64`: the SPMD versions of `p14` are in binary32 arithmetic). They call the programs of
`Mathri.Compoundn.F32.CR.Gen`, `IN.Gen` and `P0.Inst` cold.
-/
module

public import Mathri.Compoundn.F32.FastFns
public import Mathri.Compoundn.F32.CR.Gen
public import Mathri.Compoundn.F32.IN.Gen
public import Mathri.Compoundn.F32.P0.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F32.NoFma

open Mathri.Pow.F32.Fast


def compoundnf_cr : CertifiedCompoundnfCR :=
  compoundnfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_cr" "compoundnf_cr_nofma_full"
    "Mathri.Compoundn.F32.NoFma.compoundnf_cr" CR.Gen.compoundnf_cr true

def compoundnf_in : CertifiedCompoundnfIn :=
  compoundnfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_in" "compoundnf_in_nofma_full"
    "Mathri.Compoundn.F32.NoFma.compoundnf_in" IN.Gen.compoundnf_in true

def compoundnf_p0 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p0" "compoundnf_p0_nofma_full"
    "Mathri.Compoundn.F32.NoFma.compoundnf_p0" (t0n_pn le_rfl) P0.Inst.compoundnf_p0NoFma (by decide) true

def compoundnf_p7 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p7" "compoundnf_p0_nofma_full"
    "Mathri.Compoundn.F32.NoFma.compoundnf_p7" t7n_pn P0.Inst.compoundnf_p0NoFma (by decide) true

def compoundnf_p14_f64 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p14_f64" "compoundnf_p0_nofma_full"
    "Mathri.Compoundn.F32.NoFma.compoundnf_p14_f64" t14_pn P0.Inst.compoundnf_p0NoFma (by decide) true

end Mathri.Compoundn.F32.NoFma
