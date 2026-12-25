/-
The binary32 `compoundn` with FMA on the binary64 kernel of `powf_cr`'s fast path (`Mathri.Compoundn.F32.FastFns`):
`mathri_compoundnf_cr`, `mathri_compoundnf_in` and `mathri_compoundnf_p0`, and `p7` and `p14` for scalar code, in front of the programs of
`Mathri.Compoundn.F32.CR.Gen`, `IN.Gen` and `P0.Inst`, which they call cold.
-/
module

public import Mathri.Compoundn.F32.FastFns
public import Mathri.Compoundn.F32.CR.Gen
public import Mathri.Compoundn.F32.IN.Gen
public import Mathri.Compoundn.F32.P0.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F32.FastInst

open Mathri.Pow.F32.Fast

def compoundnf_cr : CertifiedCompoundnfCR :=
  compoundnfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_cr" "compoundnf_cr_full"
    "Mathri.Compoundn.F32.FastInst.compoundnf_cr" CR.Gen.compoundnf_cr

def compoundnf_in : CertifiedCompoundnfIn :=
  compoundnfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_in" "compoundnf_in_full"
    "Mathri.Compoundn.F32.FastInst.compoundnf_in" IN.Gen.compoundnf_in

def compoundnf_p0 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p0" "compoundnf_p0_full"
    "Mathri.Compoundn.F32.FastInst.compoundnf_p0" (t0_pn le_rfl) P0.Inst.compoundnf_p0 (by decide)

def compoundnf_p7 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p7" "compoundnf_p0_full"
    "Mathri.Compoundn.F32.FastInst.compoundnf_p7" t7_pn P0.Inst.compoundnf_p0 (by decide)

def compoundnf_p14_f64 : CertifiedCompoundnf :=
  compoundnfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_compoundnf_p14_f64" "compoundnf_p0_full"
    "Mathri.Compoundn.F32.FastInst.compoundnf_p14_f64" t14_pn P0.Inst.compoundnf_p0 (by decide)

end Mathri.Compoundn.F32.FastInst
