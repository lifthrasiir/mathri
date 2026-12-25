/-
The binary64 `compoundn` with FMA on the kernel of `pow_cr`'s fast path (`Mathri.Compoundn.F64.FsRed`): `mathri_compoundn_cr`,
`mathri_compoundn_in` and `mathri_compoundn_p0`, in front of the programs of `Mathri.Compoundn.F64.CR.Inst`, `IN.Inst` and
`P0.Inst`, which they call cold.
-/
module

public import Mathri.Compoundn.F64.FsFns
public import Mathri.Compoundn.F64.CR.Inst
public import Mathri.Compoundn.F64.IN.Inst
public import Mathri.Compoundn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F64.FsInst

open Mathri.Pow.F64.CR

def compoundn_cr : CertifiedCompoundnCR :=
  compoundnCR DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK "mathri_compoundn_cr" "compoundn_cr_full"
    "Mathri.Compoundn.F64.FsInst.compoundn_cr" CR.Inst.compoundn_cr

def compoundn_in : CertifiedCompoundnIn :=
  compoundnIn DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK "mathri_compoundn_in" "compoundn_in_full"
    "Mathri.Compoundn.F64.FsInst.compoundn_in" IN.Inst.compoundn_in

def compoundn_p0 : CertifiedCompoundn :=
  compoundnPN cnX (compoundnP0_ok DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK le_rfl) le_rfl rfl cnG_of "mathri_compoundn_p0"
    "compoundn_p0_full" "Mathri.Compoundn.F64.FsInst.compoundn_p0" P0.Inst.compoundn_p0 le_rfl

end Mathri.Compoundn.F64.FsInst
