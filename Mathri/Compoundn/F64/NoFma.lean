/-
The binary64 `compoundn` without FMA on the kernel in plain binary64 (`Mathri.Compoundn.F64.LiteRed`): `p12` and `p25`; and
`p0`, `cr` and the interval version on the kernel of `pow_cr`'s fast path (`Mathri.Compoundn.F64.FsRed`). They call the
FMA-free programs of `Mathri.Compoundn.F64.P0.Inst`, `CR.Inst` and `IN.Inst` cold.
-/
module

public import Mathri.Compoundn.F64.LiteRed
public import Mathri.Compoundn.F64.P0.Inst
public import Mathri.Compoundn.F64.CR.Inst
public import Mathri.Compoundn.F64.IN.Inst
public import Mathri.Compoundn.F64.FsFns
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F64.NoFma

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def compoundn_p12 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := true) Mathri.Pow.F64.CR.DdData.ok Mathri.Pow.F64.CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK (full := true)
    (d := 0) (by positivity) tier12cn_ok) (by norm_num) rfl cnGL_of "mathri_compoundn_p12" "compoundn_p0_nofma_full"
    "Mathri.Compoundn.F64.NoFma.compoundn_p12" P0.Inst.compoundn_p0NoFma (by decide)

def compoundn_p25 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := true) Mathri.Pow.F64.CR.DdData.ok Mathri.Pow.F64.CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK (full := false)
    (d := 520 / 2 ^ 53) (by positivity) tier25n_ok) (by norm_num) rfl cnGL_of "mathri_compoundn_p25" "compoundn_p0_nofma_full"
    "Mathri.Compoundn.F64.NoFma.compoundn_p25" P0.Inst.compoundn_p0NoFma (by decide)

def compoundn_p0 : CertifiedCompoundn :=
  compoundnPN cnX (compoundnP0_ok Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    le_rfl true) le_rfl rfl cnG_of "mathri_compoundn_p0" "compoundn_p0_nofma_full"
    "Mathri.Compoundn.F64.NoFma.compoundn_p0" P0.Inst.compoundn_p0NoFma le_rfl

def compoundn_cr : CertifiedCompoundnCR :=
  compoundnCR Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    "mathri_compoundn_cr" "compoundn_cr_nofma_full" "Mathri.Compoundn.F64.NoFma.compoundn_cr" CR.Inst.compoundn_crNoFma true

def compoundn_in : CertifiedCompoundnIn :=
  compoundnIn Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    "mathri_compoundn_in" "compoundn_in_nofma_full" "Mathri.Compoundn.F64.NoFma.compoundn_in" IN.Inst.compoundn_inNoFma true

end Mathri.Compoundn.F64.NoFma
