/-
The binary64 `compoundn` without FMA on the kernel in plain binary64 (`Mathri.Compoundn.F64.LiteRed`): `p12` and `p25`.
They call the FMA-free program of `Mathri.Compoundn.F64.P0.Inst` cold. No axiom.
-/
module

public import Mathri.Compoundn.F64.LiteRed
public import Mathri.Compoundn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F64.NoFma

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def compoundn_p12 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK (full := true)
    (d := 0) (by positivity) tier12cn_ok) (by norm_num) rfl cnGL_of "mathri_compoundn_p12" "compoundn_p0_nofma_full"
    "Mathri.Compoundn.F64.NoFma.compoundn_p12" P0.Inst.compoundn_p0NoFma (by decide)

def compoundn_p25 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK (full := false)
    (d := 520 / 2 ^ 53) (by positivity) tier25n_ok) (by norm_num) rfl cnGL_of "mathri_compoundn_p25" "compoundn_p0_nofma_full"
    "Mathri.Compoundn.F64.NoFma.compoundn_p25" P0.Inst.compoundn_p0NoFma (by decide)

end Mathri.Compoundn.F64.NoFma
