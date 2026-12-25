/-
`mathri_compoundn_p25` with FMA: the kernel in plain binary64 (`Mathri.Pow.F64.Lite.tier25`), and the program of
`Mathri.Compoundn.F64.P0.Inst` behind it, in a cold call. No axiom.
-/
module

public import Mathri.Compoundn.F64.LiteRed
public import Mathri.Compoundn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F64.P25.Inst

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def compoundn_p25 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK (full := false) (d := 520 / 2 ^ 53) (by positivity) tier25_ok) (by norm_num) rfl cnGL_of
    "mathri_compoundn_p25" "compoundn_p0_full" "Mathri.Compoundn.F64.P25.Inst.compoundn_p25" P0.Inst.compoundn_p0 (by decide)

end Mathri.Compoundn.F64.P25.Inst
