/-
`mathri_compoundn_p12` with FMA: the kernel in plain binary64 (`Mathri.Pow.F64.Lite.tier12c`), and the program of
`Mathri.Compoundn.F64.P0.Inst` behind it, in a cold call. No axiom.
-/
module

public import Mathri.Compoundn.F64.LiteRed
public import Mathri.Compoundn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Compoundn.F64.P12.LiteInst

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def compoundn_p12 : CertifiedCompoundn :=
  compoundnPN cnA (cnL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK (full := true) (d := 0) (by positivity) tier12c_ok) (by norm_num) rfl cnGL_of
    "mathri_compoundn_p12" "compoundn_p0_full" "Mathri.Compoundn.F64.P12.LiteInst.compoundn_p12" P0.Inst.compoundn_p0 (by decide)

end Mathri.Compoundn.F64.P12.LiteInst
