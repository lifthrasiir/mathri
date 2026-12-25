/-
`mathri_rootn_p12` with FMA: the kernel in plain binary64 (`Mathri.Pow.F64.Lite.tier12r`), and the program of
`Mathri.Rootn.F64.P0.Inst` behind it, in a cold call. No axiom.
-/
module

public import Mathri.Rootn.F64.LiteRed
public import Mathri.Rootn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F64.P12.LiteInst

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def rootn_p12 : CertifiedRootn :=
  rootnPN (rootnL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tier12r_ok le_rfl)
    "mathri_rootn_p12" "rootn_p0_full" "Mathri.Rootn.F64.P12.LiteInst.rootn_p12" P0.Inst.rootn_p0 (by decide)

end Mathri.Rootn.F64.P12.LiteInst
