/-
The binary64 `rootn` without FMA on the kernel in plain binary64 (`Mathri.Pow.F64.LiteRed`): `p12` and `p25`. They call
the FMA-free program of `Mathri.Rootn.F64.P0.Inst` cold. No axiom.
-/
module

public import Mathri.Rootn.F64.LiteRed
public import Mathri.Rootn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F64.NoFma

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def rootn_p12 : CertifiedRootn :=
  rootnPN (rootnL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tier12rn_ok le_rfl)
    "mathri_rootn_p12" "rootn_p0_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_p12" P0.Inst.rootn_p0NoFma (by decide)

def rootn_p25 : CertifiedRootn :=
  rootnPN (rootnL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tier25n_ok (by norm_num))
    "mathri_rootn_p25" "rootn_p0_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_p25" P0.Inst.rootn_p0NoFma (by decide)

end Mathri.Rootn.F64.NoFma
