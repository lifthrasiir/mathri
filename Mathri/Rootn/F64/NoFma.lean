/-
The binary64 `rootn` without FMA on the kernel in plain binary64 (`Mathri.Pow.F64.LiteRed`): `p12` and `p25`; and
`p0`, `cr` and the interval version on the kernel of `pow_cr`'s fast path (`Mathri.Rootn.F64.FsRed`). They call the
FMA-free programs of `Mathri.Rootn.F64.P0.Inst`, `CR.Inst` and `IN.Inst` cold.
-/
module

public import Mathri.Rootn.F64.LiteRed
public import Mathri.Rootn.F64.P0.Inst
public import Mathri.Rootn.F64.CR.Inst
public import Mathri.Rootn.F64.IN.Inst
public import Mathri.Rootn.F64.FsFns
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F64.NoFma

open Mathri.Pow.F64 Mathri.Pow.F64.Lite

def rootn_p12 : CertifiedRootn :=
  rootnPN (rootnL_KOK (nf := true) Mathri.Pow.F64.CR.DdData.ok Mathri.Pow.F64.CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK tier12rn_ok le_rfl)
    "mathri_rootn_p12" "rootn_p0_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_p12" P0.Inst.rootn_p0NoFma (by decide)

def rootn_p25 : CertifiedRootn :=
  rootnPN (rootnL_KOK (nf := true) Mathri.Pow.F64.CR.DdData.ok Mathri.Pow.F64.CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK tier25n_ok (by norm_num))
    "mathri_rootn_p25" "rootn_p0_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_p25" P0.Inst.rootn_p0NoFma (by decide)

def rootn_p0 : CertifiedRootn :=
  rootnPN (rootnP0_ok Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    le_rfl true) "mathri_rootn_p0" "rootn_p0_nofma_full"
    "Mathri.Rootn.F64.NoFma.rootn_p0" P0.Inst.rootn_p0NoFma le_rfl

def rootn_cr : CertifiedRootnCR :=
  rootnCR Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    "mathri_rootn_cr" "rootn_cr_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_cr" CR.Inst.rootn_crNoFma true

def rootn_in : CertifiedRootnIn :=
  rootnIn Mathri.Pow.F64.CR.DdData.ok Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
    "mathri_rootn_in" "rootn_in_nofma_full" "Mathri.Rootn.F64.NoFma.rootn_in" IN.Inst.rootn_inNoFma true

end Mathri.Rootn.F64.NoFma
