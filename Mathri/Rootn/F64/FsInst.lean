/-
The binary64 `rootn` with FMA on the kernel of `pow_cr`'s fast path (`Mathri.Rootn.F64.FsRed`): `mathri_rootn_cr`,
`mathri_rootn_in` and `mathri_rootn_p0`, in front of the programs of `Mathri.Rootn.F64.CR.Inst`, `IN.Inst` and
`P0.Inst`, which they call cold.
-/
module

public import Mathri.Rootn.F64.FsFns
public import Mathri.Rootn.F64.CR.Inst
public import Mathri.Rootn.F64.IN.Inst
public import Mathri.Rootn.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Rootn.F64.FsInst

open Mathri.Pow.F64.CR

def rootn_cr : CertifiedRootnCR :=
  rootnCR DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK "mathri_rootn_cr" "rootn_cr_full"
    "Mathri.Rootn.F64.FsInst.rootn_cr" CR.Inst.rootn_cr

def rootn_in : CertifiedRootnIn :=
  rootnIn DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK "mathri_rootn_in" "rootn_in_full"
    "Mathri.Rootn.F64.FsInst.rootn_in" IN.Inst.rootn_in

def rootn_p0 : CertifiedRootn :=
  rootnPN (rootnP0_ok DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK le_rfl) "mathri_rootn_p0"
    "rootn_p0_full" "Mathri.Rootn.F64.FsInst.rootn_p0" P0.Inst.rootn_p0 le_rfl

end Mathri.Rootn.F64.FsInst
