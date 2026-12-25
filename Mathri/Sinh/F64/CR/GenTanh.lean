/-
`mathri_tanh_cr`: the correctly rounded binary64 `tanh` in three stages: a short kernel
(`Mathri.Sinh.tqFn`), a double-double one (`Mathri.Sinh.midTanhFn`), and the program with an integer path
(`Mathri.Sinh.F64.CR.Inst.tanh_cr`, by itself the work version `Mathri.Sinh.F64.CR.GenTanhDd`). Under
`Mathri.TMD.tanh_tmd`, which only the third needs.
-/
module

public import Mathri.Exp2.F64.P0.Data
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Sinh.F64.CR.Inst
public import Mathri.Sinh.F64.CR.MidTanh
public import Mathri.Sinh.F64.CR.TanhQuick
public import Mathri.Sinh.F64.CR.TanhQuickData

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenTanh

open Mathri.Sinh

def certified : CertifiedTanhCR where
  fn := tqFn TanhQuickData.T264
    (midTanhFn Mathri.Exp2.F64.P0.Data.T256 Inst.tanh_cr.fn "tanh_cr_full" "tanh_cr_mid")
    "tanh_cr_mid" "mathri_tanh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenTanh.certified"
  sound := tqFn_spec TanhQuickData.tabOK
    (midTanhFn_spec Mathri.Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
      Inst.tanh_cr.sound _ _) _ _

end Mathri.Sinh.F64.CR.GenTanh
