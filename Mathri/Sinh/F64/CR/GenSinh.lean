/-
`mathri_sinh_cr`: the correctly rounded binary64 `sinh` in three stages: a short kernel
(`Mathri.Sinh.quickSinhFn`), a double-double one (`Mathri.Sinh.midSinhFn`), and the program with an integer path
(`Mathri.Sinh.F64.CR.Inst.sinh_cr`, by itself the work version `Mathri.Sinh.F64.CR.GenSinhDd`). Under
`Mathri.TMD.sinh_tmd`, which only the third needs.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Sinh.F64.CR.HypQuick
public import Mathri.Sinh.F64.CR.Inst
public import Mathri.Sinh.F64.CR.Mid

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinhCR where
  fn := quickSinhFn QuickHData.H512
    (midSinhFn Mathri.Exp2.F64.P0.Data.T256 Inst.sinh_cr.fn "sinh_cr_full" "sinh_cr_mid")
    "sinh_cr_mid" "mathri_sinh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenSinh.certified"
  sound := quickSinhFn_spec QuickHData.tabOK QuickHData.shortOK
    (midSinhFn_spec Mathri.Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
      Inst.sinh_cr.sound _ _) _ _

end Mathri.Sinh.F64.CR.GenSinh
