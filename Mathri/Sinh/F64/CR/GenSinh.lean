/-
`mathri_sinh_cr`: the correctly rounded binary64 `sinh` in two stages (`Mathri.Sinh.quickSinhFn`), the
second of which is the program on a double-double kernel (`Mathri.Sinh.F64.CR.Inst.sinh_cr`, by itself
the work version `Mathri.Sinh.F64.CR.GenSinhDd`). Under `Mathri.TMD.sinh_tmd`, which only the second
stage needs.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.CR.HypQuick
public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinhCR where
  fn := quickSinhFn QuickHData.H512 Inst.sinh_cr.fn "sinh_cr_full" "mathri_sinh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenSinh.certified"
  sound := quickSinhFn_spec QuickHData.tabOK QuickHData.shortOK Inst.sinh_cr.sound _ _

end Mathri.Sinh.F64.CR.GenSinh
