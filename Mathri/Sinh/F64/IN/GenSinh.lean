/-
`mathri_sinh_in`, the strict enclosure of the binary64 `sinh`: the kernel of `mathri_sinh_cr`'s first
stage with the neighbour test (`Mathri.Sinh.sinhInQFn`), and `Mathri.Sinh.F64.IN.Inst.sinh_in` as the slow
path, which alone needs the axiom `Mathri.TMD.sinh_in_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.IN.Hyp
public import Mathri.Sinh.F64.IN.Inst

@[expose] public section

namespace Mathri.Sinh.F64.IN.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinhIn where
  fn := sinhInQFn QuickHData.H512 Inst.sinh_in.fn "sinh_in_full" "mathri_sinh_in"
  theorem_ := "Mathri.Sinh.F64.IN.GenSinh.certified"
  sound := sinhInQFn_spec QuickHData.tabOK QuickHData.shortOK Inst.sinh_in.sound _ _

end Mathri.Sinh.F64.IN.GenSinh
