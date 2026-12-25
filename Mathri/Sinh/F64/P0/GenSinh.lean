/-
`mathri_sinh_p0`, the faithful binary64 `sinh`: the kernel of `mathri_sinh_cr`'s first stage without its
rounding test (`Mathri.Sinh.sinhP0Fn`), and `Mathri.Sinh.F64.Inst.sinh_p0` for the other inputs. No
axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinh where
  fn := sinhP0Fn QuickHData.H512 Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenSinh.certified"
  sound := sinhP0Fn_spec QuickHData.tabOK QuickHData.shortOK Inst.sinh_p0.sound _ _

end Mathri.Sinh.F64.P0.GenSinh
