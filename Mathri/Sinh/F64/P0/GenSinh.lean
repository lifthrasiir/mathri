/-
`mathri_sinh_p0`, the faithful binary64 `sinh`: the kernel of `mathri_sinh_cr`'s first stage without its
rounding test, up to 620 (`Mathri.Sinh.sinhP0Fn`), a polynomial below `1/16` (`Mathri.Sinh.smallFn`), and
`Mathri.Sinh.F64.Inst.sinh_p0` for the other inputs. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P0.Hyp
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D := sinhP0Fn true QuickHData.H512 Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p0"

/-- `x` below `2^-27`, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tinyFn Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p0"

def certified : CertifiedSinh where
  fn := smallFn false wQuickLoS wWideHi main tail "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenSinh.certified"
  sound := smallSinh_spec le_rfl
    (sinhP0Fn_spec true QuickHData.tabOK QuickHData.shortOK Inst.sinh_p0.sound _ _)
    (tinySinh_spec Inst.sinh_p0.sound _ _) _

end Mathri.Sinh.F64.P0.GenSinh
