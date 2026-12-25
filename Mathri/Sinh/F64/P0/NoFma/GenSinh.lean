/-
`mathri_sinh_p0` without FMA: the program of `Mathri.Sinh.F64.P0.GenSinh` on the kernel
`Mathri.Sinh.wideKerNIR`, in front of `Mathri.Sinh.F64.NoFma.sinh_p0NoFma`. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.NoFma
public import Mathri.Sinh.F64.P0.Hyp
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.P0.NoFma.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D := sinhP0Fn false QuickHData.H512 F64.NoFma.sinh_p0NoFma.fn "sinh_p0_nf_full" "mathri_sinh_p0"

/-- `x` below `2^-27`, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tinyFn F64.NoFma.sinh_p0NoFma.fn "sinh_p0_nf_full" "mathri_sinh_p0"

def certified : CertifiedSinh where
  fn := smallFn .sinh wQuickLoS wWideHi main tail "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.NoFma.GenSinh.certified"
  sound := smallSinh_spec le_rfl
    (sinhP0Fn_spec false QuickHData.tabOK QuickHData.shortOK F64.NoFma.sinh_p0NoFma.sound _ _)
    (tinySinh_spec F64.NoFma.sinh_p0NoFma.sound _ _) _

end Mathri.Sinh.F64.P0.NoFma.GenSinh
