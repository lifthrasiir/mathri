/-
`mathri_sinh_in` without FMA: the program of `Mathri.Sinh.F64.IN.GenSinh` on the kernel
`Mathri.Sinh.wideKerNIR`, in front of `Mathri.Sinh.F64.IN.Inst.sinh_inNoFma`, which alone needs the axiom
`Mathri.TMD.sinh_in_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.IN.Hyp
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.Outer
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.IN.NoFma.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1DI := sinhInQFn false QuickHData.H512 Inst.sinh_inNoFma.fn "sinh_in_nf_full" "mathri_sinh_in"

/-- The ends at once below `2^-27` and from 712 up, then the earlier program. -/
def tail : Mathri.IR.Fn1DI := sinhOuterFn Inst.sinh_inNoFma.fn "sinh_in_nf_full" "mathri_sinh_in"

def certified : CertifiedSinhIn where
  fn := smallInFn .sinh wQuickLoS wWideHi main tail "sinh_in_nf_tail" "mathri_sinh_in"
  theorem_ := "Mathri.Sinh.F64.IN.NoFma.GenSinh.certified"
  sound := smallSinhIn_spec (sinhInQFn_spec false QuickHData.tabOK QuickHData.shortOK Inst.sinh_inNoFma.sound _ _)
    (sinhOuterFn_spec Inst.sinh_inNoFma.sound _ _) _ _

end Mathri.Sinh.F64.IN.NoFma.GenSinh
