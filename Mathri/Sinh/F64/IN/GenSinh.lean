/-
`mathri_sinh_in`, the strict enclosure of the binary64 `sinh`: the kernel of `mathri_sinh_cr`'s first
stage with the neighbour test (`Mathri.Sinh.sinhInQFn`), a polynomial with that test below `1/16`
(`Mathri.Sinh.smallInFn`), and `Mathri.Sinh.F64.IN.Inst.sinh_in` as the slow
path, which alone needs the axiom `Mathri.TMD.sinh_in_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.IN.Hyp
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.Outer
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.IN.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1DI := sinhInQFn true QuickHData.H512 Inst.sinh_in.fn "sinh_in_full" "mathri_sinh_in"

/-- The ends at once below `2^-27` and from 712 up, then the earlier program. -/
def tail : Mathri.IR.Fn1DI := sinhOuterFn Inst.sinh_in.fn "sinh_in_full" "mathri_sinh_in"

def certified : CertifiedSinhIn where
  fn := smallInFn .sinh wQuickLoS wWideHi main tail "sinh_in_tail" "mathri_sinh_in"
  theorem_ := "Mathri.Sinh.F64.IN.GenSinh.certified"
  sound := smallSinhIn_spec (sinhInQFn_spec true QuickHData.tabOK QuickHData.shortOK Inst.sinh_in.sound _ _)
    (sinhOuterFn_spec Inst.sinh_in.sound _ _) _ _

end Mathri.Sinh.F64.IN.GenSinh
