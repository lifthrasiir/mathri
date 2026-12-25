/-
`mathri_sinh_p5`, the binary64 `sinh` within 32 ulp: one table lookup for each exponential and a cubic
(`Mathri.Sinh.sinhP5Fn`), a polynomial below `1/16` (`Mathri.Sinh.smallFn`), and
`Mathri.Sinh.F64.Inst.sinh_p0` for the other inputs. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P5.Hyp
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.P5.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

/-- The program from `17/256` up. -/
def main : Mathri.IR.Fn1D := sinhP5Fn QuickData.T512 Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p5"

/-- `x` below `2^-27`, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tinyFn Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p5"

def certified : CertifiedSinh where
  fn := smallFn .sinh wH5LoS wH5Hi main tail "mathri_sinh_p5"
  p := 5
  theorem_ := "Mathri.Sinh.F64.P5.GenSinh.certified"
  sound := smallSinh_spec (by norm_num) (sinhP5Fn_spec QuickData.tabOK Inst.sinh_p0.sound _ _)
    (tinySinh_spec Inst.sinh_p0.sound _ _) _

end Mathri.Sinh.F64.P5.GenSinh
