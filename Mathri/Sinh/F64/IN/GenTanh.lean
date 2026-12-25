/-
`mathri_tanh_in`, the strict enclosure of the binary64 `tanh`: the kernel of `mathri_tanh_cr`'s first
stage with the neighbour test (`Mathri.Sinh.tanhInQFn`), a polynomial with that test below `1/16`
(`Mathri.Sinh.smallInFn`), and `Mathri.Sinh.F64.IN.Inst.tanh_in` as the
slow path, which alone needs the axiom `Mathri.TMD.tanh_in_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.TanhQuick
public import Mathri.Sinh.F64.Small
public import Mathri.Sinh.F64.TanhTail

@[expose] public section

namespace Mathri.Sinh.F64.IN.GenTanh

open Mathri.Sinh Mathri.Sinh.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1DI := tanhInQFn true TanhQuickData.T264 Inst.tanh_in.fn "tanh_in_full" "mathri_tanh_in"

/-- `x` and its neighbour below `2^-27`, `±[1 - 2^-53, 1]` from 20, then the earlier program. -/
def tail : Mathri.IR.Fn1DI := tanhTailInFn Inst.tanh_in.fn "tanh_in_full" "mathri_tanh_in"

def certified : CertifiedTanhIn where
  fn := smallInFn .tanh wQuickLoT wWideHiT main tail "tanh_in_tail" "mathri_tanh_in"
  theorem_ := "Mathri.Sinh.F64.IN.GenTanh.certified"
  sound := smallTanhIn_spec rfl (tanhInQFn_spec true TanhQuickData.tabOK TanhQuickData.tabBOK Inst.tanh_in.sound _ _)
    (tanhTailIn_spec Inst.tanh_in.sound _ _) _ _

end Mathri.Sinh.F64.IN.GenTanh
