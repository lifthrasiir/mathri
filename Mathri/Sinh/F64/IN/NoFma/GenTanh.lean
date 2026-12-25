/-
`mathri_tanh_in` without FMA: the program of `Mathri.Sinh.F64.IN.GenTanh` on the kernel
`Mathri.Sinh.tqKerNIR`, in front of `Mathri.Sinh.F64.IN.Inst.tanh_inNoFma`, which alone needs the axiom
`Mathri.TMD.tanh_in_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.TanhQuick
public import Mathri.Sinh.F64.Small
public import Mathri.Sinh.F64.TanhTail

@[expose] public section

namespace Mathri.Sinh.F64.IN.NoFma.GenTanh

open Mathri.Sinh Mathri.Sinh.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1DI := tanhInQFn false TanhQuickData.T264 Inst.tanh_inNoFma.fn "tanh_in_nf_full" "mathri_tanh_in"

/-- `x` and its neighbour below `2^-27`, `±[1 - 2^-53, 1]` from 20, then the earlier program. -/
def tail : Mathri.IR.Fn1DI := tanhTailInFn Inst.tanh_inNoFma.fn "tanh_in_nf_full" "mathri_tanh_in"

def certified : CertifiedTanhIn where
  fn := smallInFn .tanhN wQuickLoT wWideHiT main tail "tanh_in_nf_tail" "mathri_tanh_in"
  theorem_ := "Mathri.Sinh.F64.IN.NoFma.GenTanh.certified"
  sound := smallTanhIn_spec rfl (tanhInQFn_spec false TanhQuickData.tabOK TanhQuickData.tabBOK Inst.tanh_inNoFma.sound _ _)
    (tanhTailIn_spec Inst.tanh_inNoFma.sound _ _) _ _

end Mathri.Sinh.F64.IN.NoFma.GenTanh
