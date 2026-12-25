/-
`mathri_tanh_p0` without FMA: the program of `Mathri.Sinh.F64.P0.GenTanhTab` on the kernel
`Mathri.Sinh.tqKerNIR`, in front of `Mathri.Sinh.F64.NoFma.tanh_p0NoFma`. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.NoFma
public import Mathri.Sinh.F64.P0.TanhQuick
public import Mathri.Sinh.F64.Small
public import Mathri.Sinh.F64.TanhTail

@[expose] public section

namespace Mathri.Sinh.F64.P0.NoFma.GenTanh

open Mathri.Sinh Mathri.Sinh.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D :=
  tanhP0QFn false TanhQuickData.T264 F64.NoFma.tanh_p0NoFma.fn "tanh_p0_nf_full" "mathri_tanh_p0"

/-- `x` below `2^-27`, `±1` from 20, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tanhTailFn F64.NoFma.tanh_p0NoFma.fn "tanh_p0_nf_full" "mathri_tanh_p0"

def certified : CertifiedTanh where
  fn := smallFn .tanhN wQuickLoT wWideHiT main tail "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.NoFma.GenTanh.certified"
  sound := smallTanh_spec rfl le_rfl (tanhP0QFn_spec false TanhQuickData.tabOK TanhQuickData.tabBOK F64.NoFma.tanh_p0NoFma.sound _ _)
    (tanhTail_spec le_rfl F64.NoFma.tanh_p0NoFma.sound _ _) _

end Mathri.Sinh.F64.P0.NoFma.GenTanh
