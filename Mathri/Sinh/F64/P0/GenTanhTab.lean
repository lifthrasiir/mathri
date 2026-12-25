/-
`mathri_tanh_p0`, the faithful binary64 `tanh`: the kernel of `mathri_tanh_cr`'s first stage without
its rounding test (`Mathri.Sinh.tanhP0QFn`), a polynomial below `1/16` (`Mathri.Sinh.smallFn`), and
`Mathri.Sinh.F64.P0.GenTanh.tanh_p0` for the other inputs. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P0.TanhQuick
public import Mathri.Sinh.F64.Small
public import Mathri.Sinh.F64.TanhTail

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenTanhTab

open Mathri.Sinh Mathri.Sinh.F64.CR

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D :=
  tanhP0QFn true TanhQuickData.T264 GenTanh.tanh_p0.fn "tanh_p0_full" "mathri_tanh_p0"

/-- `x` below `2^-27`, `±1` from 20, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tanhTailFn GenTanh.tanh_p0.fn "tanh_p0_full" "mathri_tanh_p0"

def certified : CertifiedTanh where
  fn := smallFn .tanh wQuickLoT wWideHiT main tail "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenTanhTab.certified"
  sound := smallTanh_spec rfl le_rfl (tanhP0QFn_spec true TanhQuickData.tabOK TanhQuickData.tabBOK GenTanh.tanh_p0.sound _ _)
    (tanhTail_spec le_rfl GenTanh.tanh_p0.sound _ _) _

end Mathri.Sinh.F64.P0.GenTanhTab
