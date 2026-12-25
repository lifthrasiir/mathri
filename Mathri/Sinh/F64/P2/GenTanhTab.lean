/-
`mathri_tanh_p2_tab`, the binary64 `tanh` within 4 ulp: the table of `mathri_tanh_cr`'s first stage and
one quotient (`Mathri.Sinh.tanhP2TabFn`), a polynomial below `1/16` (`Mathri.Sinh.smallFn`), and
`Mathri.Sinh.F64.P2.Inst.tanh_p2` for the other inputs. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.P2.Inst
public import Mathri.Sinh.F64.P2.TanhTab
public import Mathri.Sinh.F64.Small
public import Mathri.Sinh.F64.TanhTail

@[expose] public section

namespace Mathri.Sinh.F64.P2.GenTanhTab

open Mathri.Sinh Mathri.Sinh.F64.CR

theorem tlOK : tqTlOK TanhQuickData.T264 = true := by decide +kernel

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D :=
  tanhP2TabFn TanhQuickData.T264 P2.Inst.tanh_p2.fn "tanh_p2_full" "mathri_tanh_p2_tab"

/-- `x` below `2^-27`, `±1` from 20, then the earlier program. -/
def tail : Mathri.IR.Fn1D := tanhTailFn P2.Inst.tanh_p2.fn "tanh_p2_full" "mathri_tanh_p2_tab"

def certified : CertifiedTanh where
  fn := smallFn .tanh wQuickLoT wWideHiT main tail "mathri_tanh_p2_tab"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.GenTanhTab.certified"
  sound := smallTanh_spec rfl (by norm_num)
    (tanhP2TabFn_spec TanhQuickData.tabOK TanhQuickData.tabBOK tlOK P2.Inst.tanh_p2.sound _ _)
    (tanhTail_spec (show (0 : ℤ) ≤ 2 by norm_num) P2.Inst.tanh_p2.sound _ _) _

end Mathri.Sinh.F64.P2.GenTanhTab
