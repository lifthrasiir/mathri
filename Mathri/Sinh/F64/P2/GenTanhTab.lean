/-
`mathri_tanh_p2_tab`, the binary64 `tanh` within 4 ulp: the table of `mathri_tanh_cr`'s first stage and
one quotient (`Mathri.Sinh.tanhP2TabFn`), a polynomial below `1/16` (`Mathri.Sinh.smallFn`), and
`Mathri.Sinh.F64.P0.GenTanh.tanh_p0` for the other inputs. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P2.TanhTab
public import Mathri.Sinh.F64.Small

@[expose] public section

namespace Mathri.Sinh.F64.P2.GenTanhTab

open Mathri.Sinh Mathri.Sinh.F64.CR

theorem tlOK : tqTlOK TanhQuickData.T192 = true := by decide +kernel

/-- The program from `1/16` up. -/
def main : Mathri.IR.Fn1D :=
  tanhP2TabFn TanhQuickData.T192 P0.GenTanh.tanh_p0.fn "tanh_p0_full" "mathri_tanh_p2_tab"

def certified : CertifiedTanh where
  fn := smallFn true wQuickLoT wQuickHiT main P0.GenTanh.tanh_p0.fn "tanh_p0_full"
    "mathri_tanh_p2_tab"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.GenTanhTab.certified"
  sound := smallTanh_spec (by norm_num)
    (tanhP2TabFn_spec TanhQuickData.tabOK tlOK P0.GenTanh.tanh_p0.sound _ _) P0.GenTanh.tanh_p0.sound _ _

end Mathri.Sinh.F64.P2.GenTanhTab
