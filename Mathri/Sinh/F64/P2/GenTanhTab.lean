/-
`mathri_tanh_p2_tab`, the binary64 `tanh` within 4 ulp: the table of `mathri_tanh_cr`'s first stage and
one quotient (`Mathri.Sinh.tanhP2TabFn`), and `Mathri.Sinh.F64.P0.GenTanh.tanh_p0` for the other
inputs. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P2.TanhTab

@[expose] public section

namespace Mathri.Sinh.F64.P2.GenTanhTab

open Mathri.Sinh Mathri.Sinh.F64.CR

theorem tlOK : tqTlOK TanhQuickData.T192 = true := by decide +kernel

def certified : CertifiedTanh where
  fn := tanhP2TabFn TanhQuickData.T192 P0.GenTanh.tanh_p0.fn "tanh_p0_full" "mathri_tanh_p2_tab"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.GenTanhTab.certified"
  sound := tanhP2TabFn_spec TanhQuickData.tabOK tlOK P0.GenTanh.tanh_p0.sound _ _

end Mathri.Sinh.F64.P2.GenTanhTab
