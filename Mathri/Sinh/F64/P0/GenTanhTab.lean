/-
`mathri_tanh_p0`, the faithful binary64 `tanh`: the kernel of `mathri_tanh_cr`'s first stage without
its rounding test (`Mathri.Sinh.tanhP0QFn`), and `Mathri.Sinh.F64.P0.GenTanh.tanh_p0` for the other
inputs. No axiom.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P0.TanhQuick

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenTanhTab

open Mathri.Sinh Mathri.Sinh.F64.CR

def certified : CertifiedTanh where
  fn := tanhP0QFn TanhQuickData.T192 GenTanh.tanh_p0.fn "tanh_p0_full" "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenTanhTab.certified"
  sound := tanhP0QFn_spec TanhQuickData.tabOK GenTanh.tanh_p0.sound _ _

end Mathri.Sinh.F64.P0.GenTanhTab
