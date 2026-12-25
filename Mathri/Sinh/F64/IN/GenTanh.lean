/-
`mathri_tanh_in`, the strict enclosure of the binary64 `tanh`: the kernel of `mathri_tanh_cr`'s first
stage with the neighbour test (`Mathri.Sinh.tanhInQFn`), and `Mathri.Sinh.F64.IN.Inst.tanh_in` as the
slow path, which alone needs the axiom `Mathri.TMD.tanh_in_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.TanhQuick

@[expose] public section

namespace Mathri.Sinh.F64.IN.GenTanh

open Mathri.Sinh Mathri.Sinh.F64.CR

def certified : CertifiedTanhIn where
  fn := tanhInQFn TanhQuickData.T192 Inst.tanh_in.fn "tanh_in_full" "mathri_tanh_in"
  theorem_ := "Mathri.Sinh.F64.IN.GenTanh.certified"
  sound := tanhInQFn_spec TanhQuickData.tabOK Inst.tanh_in.sound _ _

end Mathri.Sinh.F64.IN.GenTanh
