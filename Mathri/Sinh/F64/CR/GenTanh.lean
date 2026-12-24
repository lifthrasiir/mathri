/-
`mathri_tanh_cr`: the correctly rounded binary64 `tanh` in two stages (`Mathri.Sinh.tqFn`), the second
of which is the program on a double-double kernel (`Mathri.Sinh.F64.CR.Inst.tanh_cr`, by itself the
work version `Mathri.Sinh.F64.CR.GenTanhDd`). Under `Mathri.TMD.tanh_tmd`, which only the second stage
needs.
-/
module

public import Mathri.Sinh.F64.CR.Inst
public import Mathri.Sinh.F64.CR.TanhQuick
public import Mathri.Sinh.F64.CR.TanhQuickData

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenTanh

open Mathri.Sinh

def certified : CertifiedTanhCR where
  fn := tqFn TanhQuickData.T192 Inst.tanh_cr.fn "tanh_cr_full" "mathri_tanh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenTanh.certified"
  sound := tqFn_spec TanhQuickData.tabOK Inst.tanh_cr.sound _ _

end Mathri.Sinh.F64.CR.GenTanh
