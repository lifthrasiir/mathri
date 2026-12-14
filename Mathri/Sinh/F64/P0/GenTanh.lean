/-
`mathri_tanh_p0` with one division: the binary64 `tanh` of `Mathri.Sinh.F64.P0.TanhFn` on the
binary64 `exp`'s kernel (`Mathri.Exp.F64.Inst.E`), faithful with no axiom. The program needs FMA.
-/
module

public import Mathri.Sinh.F64.P0.TanhSpec
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenTanh

open Mathri.Sinh

/-- The faithful `tanh` with one division. -/
def tanh_p0 : CertifiedTanh where
  fn := tanhP0Fn64 Mathri.Exp.F64.Inst.E "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenTanh.tanh_p0"
  sound := tanhP0Fn64_spec Mathri.Exp.F64.Inst.inst _

end Mathri.Sinh.F64.P0.GenTanh
