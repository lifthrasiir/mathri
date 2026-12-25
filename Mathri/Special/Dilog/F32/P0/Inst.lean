/-
The faithful binary32 `dilog`, `mathri_dilogf_p0`, with no axiom, on the faithful binary64 `log`
without FMA (`Mathri.Log.F64.Inst.p0NoFma`).
-/
module

public import Mathri.Special.Dilog.F32.P0.Spec
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Dilog.F32.P0.Inst

open Mathri.Log.F64.Inst

def dilogf_p0 : CertifiedDilogf where
  fn := dilogFn p0NoFma.fn.body "mathri_dilogf_p0"
  p := 0
  theorem_ := "Mathri.Special.Dilog.F32.P0.Inst.dilogf_p0"
  sound := dilogFn_spec (n64 := "mathri_log_p0") (body := p0NoFma.fn.body) p0NoFma.sound _

end Mathri.Special.Dilog.F32.P0.Inst
