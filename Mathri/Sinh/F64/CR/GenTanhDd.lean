/-
`mathri_tanh_cr_dd`: the correctly rounded binary64 `tanh` on a double-double kernel
(`Mathri.Sinh.F64.CR.Inst.tanh_cr`), which `mathri_tanh_cr` calls when its first stage fails and off its
range (`Mathri.Sinh.F64.CR.GenTanh`): a work version, for tests and measurements. Axiom:
`Mathri.TMD.tanh_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenTanhDd

open Mathri.Sinh

def certified : CertifiedTanhCR where
  fn := { Inst.tanh_cr.fn with name := "mathri_tanh_cr_dd" }
  theorem_ := "Mathri.Sinh.F64.CR.GenTanhDd.certified"
  sound := Inst.tanh_cr.sound

end Mathri.Sinh.F64.CR.GenTanhDd
