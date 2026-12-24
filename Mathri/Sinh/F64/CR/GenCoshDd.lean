/-
`mathri_cosh_cr_dd`: the correctly rounded binary64 `cosh` on a double-double kernel
(`Mathri.Sinh.F64.CR.Inst.cosh_cr`), which `mathri_cosh_cr` calls when its first stage fails and off its
range (`Mathri.Sinh.F64.CR.GenCosh`): a work version, for tests and measurements. Axiom:
`Mathri.TMD.cosh_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenCoshDd

open Mathri.Sinh

def certified : CertifiedCoshCR where
  fn := { Inst.cosh_cr.fn with name := "mathri_cosh_cr_dd" }
  theorem_ := "Mathri.Sinh.F64.CR.GenCoshDd.certified"
  sound := Inst.cosh_cr.sound

end Mathri.Sinh.F64.CR.GenCoshDd
