/-
`mathri_exp_cr_dd`: the correctly rounded binary64 `exp` on a double-double kernel
(`Mathri.Exp.F64.Inst.cr`), which `mathri_exp_cr` calls when its first stage fails
(`Mathri.Exp.F64.CR.Gen`): a work version, for tests and measurements. Axiom: `Mathri.TMD.exp_tmd`.
-/
module

public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Exp.F64.CR.GenDd

open Mathri.Exp

def certified : CertifiedExpCR where
  fn := { Inst.cr.fn with name := "mathri_exp_cr_dd" }
  theorem_ := "Mathri.Exp.F64.CR.GenDd.certified"
  sound := Inst.cr.sound

end Mathri.Exp.F64.CR.GenDd
