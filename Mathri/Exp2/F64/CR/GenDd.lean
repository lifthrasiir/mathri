/-
`mathri_exp2_cr_dd`: the correctly rounded binary64 `exp2` on a double-double kernel
(`Mathri.Exp2.F64.Inst.cr`), which `mathri_exp2_cr` calls when its first stage fails
(`Mathri.Exp2.F64.CR.Gen`): a work version, for tests and measurements. Axiom: `Mathri.TMD.exp2_tmd`.
-/
module

public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2.F64.CR.GenDd

open Mathri.Exp2

def certified : CertifiedExp2CR where
  fn := { Inst.cr.fn with name := "mathri_exp2_cr_dd" }
  theorem_ := "Mathri.Exp2.F64.CR.GenDd.certified"
  sound := Inst.cr.sound

end Mathri.Exp2.F64.CR.GenDd
