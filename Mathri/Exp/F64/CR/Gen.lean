/-
`mathri_exp_cr`: the correctly rounded binary64 `exp` in two stages (`Mathri.Exp.quickEFn`), the
second of which is the program on a double-double kernel (`Mathri.Exp.F64.Inst.cr`, by itself the work version
`Mathri.Exp.F64.CR.GenDd`). Under
`Mathri.TMD.exp_tmd`, which only the second stage needs.
-/
module

public import Mathri.Exp.F64.TinyRest
public import Mathri.Exp.F64.CR.Quick
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickData

@[expose] public section

namespace Mathri.Exp.F64.CR.Gen

open Mathri.Exp Mathri.Exp2.F64.CR

def certified : CertifiedExpCR where
  fn := quickEFn QuickData.T512 Inst.cr.fn "exp_cr_full"
    (Mathri.Exp2.tinyCR Mathri.Exp.wTinyE Inst.cr.fn "exp_cr_rest") "mathri_exp_cr"
  theorem_ := "Mathri.Exp.F64.CR.Gen.certified"
  sound := quickEFn_spec QuickData.tabOK Inst.cr.sound
    (Mathri.Exp.tinyCR_spec Inst.cr.sound _) _ _

end Mathri.Exp.F64.CR.Gen
