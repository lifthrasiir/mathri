/-
`mathri_exp2_cr`: the correctly rounded binary64 `exp2` in two stages (`Mathri.Exp2.quickFn`), the
second of which is the program on a double-double kernel (`Mathri.Exp2.F64.Inst.cr`, by itself the work version
`Mathri.Exp2.F64.CR.GenDd`). Under
`Mathri.TMD.exp2_tmd`, which only the second stage needs.
-/
module

public import Mathri.Exp2.F64.TinyRest
public import Mathri.Exp2.F64.CR.Quick
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2.F64.CR.Gen

open Mathri.Exp2

def certified : CertifiedExp2CR where
  fn := quickFn QuickData.C QuickData.T512 Inst.cr.fn "exp2_cr_full"
    (Mathri.Exp2.tinyCR Mathri.Exp2.wTiny2 Inst.cr.fn "exp2_cr_rest") "mathri_exp2_cr"
  theorem_ := "Mathri.Exp2.F64.CR.Gen.certified"
  sound := quickFn_spec QuickData.inst Inst.cr.sound
    (Mathri.Exp2.tinyCR_spec Inst.cr.sound _) _ _

end Mathri.Exp2.F64.CR.Gen
