/-
`mathri_exp_in`, the strict enclosure of the binary64 `exp`: the kernel of `mathri_exp_cr`'s first
stage with the neighbour test (`Mathri.Exp.quickEInFn`), and `Mathri.Exp.F64.IN.Inst.full` as the slow
path, which alone needs the axiom `Mathri.TMD.exp_in_tmd`.
-/
module

public import Mathri.Exp.F64.TinyRest
public import Mathri.Exp.F64.IN.Inst
public import Mathri.Exp.F64.IN.Quick
public import Mathri.Exp2.F64.CR.QuickData

@[expose] public section

namespace Mathri.Exp.F64.IN.Gen

open Mathri.Exp Mathri.Exp2.F64.CR

def certified : CertifiedExpIn where
  fn := quickEInFn QuickData.T512 Inst.full.fn "exp_in_full"
    (Mathri.Exp2.outerIn Mathri.Exp.wTinyIE.toNat Mathri.Exp.wHugeE Inst.full.fn "exp_in_rest") "mathri_exp_in"
  theorem_ := "Mathri.Exp.F64.IN.Gen.certified"
  sound := quickEInFn_spec QuickData.tabOK Inst.full.sound
    (Mathri.Exp.outerIn_spec Inst.full.sound _) _ _

end Mathri.Exp.F64.IN.Gen
