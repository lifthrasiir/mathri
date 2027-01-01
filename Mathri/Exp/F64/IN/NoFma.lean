/-
`mathri_exp_in` without FMA: the first stage of `Mathri.Exp.F64.CR.NoFma` with the neighbour test
(`Mathri.Exp.quickENInFn`), and the enclosure over the whole range, `Mathri.Exp.F64.IN.Inst.inNoFma`, as the
slow path, which alone needs the axiom `Mathri.TMD.exp_in_tmd`.
-/
module

public import Mathri.Exp.F64.TinyRest
public import Mathri.Exp.F64.IN.Inst
public import Mathri.Exp.F64.NoFma.QuickFn
public import Mathri.Exp.F64.PnInst

@[expose] public section

namespace Mathri.Exp.F64.IN.NoFma

open Mathri.Exp Mathri.Exp2

def certified : CertifiedExpIn where
  fn := pnEInnFn wTinyIE wPnHiE true (pnEV false PnInst.W) Mathri.Exp2.F64.CR.QuickData.T512 0x0350780000000000#64 IN.Inst.inNoFma.fn "exp_in_nofma_full"
    (Mathri.Exp2.outerIn Mathri.Exp.wTinyIE.toNat Mathri.Exp.wHugeE IN.Inst.inNoFma.fn "exp_in_nofma_rest") "mathri_exp_in"
  theorem_ := "Mathri.Exp.F64.IN.NoFma.certified"
  sound := quickENInFn_spec PnInst.inst (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num) (D := 15 * 2 ^ 43) (by decide)
    (by norm_num) (by norm_num) IN.Inst.inNoFma.sound
    (Mathri.Exp.outerIn_spec IN.Inst.inNoFma.sound _) _ _

end Mathri.Exp.F64.IN.NoFma
