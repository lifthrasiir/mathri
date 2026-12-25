/-
`mathri_exp_cr` without FMA: a first stage in plain binary64 with a rounding test
(`Mathri.Exp.quickENFn`), and the program on a double-double kernel, `Mathri.Exp.F64.Inst.crNoFma`, as the slow
path, which alone needs the axiom `Mathri.TMD.exp_tmd`.
-/
module

public import Mathri.Exp.F64.TinyRest
public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.NoFma.QuickFn
public import Mathri.Exp.F64.PnInst

@[expose] public section

namespace Mathri.Exp.F64.CR.NoFma

open Mathri.Exp Mathri.Exp2

def cr : CertifiedExpCR where
  fn := pnECRnFn wQuickLo wNbrHiE true (pnEV false PnInst.W) Mathri.Exp2.F64.CR.QuickData.T512 0x3ff0320000000000 Inst.crNoFma.fn "exp_cr_nofma_full"
    (Mathri.Exp2.tinyCR Mathri.Exp.wTinyE Inst.crNoFma.fn "exp_cr_nofma_rest") "mathri_exp_cr"
  theorem_ := "Mathri.Exp.F64.CR.NoFma.cr"
  sound := quickENFn_spec PnInst.inst (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num) (c := 25 / 2 ^ 11) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) Inst.crNoFma.sound
    (Mathri.Exp.tinyCR_spec Inst.crNoFma.sound _) _ _

end Mathri.Exp.F64.CR.NoFma
