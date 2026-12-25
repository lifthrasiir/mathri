/-
`mathri_exp2_cr` without FMA: a first stage in plain binary64 with a rounding test
(`Mathri.Exp2.quickNFn`), and the program on a double-double kernel, `Mathri.Exp2.F64.Inst.crNoFma`, as the slow
path, which alone needs the axiom `Mathri.TMD.exp2_tmd`.
-/
module

public import Mathri.Exp2.F64.TinyRest
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.NoFma.QuickFn
public import Mathri.Exp2.F64.PnInst

@[expose] public section

namespace Mathri.Exp2.F64.CR.NoFma

open Mathri.Exp2

def cr : CertifiedExp2CR where
  fn := quickNFn Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickData.T512 0x3ff0320000000000 Inst.crNoFma.fn "exp2_cr_nofma_full"
    (Mathri.Exp2.tinyCR Mathri.Exp2.wTiny2 Inst.crNoFma.fn "exp2_cr_nofma_rest") "mathri_exp2_cr"
  theorem_ := "Mathri.Exp2.F64.CR.NoFma.cr"
  sound := quickNFn_spec PnInst.inst Mathri.Real.ln2_mem (by unfold Mathri.Real.ln2Hi; norm_num)
    (by norm_num [abs_le]) (by norm_num) (c := 25 / 2 ^ 11) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) Inst.crNoFma.sound
    (Mathri.Exp2.tinyCR_spec Inst.crNoFma.sound _) _ _

end Mathri.Exp2.F64.CR.NoFma
