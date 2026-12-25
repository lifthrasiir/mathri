/-
`mathri_exp10_cr` without FMA: a first stage in plain binary64 with a rounding test
(`Mathri.Exp10.quick10NFn`), and the program on a double-double kernel, `Mathri.Exp10.F64.CR.Gen.crNoFma`, as the slow
path, which alone needs the axiom `Mathri.TMD.exp10_tmd`.
-/
module

public import Mathri.Exp10.F64.TinyRest
public import Mathri.Exp10.F64.CR.Gen
public import Mathri.Exp10.F64.NoFma.QuickFn
public import Mathri.Exp10.F64.PnInst

@[expose] public section

namespace Mathri.Exp10.F64.CR.NoFma

open Mathri.Exp10 Mathri.Exp2
open Mathri.Exp (pnECRnFn pnEInnFn)

def cr : CertifiedExp10CR where
  fn := pnECRnFn wQuickLo10 wNbrHi10 false (pnTV false quickW10) Mathri.Exp2.F64.CR.QuickData.T512 0x3ff0380000000000 CR.Gen.crNoFma.fn "exp10_cr_nofma_full"
    (Mathri.Exp2.tinyCR Mathri.Exp10.wTiny10 CR.Gen.crNoFma.fn "exp10_cr_nofma_rest") "mathri_exp10_cr"
  theorem_ := "Mathri.Exp10.F64.CR.NoFma.cr"
  sound := quick10NFn_spec PnInst.inst (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num) (c := 28 / 2 ^ 11) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) CR.Gen.crNoFma.sound
    (Mathri.Exp10.tinyCR_spec CR.Gen.crNoFma.sound _) _ _

end Mathri.Exp10.F64.CR.NoFma
