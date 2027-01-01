/-
`mathri_exp2_in` without FMA: the first stage of `Mathri.Exp2.F64.CR.NoFma` with the neighbour test
(`Mathri.Exp2.quickNInFn`), and the enclosure over the whole range, `Mathri.Exp2.F64.IN.Gen.inNoFma`, as the
slow path, which alone needs the axiom `Mathri.TMD.exp2_in_tmd`.
-/
module

public import Mathri.Exp2.F64.TinyRest
public import Mathri.Exp2.F64.IN.Gen
public import Mathri.Exp2.F64.NoFma.QuickFn
public import Mathri.Exp2.F64.PnInst

@[expose] public section

namespace Mathri.Exp2.F64.IN.NoFma

open Mathri.Exp2

def certified : CertifiedExp2In where
  fn := quickNInFn Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickData.T512 0x0350780000000000#64 IN.Gen.inNoFma.fn "exp2_in_nofma_full"
    (Mathri.Exp2.outerIn Mathri.Exp2.wTinyI2.toNat Mathri.Exp2.wHuge2 IN.Gen.inNoFma.fn "exp2_in_nofma_rest") "mathri_exp2_in"
  theorem_ := "Mathri.Exp2.F64.IN.NoFma.certified"
  sound := quickNInFn_spec PnInst.inst Mathri.Real.ln2_mem (by unfold Mathri.Real.ln2Hi; norm_num)
    (by norm_num [abs_le]) (by norm_num) (D := 15 * 2 ^ 43) (by decide)
    (by norm_num) (by norm_num) IN.Gen.inNoFma.sound
    (Mathri.Exp2.outerIn_spec IN.Gen.inNoFma.sound _) _ _

end Mathri.Exp2.F64.IN.NoFma
