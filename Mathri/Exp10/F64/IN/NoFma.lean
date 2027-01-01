/-
`mathri_exp10_in` without FMA: the first stage of `Mathri.Exp10.F64.CR.NoFma` with the neighbour test
(`Mathri.Exp10.quick10NInFn`), and the enclosure over the whole range, `Mathri.Exp10.F64.IN.Gen.inNoFma`, as the
slow path, which alone needs the axiom `Mathri.TMD.exp10_in_tmd`.
-/
module

public import Mathri.Exp10.F64.TinyRest
public import Mathri.Exp10.F64.IN.Gen
public import Mathri.Exp10.F64.NoFma.QuickFn
public import Mathri.Exp10.F64.PnInst

@[expose] public section

namespace Mathri.Exp10.F64.IN.NoFma

open Mathri.Exp10 Mathri.Exp2
open Mathri.Exp (pnECRnFn pnEInnFn)

def certified : CertifiedExp10In where
  fn := pnEInnFn wTinyI10 wPnHi10 false (pnTV false quickW10) Mathri.Exp2.F64.CR.QuickData.T512 0x0350800000000000#64 IN.Gen.inNoFma.fn "exp10_in_nofma_full"
    (Mathri.Exp2.outerIn Mathri.Exp10.wTinyI10.toNat Mathri.Exp10.wHuge10 IN.Gen.inNoFma.fn "exp10_in_nofma_rest") "mathri_exp10_in"
  theorem_ := "Mathri.Exp10.F64.IN.NoFma.certified"
  sound := quick10NInFn_spec PnInst.inst (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num) (D := 2 ^ 47) (by decide)
    (by norm_num) (by norm_num) IN.Gen.inNoFma.sound
    (Mathri.Exp10.outerIn_spec IN.Gen.inNoFma.sound _) _ _

end Mathri.Exp10.F64.IN.NoFma
