/-
`mathri_log10p1_p28`, the binary64 `log10(1 + x)` within 2^28 ulp with no axiom
(`Mathri.Log10p1.l10p1_64F_spec`): on `2^-20 ≤ |x| < 2^1022`, `x > -1`, the fast path of
`mathri_log_p26` (`Mathri.Log2.F64.PnFn` with the data `PE`, `QE` of `Mathri.Log2.F64.P26.Data`)
on `RN(1 + x)` (the program of `Mathri.Log1p.F64.PnFn`) times `RN(1/ln 10)`, and
`mathri_log10p1_p0` elsewhere. `p28NoFma`: the same around the FMA-free fast path of
`mathri_log_p26` and the FMA-free `p0`. Both run in round-to-nearest.
-/
module

public import Mathri.Log10p1.F64.PnSpec
public import Mathri.Log10p1.F64.P0.Inst
public import Mathri.Log2.F64.P26.Data
public import Mathri.Log2.F64.PnCore
public import Mathri.Log2.F64.P26.NoFma
public import Mathri.Log2.F64.NoFma.PnInst

@[expose] public section

namespace Mathri.Log10p1.F64.P28.Gen

open Mathri.Log10p1 Mathri.Log1p Mathri.Log2
open Mathri.F64 (d64)

/-- Within `2^28` ulp. -/
def p28 : CertifiedLog10p1 where
  fn := l10p1_64Fn F64.P26.Data.PE F64.P26.Data.QE P0.Inst.log10p1_p0.fn.body
    "mathri_log10p1_p28"
  p := 28
  theorem_ := "Mathri.Log10p1.F64.P28.Gen.p28"
  sound := by
    rw [show (l10p1_64Fn F64.P26.Data.PE F64.P26.Data.QE P0.Inst.log10p1_p0.fn.body
        "mathri_log10p1_p28").run =
        l1p64F (fun X => lr64Fast F64.P26.Data.PE F64.P26.Data.QE X * d64 wInvLn10D)
        P0.Inst.log10p1_p0.fn.run from funext (l10p1_64Fn_run _ _ (fun _ => rfl) _)]
    refine l10p1_64F_spec (fun X hX hn => ?_) P0.Inst.log10p1_p0.sound
    have := lr64Fast_spec F64.P26.Data.instE hX hn
    rwa [baseL_false, div_one] at this

/-- Within `2^28` ulp, without FMA. -/
def p28NoFma : CertifiedLog10p1 where
  fn := l10p1n64Fn F64.P26.Data.PE (lrq2n _ _ _ _ F64.P26.Data.okE)
    P0.Inst.log10p1_p0NoFma.fn.body "mathri_log10p1_p28"
  p := 28
  theorem_ := "Mathri.Log10p1.F64.P28.Gen.p28NoFma"
  sound := by
    rw [show (l10p1n64Fn F64.P26.Data.PE (lrq2n _ _ _ _ F64.P26.Data.okE)
        P0.Inst.log10p1_p0NoFma.fn.body "mathri_log10p1_p28").run =
        l1p64F (fun X => lr64nFast F64.P26.Data.PE (lrq2n _ _ _ _ F64.P26.Data.okE) X *
          d64 wInvLn10D) P0.Inst.log10p1_p0NoFma.fn.run from
        funext (l10p1n64Fn_run _ _ (fun _ => rfl) _)]
    refine l10p1_64F_spec (fun X hX hn => ?_) P0.Inst.log10p1_p0NoFma.sound
    have := lr64nFast_spec (F64.P26.Data.instE.ofQc (lrq2n _ _ _ _ F64.P26.Data.okE) rfl)
      (by norm_num [baseLUp]) hX hn
    rwa [baseL_false, div_one] at this

end Mathri.Log10p1.F64.P28.Gen
