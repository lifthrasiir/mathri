/-
`mathri_log10p1_p5`, the binary64 `log10(1 + x)` within 2^5 ulp with no axiom
(`Mathri.Log10p1.l10p1m64F_spec`): on `2^-20 ≤ |x| < 2^1022`, `x > -1`, `1 + x = X + T` exactly,
the fast path of `mathri_log_p3` (`Mathri.Log2.F64.PnFn` with the data `PE`, `QE` of
`Mathri.Log2.F64.P3.Data`) on `X`, plus `RN(T/X)`, times `RN(1/ln 10)`; `mathri_log10p1_p0`
elsewhere. `p5NoFma`: the same around the FMA-free fast path of `mathri_log_p3`
(`Mathri.Log2.F64.P3.NoFma.Fn`) and the FMA-free `p0`. Both run in round-to-nearest.
-/
module

public import Mathri.Log10p1.F64.P5.Spec
public import Mathri.Log10p1.F64.P0.Inst
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log2.F64.PnCore
public import Mathri.Log2.F64.P3.NoFma.Core
public import Mathri.Log2.F64.P3.NoFma.Kernel

@[expose] public section

namespace Mathri.Log10p1.F64.P5.Gen

open Mathri.Log10p1 Mathri.Log1p Mathri.Log2

/-- Within `2^5` ulp. -/
def p5 : CertifiedLog10p1 where
  fn := l10p1m64Fn Log2.F64.P3.Data.PE Log2.F64.P3.Data.QE P0.Inst.log10p1_p0.fn.body
    "mathri_log10p1_p5"
  p := 5
  theorem_ := "Mathri.Log10p1.F64.P5.Gen.p5"
  sound := by
    rw [show (l10p1m64Fn Log2.F64.P3.Data.PE Log2.F64.P3.Data.QE P0.Inst.log10p1_p0.fn.body
        "mathri_log10p1_p5").run =
        l10p1m64F (lr64Fast Log2.F64.P3.Data.PE Log2.F64.P3.Data.QE) P0.Inst.log10p1_p0.fn.run
        from funext (l10p1m64Fn_run _ _ (fun _ => rfl) _)]
    refine l10p1m64F_spec (fun X hX hn => ?_) P0.Inst.log10p1_p0.sound
    have := lr64Fast_spec Log2.F64.P3.Data.instE hX hn
    rwa [baseL_false, div_one] at this

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLog10p1 where
  fn := l10p1mn64Fn Log2.F64.P3.Data.PE (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE)
    P0.Inst.log10p1_p0NoFma.fn.body "mathri_log10p1_p5"
  p := 5
  theorem_ := "Mathri.Log10p1.F64.P5.Gen.p5NoFma"
  sound := by
    rw [show (l10p1mn64Fn Log2.F64.P3.Data.PE (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE)
        P0.Inst.log10p1_p0NoFma.fn.body "mathri_log10p1_p5").run =
        l10p1m64F (lr3nFast Log2.F64.P3.Data.PE (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE))
          P0.Inst.log10p1_p0NoFma.fn.run from funext (l10p1mn64Fn_run _ _ (fun _ => rfl) _)]
    refine l10p1m64F_spec (fun X hX hn => ?_) P0.Inst.log10p1_p0NoFma.sound
    have := lr3nFast_spec
      (Log2.F64.P3.Data.instE.ofQc (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE) rfl) rfl
      (by norm_num) (by norm_num [baseLUp]) hX hn
    rwa [baseL_false, div_one] at this

end Mathri.Log10p1.F64.P5.Gen
