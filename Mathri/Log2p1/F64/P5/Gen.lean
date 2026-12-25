/-
`mathri_log2p1_p5`, the binary64 `log2(1 + x)` within 2^5 ulp with no axiom
(`Mathri.Log2p1.l2p5F_spec`): on `2^-20 ≤ |x| < 2^1022`, `x > -1`, the fast path of
`mathri_log2_p3` (`Mathri.Log2.F64.PnFn` with the data `P2`, `Q2` of `Mathri.Log2.F64.P3.Data`) on
`X`, `X + T = 1 + x`, plus `RN(T/X)·RN(1/log 2)` (`Mathri.Log2p1.F64.P5.Fn`), and
`mathri_log2p1_p0` elsewhere. `p5NoFma`: the same around the FMA-free fast path of `mathri_log2_p3`
(`Mathri.Log2.lr3nFast`) and the FMA-free `p0`. Both run in round-to-nearest.
-/
module

public import Mathri.Log2p1.F64.P5.Spec
public import Mathri.Log2p1.F64.P0.Inst
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log2.F64.PnCore
public import Mathri.Log2.F64.P3.NoFma.Core
public import Mathri.Log2.F64.P3.NoFma.Kernel

@[expose] public section

namespace Mathri.Log2p1.F64.P5.Gen

open Mathri.Log2p1 Mathri.Log2

/-- Within `2^5` ulp. -/
def p5 : CertifiedLog2p1 where
  fn := l2p5Fn false (lr64FastIR F64.P3.Data.P2 F64.P3.Data.Q2) P0.Inst.certified.fn.body
    "mathri_log2p1_p5"
  p := 5
  theorem_ := "Mathri.Log2p1.F64.P5.Gen.p5"
  sound := by
    rw [show (l2p5Fn false (lr64FastIR F64.P3.Data.P2 F64.P3.Data.Q2) P0.Inst.certified.fn.body
        "mathri_log2p1_p5").run = l2p5F false (lr64Fast F64.P3.Data.P2 F64.P3.Data.Q2)
        P0.Inst.certified.fn.run from
      funext (l2p5Fn_run false (fun pool X ρ => lr64FastIR_evalP _ _ pool X ρ) (fun _ => rfl) _)]
    exact l2p5F_spec false (fun X hX hn => lr64Fast_spec F64.P3.Data.inst2 hX hn)
      P0.Inst.certified.sound

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLog2p1 where
  fn := l2p5Fn true (lr3nFastIR F64.P3.Data.P2 (lrq5n _ _ _ _ _ _ _ _ _ _ F64.P3.Data.ok2))
    P0.Inst.noFma.fn.body "mathri_log2p1_p5"
  p := 5
  theorem_ := "Mathri.Log2p1.F64.P5.Gen.p5NoFma"
  sound := by
    rw [show (l2p5Fn true (lr3nFastIR F64.P3.Data.P2 (lrq5n _ _ _ _ _ _ _ _ _ _ F64.P3.Data.ok2))
        P0.Inst.noFma.fn.body "mathri_log2p1_p5").run =
        l2p5F true (lr3nFast F64.P3.Data.P2 (lrq5n _ _ _ _ _ _ _ _ _ _ F64.P3.Data.ok2))
        P0.Inst.noFma.fn.run from
      funext (l2p5Fn_run true (fun pool X ρ => lr3nFastIR_evalP _ _ pool X ρ) (fun _ => rfl) _)]
    exact l2p5F_spec true (fun X hX hn =>
      lr3nFast_spec (F64.P3.Data.inst2.ofQc (lrq5n _ _ _ _ _ _ _ _ _ _ F64.P3.Data.ok2) rfl) rfl
        (by norm_num) (by norm_num [baseLUp]) hX hn) P0.Inst.noFma.sound

end Mathri.Log2p1.F64.P5.Gen
