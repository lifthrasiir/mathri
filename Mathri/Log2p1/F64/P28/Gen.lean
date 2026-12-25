/-
`mathri_log2p1_p28`, the binary64 `log2(1 + x)` within 2^28 ulp with no axiom
(`Mathri.Log2p1.l2p1_64F_spec`): on `2^-20 ≤ |x| < 2^1022`, `x > -1`, the fast path of
`mathri_log2_p26` (`Mathri.Log2.F64.PnFn` with the data `P2`, `Q2` of `Mathri.Log2.F64.P26.Data`)
on `RN(1 + x)` (the program of `Mathri.Log1p.F64.PnFn`), and `mathri_log2p1_p0` elsewhere.
`p28NoFma`: the same around the FMA-free fast path of `mathri_log2_p26` and the FMA-free `p0`.
Both run in round-to-nearest.
-/
module

public import Mathri.Log2p1.F64.PnSpec
public import Mathri.Log2p1.F64.P0.Inst
public import Mathri.Log2.F64.P26.Data
public import Mathri.Log2.F64.PnCore
public import Mathri.Log2.F64.P26.NoFma
public import Mathri.Log2.F64.NoFma.PnInst

@[expose] public section

namespace Mathri.Log2p1.F64.P28.Gen

open Mathri.Log2p1 Mathri.Log1p Mathri.Log2

/-- Within `2^28` ulp. -/
def p28 : CertifiedLog2p1 where
  fn := l1p64Fn F64.P26.Data.P2 F64.P26.Data.Q2 P0.Inst.certified.fn.body "mathri_log2p1_p28"
  p := 28
  theorem_ := "Mathri.Log2p1.F64.P28.Gen.p28"
  sound := by
    rw [show (l1p64Fn F64.P26.Data.P2 F64.P26.Data.Q2 P0.Inst.certified.fn.body
        "mathri_log2p1_p28").run = l1p64F (lr64Fast F64.P26.Data.P2 F64.P26.Data.Q2)
        P0.Inst.certified.fn.run from funext (l1p64Fn_run _ _ (fun _ => rfl) _)]
    exact l2p1_64F_spec (fun X hX hn => lr64Fast_spec F64.P26.Data.inst2 hX hn)
      P0.Inst.certified.sound

/-- Within `2^28` ulp, without FMA. -/
def p28NoFma : CertifiedLog2p1 where
  fn := l1pn64Fn F64.P26.Data.P2 (lrq2n _ _ _ _ F64.P26.Data.ok2) P0.Inst.noFma.fn.body
    "mathri_log2p1_p28"
  p := 28
  theorem_ := "Mathri.Log2p1.F64.P28.Gen.p28NoFma"
  sound := by
    rw [show (l1pn64Fn F64.P26.Data.P2 (lrq2n _ _ _ _ F64.P26.Data.ok2)
        P0.Inst.noFma.fn.body "mathri_log2p1_p28").run =
        l1p64F (lr64nFast F64.P26.Data.P2 (lrq2n _ _ _ _ F64.P26.Data.ok2))
        P0.Inst.noFma.fn.run from funext (l1pn64Fn_run _ _ (fun _ => rfl) _)]
    exact l2p1_64F_spec (fun X hX hn =>
      lr64nFast_spec (F64.P26.Data.inst2.ofQc (lrq2n _ _ _ _ F64.P26.Data.ok2) rfl)
        (by norm_num [baseLUp]) hX hn) P0.Inst.noFma.sound

end Mathri.Log2p1.F64.P28.Gen
