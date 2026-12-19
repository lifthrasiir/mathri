/-
`mathri_log2p1f_p16`, the binary32 `log2(1 + x)` within 2^16 ulp with no axiom
(`Mathri.Log2p1.l2p1_32Fn_spec`): the fast path of `mathri_log1pf_pN` (`Mathri.Log1p.F32.PnFn`) in
base 2 on `2^-24 ≤ |x| < 2^23`, `-1 < x`, with the data `P2` checked in
`Mathri.Log2p1.F32.P16.Data`, and `mathri_log2p1f_p0` elsewhere; `p16NoFma`, the same without FMA,
around the FMA-free `p0`. Outside round-to-nearest both run their `p0` (`p16_any`, `p16NoFma_any`).
-/
module

public import Mathri.Log2p1.F32.PnSpec
public import Mathri.Log2p1.F32.P16.Data
public import Mathri.Log2p1.F32.P0.Gen
public import Mathri.Log2p1.Promise

@[expose] public section

namespace Mathri.Log2p1.F32.P16.Gen

open Mathri.Log2p1 Mathri.Log1p

/-- Within `2^16` ulp. -/
def p16 : CertifiedLog2p1f where
  fn := l1p32Fn Data.P2 P0.Gen.certified.fn.body "mathri_log2p1f_p16"
  p := 16
  theorem_ := "Mathri.Log2p1.F32.P16.Gen.p16"
  sound := l2p1_32Fn_spec Data.inst2 P0.Gen.certified.sound _

/-- Within `2^16` ulp, without FMA. -/
def p16NoFma : CertifiedLog2p1f where
  fn := l1pn32Fn Data.P2 P0.Gen.noFma.fn.body "mathri_log2p1f_p16"
  p := 16
  theorem_ := "Mathri.Log2p1.F32.P16.Gen.p16NoFma"
  sound := l2p1n32Fn_spec Data.inst2 P0.Gen.noFma.sound _

/-- `mathri_log2p1f_p16` keeps its promise in every rounding mode: `mathri_log2p1f_p0` outside
round-to-nearest. -/
theorem p16_any (m : IR.Mode) :
    Log2p1Spec32 (p16.fn.runAlt P0.Gen.certified.fn m) 16 :=
  log2p1f_alt _ _ P0.Gen.any (by decide) m

/-- The FMA-free `mathri_log2p1f_p16` keeps its promise in every rounding mode: the FMA-free
`mathri_log2p1f_p0` outside round-to-nearest. -/
theorem p16NoFma_any (m : IR.Mode) :
    Log2p1Spec32 (p16NoFma.fn.runAlt P0.Gen.noFma.fn m) 16 :=
  log2p1f_alt _ _ P0.Gen.noFma_any (by decide) m

end Mathri.Log2p1.F32.P16.Gen
