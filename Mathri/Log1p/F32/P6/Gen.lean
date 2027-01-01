/-
`mathri_log1pf_p6`, the binary32 `log(1 + x)` within 2^6 ulp with no axiom
(`Mathri.Log1p.l1p32Fn_log1p`): the fast path of `Mathri.Log1p.F32.PnFn` in base `e` on
`0 < |x| < 2^126`, `-1 < x`, with the data `PE` checked in `Mathri.Log1p.F32.P6.Data`, and
`mathri_log1pf_p0` elsewhere; `log1pf_p6NoFma`, the same without FMA, on
`2^-24 ≤ |x| < 2^23`, around the FMA-free `p0`.
Outside round-to-nearest both run `mathri_log1pf_cr` (`Mathri.Log1p.F32.CrAlt`).
-/
module

public import Mathri.Log1p.F32.PnSpec
public import Mathri.Log1p.F32.P6.Data
public import Mathri.Log1p.F32.P0.Inst
public import Mathri.Log1p.Promise

@[expose] public section

namespace Mathri.Log1p.F32.P6.Gen

open Mathri.Log1p

/-- Within `2^6` ulp. -/
def log1pf_p6 : CertifiedLog1pf where
  fn := l1p32Fn Data.PE P0.Inst.log1pf_p0.fn.body "mathri_log1pf_p6"
  p := 6
  theorem_ := "Mathri.Log1p.F32.P6.Gen.log1pf_p6"
  sound := l1p32Fn_log1p Data.instE P0.Inst.log1pf_p0.sound _

/-- Within `2^6` ulp, without FMA. -/
def log1pf_p6NoFma : CertifiedLog1pf where
  fn := l1pn32Fn Data.PE P0.Inst.log1pf_p0NoFma.fn.body "mathri_log1pf_p6"
  p := 6
  theorem_ := "Mathri.Log1p.F32.P6.Gen.log1pf_p6NoFma"
  sound := l1pn32Fn_log1p Data.instE P0.Inst.log1pf_p0NoFma.sound _

/-- `mathri_log1pf_p6` keeps its promise in every rounding mode: `mathri_log1pf_p0` outside
round-to-nearest. -/
theorem log1pf_p6_any (m : IR.Mode) :
    Log1pSpec32 (log1pf_p6.fn.runAlt P0.Inst.log1pf_p0.fn m) 6 :=
  log1pf_alt _ _ P0.Inst.log1pf_p0_any (by decide) m

/-- The FMA-free `mathri_log1pf_p6` keeps its promise in every rounding mode: the FMA-free
`mathri_log1pf_p0` outside round-to-nearest. -/
theorem log1pf_p6NoFma_any (m : IR.Mode) :
    Log1pSpec32 (log1pf_p6NoFma.fn.runAlt P0.Inst.log1pf_p0NoFma.fn m) 6 :=
  log1pf_alt _ _ P0.Inst.log1pf_p0NoFma_any (by decide) m

end Mathri.Log1p.F32.P6.Gen
