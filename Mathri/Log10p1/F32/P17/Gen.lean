/-
`mathri_log10p1f_p17`, the binary32 `log10(1 + x)` within 2^17 ulp with no axiom
(`Mathri.Log10p1.l10p1_32Fn_spec`): on `0 < |x| < 2^126`, `-1 < x`, the fast path of
`mathri_log1pf_p16` (`Mathri.Log1p.F32.PnFn` with the data `PE` checked in
`Mathri.Log1p.F32.P16.Data`) times `RN(1/ln 10)`, and `mathri_log10p1f_p0` elsewhere; `p17NoFma`,
the same without FMA, on `2^-24 ≤ |x| < 2^23`. `p17` keeps its bound in every rounding mode (`p17_any`); outside
round-to-nearest `p17NoFma` runs `mathri_log10p1f_p0` (`p17NoFma_any`).
-/
module

public import Mathri.Log10p1.F32.PnSpec
public import Mathri.Log10p1.F32.AnyMode.Pn
public import Mathri.Log1p.F32.P16.Data
public import Mathri.Log10p1.F32.Inst
public import Mathri.Log10p1.Promise

@[expose] public section

namespace Mathri.Log10p1.F32.P17.Gen

open Mathri.Log10p1

/-- Within `2^17` ulp. -/
def p17 : CertifiedLog10p1f where
  fn := l10p1_32Fn Log1p.F32.P16.Data.PE Inst.log10p1f_p0.fn.body "mathri_log10p1f_p17"
  p := 17
  theorem_ := "Mathri.Log10p1.F32.P17.Gen.p17"
  sound := l10p1_32Fn_spec (by norm_num) Log1p.F32.P16.Data.instE Inst.log10p1f_p0.sound _

/-- It keeps its promise in every rounding mode, with no guard. -/
theorem p17_any (m : IR.Mode) : Log10p1Spec32 (p17.fn.runM m) 17 :=
  l10p1_32Fn_specM m (by norm_num) Log1p.F32.P16.Data.instE (by norm_num) (Inst.log10p1f_p0_any m) _

/-- Within `2^17` ulp, without FMA. -/
def p17NoFma : CertifiedLog10p1f where
  fn := l10p1n32Fn Log1p.F32.P16.Data.PE Inst.log10p1f_p0.fn.body "mathri_log10p1f_p17"
  p := 17
  theorem_ := "Mathri.Log10p1.F32.P17.Gen.p17NoFma"
  sound := l10p1n32Fn_spec (by norm_num) Log1p.F32.P16.Data.instE Inst.log10p1f_p0.sound _

/-- The FMA-free `mathri_log10p1f_p17` keeps its promise in every rounding mode:
`mathri_log10p1f_p0` outside round-to-nearest. -/
theorem p17NoFma_any (m : IR.Mode) :
    Log10p1Spec32 (p17NoFma.fn.runAlt Inst.log10p1f_p0.fn m) 17 :=
  log10p1f_alt p17NoFma Inst.log10p1f_p0 Inst.log10p1f_p0_any (show (0 : ℤ) ≤ 17 by decide) m

end Mathri.Log10p1.F32.P17.Gen
