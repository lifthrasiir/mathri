/-
`mathri_log10p1f_p7`, the binary32 `log10(1 + x)` within 2^7 ulp with no axiom
(`Mathri.Log10p1.l10p1_32Fn_spec`): on `2^-24 ≤ |x| < 2^23`, `-1 < x`, the fast path of
`mathri_log1pf_p6` (`Mathri.Log1p.F32.PnFn` with the data `PE` checked in
`Mathri.Log1p.F32.P6.Data`) times `RN(1/ln 10)`, and `mathri_log10p1f_p0` elsewhere; `p7NoFma`,
the same without FMA. Outside round-to-nearest both run `mathri_log10p1f_p0` (`p7_any`,
`p7NoFma_any`).
-/
module

public import Mathri.Log10p1.F32.PnSpec
public import Mathri.Log1p.F32.P6.Data
public import Mathri.Log10p1.F32.Inst
public import Mathri.Log10p1.Promise

@[expose] public section

namespace Mathri.Log10p1.F32.P7.Gen

open Mathri.Log10p1

/-- Within `2^7` ulp. -/
def p7 : CertifiedLog10p1f where
  fn := l10p1_32Fn Log1p.F32.P6.Data.PE Inst.log10p1f_p0.fn.body "mathri_log10p1f_p7"
  p := 7
  theorem_ := "Mathri.Log10p1.F32.P7.Gen.p7"
  sound := l10p1_32Fn_spec (by norm_num) Log1p.F32.P6.Data.instE Inst.log10p1f_p0.sound _

/-- Within `2^7` ulp, without FMA. -/
def p7NoFma : CertifiedLog10p1f where
  fn := l10p1n32Fn Log1p.F32.P6.Data.PE Inst.log10p1f_p0.fn.body "mathri_log10p1f_p7"
  p := 7
  theorem_ := "Mathri.Log10p1.F32.P7.Gen.p7NoFma"
  sound := l10p1n32Fn_spec (by norm_num) Log1p.F32.P6.Data.instE Inst.log10p1f_p0.sound _

/-- `mathri_log10p1f_p7` keeps its promise in every rounding mode: `mathri_log10p1f_p0` outside
round-to-nearest. -/
theorem p7_any (m : IR.Mode) :
    Log10p1Spec32 (p7.fn.runAlt Inst.log10p1f_p0.fn m) 7 :=
  log10p1f_alt p7 Inst.log10p1f_p0 Inst.log10p1f_p0_any (show (0 : ℤ) ≤ 7 by decide) m

/-- The FMA-free `mathri_log10p1f_p7` keeps its promise in every rounding mode:
`mathri_log10p1f_p0` outside round-to-nearest. -/
theorem p7NoFma_any (m : IR.Mode) :
    Log10p1Spec32 (p7NoFma.fn.runAlt Inst.log10p1f_p0.fn m) 7 :=
  log10p1f_alt p7NoFma Inst.log10p1f_p0 Inst.log10p1f_p0_any (show (0 : ℤ) ≤ 7 by decide) m

end Mathri.Log10p1.F32.P7.Gen
