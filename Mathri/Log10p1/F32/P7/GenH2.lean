/-
`mathri_log10p1f_p7_h2` without FMA (docs/log10p1f.md): the FMA-free `mathri_log10p1f_p7`
(`Mathri.Log10p1.F32.P7.Gen`) with its polynomial by Horner's scheme in `f²` (`Mathri.Log1p.F32.PnHorn2`), for scalar
code. Outside round-to-nearest it runs `mathri_log10p1f_p0`. With FMA the scalar name runs `cr`.
-/
module

public import Mathri.Log10p1.F32.PnSpec
public import Mathri.Log1p.F32.P6.Data
public import Mathri.Log10p1.F32.Inst
public import Mathri.Log10p1.Promise

@[expose] public section

namespace Mathri.Log10p1.F32.P7.GenH2

open Mathri.Log10p1

/-- Within `2^7` ulp, without FMA. -/
def p7NoFma : CertifiedLog10p1f where
  fn := l10p1_32H2Fn true Log1p.F32.P6.Data.PE Inst.log10p1f_p0.fn.body "mathri_log10p1f_p7_h2"
  p := 7
  theorem_ := "Mathri.Log10p1.F32.P7.GenH2.p7NoFma"
  sound := l10p1_32H2Fn_spec true (by norm_num) Log1p.F32.P6.Data.instE (by decide +kernel) Inst.log10p1f_p0.sound _

/-- It keeps its promise in every rounding mode: `mathri_log10p1f_p0` outside round-to-nearest. -/
theorem p7NoFma_any (m : IR.Mode) : Log10p1Spec32 (p7NoFma.fn.runAlt Inst.log10p1f_p0.fn m) 7 :=
  log10p1f_alt p7NoFma Inst.log10p1f_p0 Inst.log10p1f_p0_any (show (0 : ℤ) ≤ 7 by decide) m

end Mathri.Log10p1.F32.P7.GenH2
