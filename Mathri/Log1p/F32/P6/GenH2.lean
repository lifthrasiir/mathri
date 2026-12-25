/-
`mathri_log1pf_p6_h2` (docs/log1pf.md): `mathri_log1pf_p6` (`Mathri.Log1p.F32.P6.Gen`) with its polynomial by
Horner's scheme in `f²` (`Mathri.Log1p.F32.PnHorn2`), for scalar code, with FMA (`p6`) and without (`p6NoFma`).
Outside round-to-nearest both run their `p0`.
-/
module

public import Mathri.Log1p.F32.PnHorn2
public import Mathri.Log1p.F32.P6.Data
public import Mathri.Log1p.F32.P0.Inst
public import Mathri.Log1p.Promise

@[expose] public section

namespace Mathri.Log1p.F32.P6.GenH2

open Mathri.Log1p

/-- Within `2^6` ulp. -/
def p6 : CertifiedLog1pf where
  fn := l1p32H2Fn false Data.PE P0.Inst.log1pf_p0.fn.body "mathri_log1pf_p6_h2"
  p := 6
  theorem_ := "Mathri.Log1p.F32.P6.GenH2.p6"
  sound := l1p32H2Fn_log1p false Data.instE (by decide +kernel) P0.Inst.log1pf_p0.sound _

/-- Within `2^6` ulp, without FMA. -/
def p6NoFma : CertifiedLog1pf where
  fn := l1p32H2Fn true Data.PE P0.Inst.log1pf_p0NoFma.fn.body "mathri_log1pf_p6_h2"
  p := 6
  theorem_ := "Mathri.Log1p.F32.P6.GenH2.p6NoFma"
  sound := l1p32H2Fn_log1p true Data.instE (by decide +kernel) P0.Inst.log1pf_p0NoFma.sound _

/-- It keeps its promise in every rounding mode: `mathri_log1pf_p0` outside round-to-nearest. -/
theorem p6_any (m : IR.Mode) : Log1pSpec32 (p6.fn.runAlt P0.Inst.log1pf_p0.fn m) 6 :=
  log1pf_alt _ _ P0.Inst.log1pf_p0_any (by decide) m

/-- The same without FMA. -/
theorem p6NoFma_any (m : IR.Mode) : Log1pSpec32 (p6NoFma.fn.runAlt P0.Inst.log1pf_p0NoFma.fn m) 6 :=
  log1pf_alt _ _ P0.Inst.log1pf_p0NoFma_any (by decide) m

end Mathri.Log1p.F32.P6.GenH2
