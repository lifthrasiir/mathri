/-
`mathri_log2p1f_p6_h2` (docs/log2p1f.md): `mathri_log2p1f_p6` (`Mathri.Log2p1.F32.P6.Gen`) with its polynomial
by Horner's scheme in `f²` (`Mathri.Log1p.F32.PnHorn2`), for scalar code, with FMA (`p6`) and without (`p6NoFma`).
Outside round-to-nearest `p6` runs `cr` (`Mathri.Log2p1.F32.CrAlt`) and `p6NoFma` the FMA-free `p0`.
-/
module

public import Mathri.Log2p1.F32.PnSpec
public import Mathri.Log2p1.F32.P6.Data
public import Mathri.Log2p1.F32.P0.Gen
public import Mathri.Log2p1.F32.CrAlt
public import Mathri.Log2p1.Promise

@[expose] public section

namespace Mathri.Log2p1.F32.P6.GenH2

open Mathri.Log2p1 Mathri.Log1p

/-- Within `2^6` ulp. -/
def p6 : CertifiedLog2p1f where
  fn := l1p32H2Fn false Data.P2 P0.Gen.certified.fn.body "mathri_log2p1f_p6_h2"
  p := 6
  theorem_ := "Mathri.Log2p1.F32.P6.GenH2.p6"
  sound := l2p1_32H2Fn_spec false Data.inst2 (by decide +kernel) P0.Gen.certified.sound _

/-- Within `2^6` ulp, without FMA. -/
def p6NoFma : CertifiedLog2p1f where
  fn := l1p32H2Fn true Data.P2 P0.Gen.noFma.fn.body "mathri_log2p1f_p6_h2"
  p := 6
  theorem_ := "Mathri.Log2p1.F32.P6.GenH2.p6NoFma"
  sound := l2p1_32H2Fn_spec true Data.inst2 (by decide +kernel) P0.Gen.noFma.sound _

/-- It keeps its promise in every rounding mode: `mathri_log2p1f_cr` outside round-to-nearest. -/
theorem p6_any (m : IR.Mode) : Log2p1Spec32 (p6.fn.runAlt CrAlt.log2p1fFma.fn m) 6 :=
  log2p1f_alt p6 CrAlt.log2p1fFma CrAlt.log2p1fFma_any (show (0 : ℤ) ≤ 6 by decide) m

/-- The same without FMA: `mathri_log2p1f_p0`. -/
theorem p6NoFma_any (m : IR.Mode) : Log2p1Spec32 (p6NoFma.fn.runAlt P0.Gen.noFma.fn m) 6 :=
  log2p1f_alt _ _ P0.Gen.noFma_any (by decide) m

end Mathri.Log2p1.F32.P6.GenH2
