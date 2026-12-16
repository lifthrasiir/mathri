/-
`mathri_asinhf_p2`, `mathri_acoshf_p2` and `mathri_atanhf_p2` without FMA: within `2^2` ulp in
round-to-nearest with no axiom (`Mathri.Asinh.F32.P2.NoFma.Fn`): the binary64 arguments of
`<f>_p0` and the FMA-free binary64 kernel of `logf_p0` (the tables and coefficients of
`Mathri.Log2.F32.Inst`) on `RN32(1 + u)`, with `<f>_p0`'s FMA-free variant on the other inputs.
Outside round-to-nearest they run that variant (`<f>_p2NoFma_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.P2.NoFma.Spec
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise
public import Mathri.Log2.F32.Inst

@[expose] public section

namespace Mathri.Asinh.F32.P2.NoFma

open Mathri.Asinh Mathri.Asinh.F32.P0.Inst
open Mathri.Log2.F32.Inst (W q1 q2 q3 inst qinst)

def asinhf_p2NoFma : CertifiedAsinhf where
  fn := a2nAsinhFn W q1 q2 q3 asinhf_p0NoFma.fn.body "mathri_asinhf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.NoFma.asinhf_p2NoFma"
  sound := a2nAsinhFn_spec inst.tab qinst asinhf_p0NoFma.sound _

/-- `asinhf_p2NoFma` in every rounding mode: `asinhf_p0NoFma` outside round-to-nearest. -/
theorem asinhf_p2NoFma_any (m : IR.Mode) :
    AsinhSpec32 (asinhf_p2NoFma.fn.runAlt asinhf_p0NoFma.fn m) 2 :=
  asinhf_alt _ _ asinhf_p0NoFma_any (by decide) m

def acoshf_p2NoFma : CertifiedAcoshf where
  fn := a2nAcoshFn W q1 q2 q3 acoshf_p0NoFma.fn.body "mathri_acoshf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.NoFma.acoshf_p2NoFma"
  sound := a2nAcoshFn_spec inst.tab qinst acoshf_p0NoFma.sound _

/-- `acoshf_p2NoFma` in every rounding mode: `acoshf_p0NoFma` outside round-to-nearest. -/
theorem acoshf_p2NoFma_any (m : IR.Mode) :
    AcoshSpec32 (acoshf_p2NoFma.fn.runAlt acoshf_p0NoFma.fn m) 2 :=
  acoshf_alt _ _ acoshf_p0NoFma_any (by decide) m

def atanhf_p2NoFma : CertifiedAtanhf where
  fn := a2nAtanhFn W q1 q2 q3 atanhf_p0NoFma.fn.body "mathri_atanhf_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.NoFma.atanhf_p2NoFma"
  sound := a2nAtanhFn_spec inst.tab qinst atanhf_p0NoFma.sound _

/-- `atanhf_p2NoFma` in every rounding mode: `atanhf_p0NoFma` outside round-to-nearest. -/
theorem atanhf_p2NoFma_any (m : IR.Mode) :
    AtanhSpec32 (atanhf_p2NoFma.fn.runAlt atanhf_p0NoFma.fn m) 2 :=
  atanhf_alt _ _ atanhf_p0NoFma_any (by decide) m

end Mathri.Asinh.F32.P2.NoFma
