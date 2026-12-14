/-
`mathri_exp2f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant under the same name (`noFma`, `noFma_any`). Both have the coefficients
and the table of `Mathri.Exp2.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the
conversion in round-to-nearest, on the words in the other modes (`Mathri.Exp2.F32.P0.Spec`).
-/
module

public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.P0.Spec

@[expose] public section

namespace Mathri.Exp2.F32.P0.Gen

open Mathri.Exp2 Mathri.Exp2.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedExp2f where
  fn := e2FnFma W "mathri_exp2f_p0"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.Gen.certified"
  sound := exp2Spec32_rn (e2FnFma_faithful inst poly63 _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2Spec32 (certified.fn.runM m) 0 :=
  e2FnFma_faithful inst poly63 _ m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedExp2f where
  fn := e2FnB W "mathri_exp2f_p0"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.Gen.noFma"
  sound := exp2Spec32_rn (e2FnB_faithful inst poly63 _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Exp2Spec32 (noFma.fn.runM m) 0 :=
  e2FnB_faithful inst poly63 _ m

end Mathri.Exp2.F32.P0.Gen
