/-
`mathri_expf_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant under the same name (`noFma`, `noFma_any`). Both have the words of
`Mathri.Exp.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Exp.F32.P0.Spec`).
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.P0.Spec

@[expose] public section

namespace Mathri.Exp.F32.P0.Gen

open Mathri.Exp Mathri.Exp.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedExpf where
  fn := efFnFma E "mathri_expf_p0"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.Gen.certified"
  sound := expSpec32_rn (efFnFma_faithful inst poly63 _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : ExpSpec32 (certified.fn.runM m) 0 :=
  efFnFma_faithful inst poly63 _ m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedExpf where
  fn := efFnB E "mathri_expf_p0"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.Gen.noFma"
  sound := expSpec32_rn (efFnB_faithful inst poly63 _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : ExpSpec32 (noFma.fn.runM m) 0 :=
  efFnB_faithful inst poly63 _ m

end Mathri.Exp.F32.P0.Gen
