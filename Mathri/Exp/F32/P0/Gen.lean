/-
`mathri_expf_p0` with FMA: faithful in every rounding mode with no axiom (`certified`, `any`),
with the words of `Mathri.Exp.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the
conversion in round-to-nearest, on the words in the other modes (`Mathri.Exp.F32.P0.Spec`). Its
FMA-free variant is `Mathri.Exp.F32.P0.NoFma`.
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

end Mathri.Exp.F32.P0.Gen
