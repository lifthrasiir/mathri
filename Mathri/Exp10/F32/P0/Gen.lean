/-
`mathri_exp10f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant (`noFma`, `noFma_any`), a program of its own proved apart. Both have the
words of `Mathri.Exp10.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Exp10.F32.P0.Spec`).
-/
module

public import Mathri.Exp10.F32.Inst

@[expose] public section

namespace Mathri.Exp10.F32.P0.Gen

open Mathri.Exp10 Mathri.Exp10.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedExp10f where
  fn := e10FnFma E "mathri_exp10f_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.Gen.certified"
  sound := exp10Spec32_rn (e10FnFma_faithful inst poly63 _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10Spec32 (certified.fn.runM m) 0 :=
  e10FnFma_faithful inst poly63 _ m

/-- The FMA-free program, in every rounding mode. -/
def noFma : CertifiedExp10f where
  fn := e10FnB E "mathri_exp10f_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.Gen.noFma"
  sound := exp10Spec32_rn (e10FnB_faithful inst poly63 _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Exp10Spec32 (noFma.fn.runM m) 0 :=
  e10FnB_faithful inst poly63 _ m

end Mathri.Exp10.F32.P0.Gen
