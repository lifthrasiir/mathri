/-
`mathri_log2f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant under the same name (`noFma`, `noFma_any`). Both have the tables and the
coefficients of `Mathri.Log2.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Log2.F32.P0.Spec`).
-/
module

public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P0.Spec

@[expose] public section

namespace Mathri.Log2.F32.P0.Gen

open Mathri.Log2 Mathri.Log2.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedLog2f where
  fn := l2qFnB W q1 q2 q3 "mathri_log2f_p0"
  p := 0
  theorem_ := "Mathri.Log2.F32.P0.Gen.certified"
  sound := log2Spec32_rn (l2qFnB_faithful inst.tab qinst _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Log2Spec32 (certified.fn.runM m) 0 :=
  l2qFnB_faithful inst.tab qinst _ m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedLog2f where
  fn := l2nFnB W q1 q2 q3 "mathri_log2f_p0"
  p := 0
  theorem_ := "Mathri.Log2.F32.P0.Gen.noFma"
  sound := log2Spec32_rn (l2nFnB_faithful inst.tab qinst _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Log2Spec32 (noFma.fn.runM m) 0 :=
  l2nFnB_faithful inst.tab qinst _ m

end Mathri.Log2.F32.P0.Gen
