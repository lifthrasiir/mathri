/-
`mathri_logf_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`), and
its FMA-free variant under the same name (`noFma`, `noFma_any`). Both have the tables and the
coefficients of `Mathri.Log2.F32.Inst`, and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Log.F32.P0.Spec`).
-/
module

public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.P0.Spec

@[expose] public section

namespace Mathri.Log.F32.P0.Gen

open Mathri.Log Mathri.Log2.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedLogf where
  fn := lfqFnB W q1 q2 q3 "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.P0.Gen.certified"
  sound := logSpec32_rn (lfqFnB_faithful inst.tab qinst _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : LogSpec32 (certified.fn.runM m) 0 :=
  lfqFnB_faithful inst.tab qinst _ m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedLogf where
  fn := lfnFnB W q1 q2 q3 "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.P0.Gen.noFma"
  sound := logSpec32_rn (lfnFnB_faithful inst.tab qinst _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : LogSpec32 (noFma.fn.runM m) 0 :=
  lfnFnB_faithful inst.tab qinst _ m

end Mathri.Log.F32.P0.Gen
