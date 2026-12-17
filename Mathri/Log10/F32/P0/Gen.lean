/-
`mathri_log10f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and the FMA-free program of the same accuracy (`noFma`, `noFma_any`). Both have the tables and the
coefficients of `Mathri.Log2.F32.Inst` (those of `mathri_log2f_p0`), times `RN(log10 2)`, and the
last rounding `Mathri.F32.rndBIR` (`Mathri.Log10.F32.P0.Spec`).
-/
module

public import Mathri.Log2.F32.Inst
public import Mathri.Log10.F32.P0.Spec

@[expose] public section

namespace Mathri.Log10.F32.P0.Gen

open Mathri.Log10 Mathri.Log2.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedLog10f where
  fn := lgqFnB W q1 q2 q3 "mathri_log10f_p0"
  p := 0
  theorem_ := "Mathri.Log10.F32.P0.Gen.certified"
  sound := log10Spec32_rn (lgqFnB_faithful inst.tab qinst _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Log10Spec32 (certified.fn.runM m) 0 :=
  lgqFnB_faithful inst.tab qinst _ m

/-- The FMA-free program, in every rounding mode. -/
def noFma : CertifiedLog10f where
  fn := lgnFnB W q1 q2 q3 "mathri_log10f_p0"
  p := 0
  theorem_ := "Mathri.Log10.F32.P0.Gen.noFma"
  sound := log10Spec32_rn (lgnFnB_faithful inst.tab qinst _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Log10Spec32 (noFma.fn.runM m) 0 :=
  lgnFnB_faithful inst.tab qinst _ m

end Mathri.Log10.F32.P0.Gen
