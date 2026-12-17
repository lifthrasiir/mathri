/-
`mathri_expm1f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant (`noFma`, `noFma_any`), a program of its own proved at the same
precision. Both run the kernel of `mathri_expf_p0` (`Mathri.Exp.F32.Inst`) with the last rounding
`Mathri.F32.rndBIR` (`Mathri.Expm1.F32.P0.Spec`).
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Expm1.F32.P0.Spec

@[expose] public section

namespace Mathri.Expm1.F32.P0.Gen

open Mathri.Expm1 Mathri.Exp.F32.Inst

/-- With FMA, in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Expm1Spec32 ((em1P0Fn true E "mathri_expm1f_p0").runM m) 0 := by
  rw [show (em1P0Fn true E "mathri_expm1f_p0").runM m = em1P0F m true E from
    funext (em1P0Fn_runM m true E _)]
  exact em1P0F_spec m true inst poly63

/-- The faithful function with FMA. -/
def certified : CertifiedExpm1f where
  fn := em1P0Fn true E "mathri_expm1f_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F32.P0.Gen.certified"
  sound := expm1Spec32_rn (any .nearest)

/-- Without FMA, in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) :
    Expm1Spec32 ((em1P0Fn false E "mathri_expm1f_p0").runM m) 0 := by
  rw [show (em1P0Fn false E "mathri_expm1f_p0").runM m = em1P0F m false E from
    funext (em1P0Fn_runM m false E _)]
  exact em1P0F_spec m false inst poly63

/-- The FMA-free faithful function. -/
def noFma : CertifiedExpm1f where
  fn := em1P0Fn false E "mathri_expm1f_p0"
  p := 0
  theorem_ := "Mathri.Expm1.F32.P0.Gen.noFma"
  sound := expm1Spec32_rn (noFma_any .nearest)

end Mathri.Expm1.F32.P0.Gen
