/-
The binary64 `asin` and `acos` p0 with FMA on the square-root reduction (`Mathri.Atan.asinSqIR`,
`Mathri.Atan.acosSqIR`): `mathri_asin_p0` and `mathri_acos_p0`, faithful with no axiom. The programs
choose their arms by selects, so the SPMD versions run them too.
-/
module

public import Mathri.Atan.F64.P0.SqFn
import Mathri.Atan.F64.P0.SqAsin
public import Mathri.Atan.F64.P0.SqAcos

@[expose] public section

namespace Mathri.Atan.F64.P0.SqInst

open Mathri.Atan

/-- `mathri_asin_p0` with FMA. -/
def asin_p0 : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asinSqIR⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.SqInst.asin_p0"
  sound := by
    have h : (⟨"mathri_asin_p0", asinSqIR⟩ : IR.Fn1D).run = asinSqF := funext asinSqIR_eval
    rw [h]; exact asinSqF_faithful

/-- `mathri_acos_p0` with FMA. -/
def acos_p0 : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acosSqIR⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.SqInst.acos_p0"
  sound := by
    have h : (⟨"mathri_acos_p0", acosSqIR⟩ : IR.Fn1D).run = acosSqF := funext acosSqIR_eval
    rw [h]; exact acosSqF_faithful

end Mathri.Atan.F64.P0.SqInst
