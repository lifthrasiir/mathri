/-
The binary64 `atan2pi_p0` (`Mathri.Atanpi.atan2piP0Fn`) on the fast path of the binary64 `atan_cr`
(`Mathri.Atan.F64.CR.FastData`): `mathri_atan2pi_p0`, faithful with no axiom, with FMA and without
(`p0NoFma`).
-/
module

public import Mathri.Atanpi.F64.P0.Atan2Spec
public import Mathri.Atan.F64.CR.FastData
import Mathri.Atan.F64.CR.FastSpecAtan

@[expose] public section

namespace Mathri.Atanpi.F64.P0.Atan2Gen

open Mathri.Atanpi

/-- The certificate of `mathri_atan2pi_p0` with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2pi where
  fn := atan2piP0Fn fm Mathri.Atan.F64.CR.FastData.W "mathri_atan2pi_p0"
  p := 0
  theorem_ := theorem_
  sound := by
    rw [funext₂ (atan2piP0Fn_run fm _ _)]
    exact atan2piP0_faith (Mathri.Atan.a64K2_ok Mathri.Atan.F64.CR.FastData.inst)

/-- `mathri_atan2pi_p0` with FMA. -/
def p0 : CertifiedAtan2pi := cert true "Mathri.Atanpi.F64.P0.Atan2Gen.p0"

/-- `mathri_atan2pi_p0` without FMA. -/
def p0NoFma : CertifiedAtan2pi := cert false "Mathri.Atanpi.F64.P0.Atan2Gen.p0NoFma"

end Mathri.Atanpi.F64.P0.Atan2Gen
