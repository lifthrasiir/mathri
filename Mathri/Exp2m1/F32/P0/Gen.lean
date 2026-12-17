/-
`mathri_exp2m1f_p0`: faithful in every rounding mode with no axiom (`certified`, `any`). The program
has no FMA, so it serves the FMA ladder and the FMA-free one alike (`Mathri.Exp2m1.F32.P0.Spec`).
-/
module

public import Mathri.Exp2m1.F32.P0.Spec
public import Mathri.Exp2m1.Promise

@[expose] public section

namespace Mathri.Exp2m1.F32.P0.Gen

open Mathri.Exp2m1

/-- The faithful function, FMA-free, in every rounding mode. -/
def certified : CertifiedExp2m1f where
  fn := p0Fn "mathri_exp2m1f_p0"
  p := 0
  theorem_ := "Mathri.Exp2m1.F32.P0.Gen.certified"
  sound := (funext (p0Fn "mathri_exp2m1f_p0").runM_nearest :
    (p0Fn "mathri_exp2m1f_p0").runM .nearest = (p0Fn "mathri_exp2m1f_p0").run) ▸
      p0Fn_spec _ .nearest

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2m1Spec32 (certified.fn.runM m) 0 := p0Fn_spec _ m

end Mathri.Exp2m1.F32.P0.Gen
