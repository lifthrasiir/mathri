/-
`mathri_atanf_p0_any`: the FMA-free program on the arctangent core (`Mathri.Atan.atKIR`, the
core of `Mathri.Atan.F32.Data`, with the last rounding `Mathri.F32.rndBIR`), faithful in every
rounding mode with no axiom (`atanf_p0w_any`). A work version: the FMA-free programs of
round-to-nearest (`Mathri.Atan.F32.P0.NoFma`, `Mathri.Atan.F32.P13.NoFma`) run it in the other
modes.
-/
module

public import Mathri.Atan.F32.P0.AtanSpec
public import Mathri.Atan.F32.Data

@[expose] public section

namespace Mathri.Atan.F32.P0.Work

open Mathri.Atan Mathri.Atan.F32.Data

def atanf_p0w : CertifiedAtanf where
  fn := atanfFnB W "mathri_atanf_p0_any"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.Work.atanf_p0w"
  sound := fn1_rn (S := fun f => AtanSpec32 f 0) (atanfFnB_faithful inst _ .nearest)

/-- `atanf_p0w` is faithful in every rounding mode. -/
theorem atanf_p0w_any (m : Mathri.IR.Mode) : AtanSpec32 (atanf_p0w.fn.runM m) 0 :=
  atanfFnB_faithful inst _ m

end Mathri.Atan.F32.P0.Work
