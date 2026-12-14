/-
`mathri_atanf_p0`: faithful in every rounding mode with no axiom, with FMA (`atanf_p0`,
`atanf_p0_any`: the core `Mathri.Atan.atKFmaIR`), and its FMA-free variant under the same name
(`atanf_p0NoFma`, `atanf_p0NoFma_any`: the core `Mathri.Atan.atKIR`). Both have the core of
`Mathri.Atan.F32.Data` and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Atan.F32.P0.AtanSpec`).
-/
module

public import Mathri.Atan.F32.P0.AtanSpec
public import Mathri.Atan.F32.Data

@[expose] public section

namespace Mathri.Atan.F32.P0.Inst

open Mathri.Atan Mathri.Atan.F32.Data

def atanf_p0 : CertifiedAtanf where
  fn := atanfFnFma W "mathri_atanf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.Inst.atanf_p0"
  sound := fn1_rn (S := fun f => AtanSpec32 f 0) (atanfFnFma_faithful inst _ .nearest)

/-- `atanf_p0` is faithful in every rounding mode. -/
theorem atanf_p0_any (m : Mathri.IR.Mode) : AtanSpec32 (atanf_p0.fn.runM m) 0 :=
  atanfFnFma_faithful inst _ m

def atanf_p0NoFma : CertifiedAtanf where
  fn := atanfFnB W "mathri_atanf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.Inst.atanf_p0NoFma"
  sound := fn1_rn (S := fun f => AtanSpec32 f 0) (atanfFnB_faithful inst _ .nearest)

/-- `atanf_p0NoFma` is faithful in every rounding mode. -/
theorem atanf_p0NoFma_any (m : Mathri.IR.Mode) : AtanSpec32 (atanf_p0NoFma.fn.runM m) 0 :=
  atanfFnB_faithful inst _ m

end Mathri.Atan.F32.P0.Inst
