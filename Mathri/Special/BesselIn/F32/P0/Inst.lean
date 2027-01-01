/-
`mathri_i0ef_p0`, `mathri_i1ef_p0` and `mathri_i2f_p0` (docs/besselin.md): `e^(-|x|)·I₀(x)`, `e^(-|x|)·I₁(x)` and `I₂(x)`
in binary32 within one ulp, with no axiom.
-/
module

public import Mathri.Special.BesselIn.F32.P0.Near2

@[expose] public section

namespace Mathri.Special.BesselIn.F32.P0.Inst

/-- `i0ef`, within one ulp. -/
def i0ef_p0 : CertifiedI0ef where
  fn := iFn true 0 "mathri_i0ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i0ef_p0"
  sound := i0e_spec true _

/-- `i0ef` without FMA, within one ulp. -/
def i0ef_p0NoFma : CertifiedI0ef where
  fn := iFn false 0 "mathri_i0ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i0ef_p0NoFma"
  sound := i0e_spec false _

/-- `i1ef`, within one ulp. -/
def i1ef_p0 : CertifiedI1ef where
  fn := iFn true 1 "mathri_i1ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i1ef_p0"
  sound := i1e_spec true _

/-- `i1ef` without FMA, within one ulp. -/
def i1ef_p0NoFma : CertifiedI1ef where
  fn := iFn false 1 "mathri_i1ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i1ef_p0NoFma"
  sound := i1e_spec false _

/-- `i2f`, within one ulp. -/
def i2f_p0 : CertifiedI2f where
  fn := ⟨"mathri_i2f_p0", i2IR false true⟩
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i2f_p0"
  sound := i2N_spec _ true

/-- `i2f` without FMA, within one ulp. -/
def i2f_p0NoFma : CertifiedI2f where
  fn := ⟨"mathri_i2f_p0", i2IR false false⟩
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Inst.i2f_p0NoFma"
  sound := i2N_spec _ false

end Mathri.Special.BesselIn.F32.P0.Inst
