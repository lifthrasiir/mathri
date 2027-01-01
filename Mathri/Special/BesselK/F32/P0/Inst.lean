/-
`mathri_k0f_p0`, `mathri_k1f_p0`, `mathri_k2f_p0`, `mathri_k0ef_p0` and `mathri_k1ef_p0` (docs/besselk.md): `K_n(x)` and
`e^x·K_n(x)` in binary32 within one ulp, with no axiom.
-/
module

public import Mathri.Special.BesselK.F32.Split

@[expose] public section

namespace Mathri.Special.BesselK.F32.P0.Inst

/-- `k0f`, within one ulp. -/
def k0f_p0 : CertifiedKf 0 where
  fn := kFn true false 0 "mathri_k0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k0f_p0"
  sound := k_spec true (by norm_num) _

/-- `k0f` without FMA, within one ulp. -/
def k0f_p0NoFma : CertifiedKf 0 where
  fn := kFn false false 0 "mathri_k0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k0f_p0NoFma"
  sound := k_spec false (by norm_num) _

/-- `k1f`, within one ulp. -/
def k1f_p0 : CertifiedKf 1 where
  fn := kSFn true false 1 "mathri_k1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k1f_p0"
  sound := kS_spec true (by norm_num) _

/-- `k1f` without FMA, within one ulp. -/
def k1f_p0NoFma : CertifiedKf 1 where
  fn := kSFn false false 1 "mathri_k1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k1f_p0NoFma"
  sound := kS_spec false (by norm_num) _

/-- `k2f`, within one ulp. -/
def k2f_p0 : CertifiedKf 2 where
  fn := kSFn true false 2 "mathri_k2f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k2f_p0"
  sound := kS_spec true (by norm_num) _

/-- `k2f` without FMA, within one ulp. -/
def k2f_p0NoFma : CertifiedKf 2 where
  fn := kSFn false false 2 "mathri_k2f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k2f_p0NoFma"
  sound := kS_spec false (by norm_num) _

/-- `k0ef`, within one ulp. -/
def k0ef_p0 : CertifiedKef 0 where
  fn := kFn true true 0 "mathri_k0ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k0ef_p0"
  sound := ke_spec true (by norm_num) _

/-- `k0ef` without FMA, within one ulp. -/
def k0ef_p0NoFma : CertifiedKef 0 where
  fn := kFn false true 0 "mathri_k0ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k0ef_p0NoFma"
  sound := ke_spec false (by norm_num) _

/-- `k1ef`, within one ulp. -/
def k1ef_p0 : CertifiedKef 1 where
  fn := kSFn true true 1 "mathri_k1ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k1ef_p0"
  sound := kSe_spec true _

/-- `k1ef` without FMA, within one ulp. -/
def k1ef_p0NoFma : CertifiedKef 1 where
  fn := kSFn false true 1 "mathri_k1ef_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Inst.k1ef_p0NoFma"
  sound := kSe_spec false _

end Mathri.Special.BesselK.F32.P0.Inst
