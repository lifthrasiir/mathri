/-
`mathri_asinhf_p0`, `mathri_acoshf_p0` and `mathri_atanhf_p0`: faithful in every rounding mode
with no axiom, with FMA (`<f>_p0`, `<f>_p0_any`) and FMA-free (`<f>_p0NoFma`, `<f>_p0NoFma_any`),
using the direct single-table degree-4 `log` kernel `Mathri.Asinh.fastLogIR` on
`Mathri.Asinh.F32.P0.FastData.T` and the last rounding `Mathri.F32.rndBIR`.
-/
module

public import Mathri.Asinh.F32.P0.FastFn
public import Mathri.Asinh.F32.P0.FastData

@[expose] public section

namespace Mathri.Asinh.F32.P0.Inst

open Mathri.Asinh Mathri.Asinh.F32.P0.FastData

def asinhf_p0 : CertifiedAsinhf where
  fn := fastAsinhfFn true T "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.asinhf_p0"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (fastAsinhfFn_faithful true tabOK "mathri_asinhf_p0" .nearest)

/-- `asinhf_p0` is faithful in every rounding mode. -/
theorem asinhf_p0_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0.fn.runM m) 0 :=
  fastAsinhfFn_faithful true tabOK "mathri_asinhf_p0" m

def asinhf_p0NoFma : CertifiedAsinhf where
  fn := fastAsinhfFn false T "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (fastAsinhfFn_faithful false tabOK "mathri_asinhf_p0" .nearest)

/-- `asinhf_p0NoFma` is faithful in every rounding mode. -/
theorem asinhf_p0NoFma_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0NoFma.fn.runM m) 0 :=
  fastAsinhfFn_faithful false tabOK "mathri_asinhf_p0" m

def acoshf_p0 : CertifiedAcoshf where
  fn := fastAcoshfFn true T "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.acoshf_p0"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (fastAcoshfFn_faithful true tabOK "mathri_acoshf_p0" .nearest)

/-- `acoshf_p0` is faithful in every rounding mode. -/
theorem acoshf_p0_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0.fn.runM m) 0 :=
  fastAcoshfFn_faithful true tabOK "mathri_acoshf_p0" m

def acoshf_p0NoFma : CertifiedAcoshf where
  fn := fastAcoshfFn false T "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (fastAcoshfFn_faithful false tabOK "mathri_acoshf_p0" .nearest)

/-- `acoshf_p0NoFma` is faithful in every rounding mode. -/
theorem acoshf_p0NoFma_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0NoFma.fn.runM m) 0 :=
  fastAcoshfFn_faithful false tabOK "mathri_acoshf_p0" m

def atanhf_p0 : CertifiedAtanhf where
  fn := fastAtanhfFn true T "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.atanhf_p0"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (fastAtanhfFn_faithful true tabOK "mathri_atanhf_p0" .nearest)

/-- `atanhf_p0` is faithful in every rounding mode. -/
theorem atanhf_p0_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0.fn.runM m) 0 :=
  fastAtanhfFn_faithful true tabOK "mathri_atanhf_p0" m

def atanhf_p0NoFma : CertifiedAtanhf where
  fn := fastAtanhfFn false T "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (fastAtanhfFn_faithful false tabOK "mathri_atanhf_p0" .nearest)

/-- `atanhf_p0NoFma` is faithful in every rounding mode. -/
theorem atanhf_p0NoFma_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0NoFma.fn.runM m) 0 :=
  fastAtanhfFn_faithful false tabOK "mathri_atanhf_p0" m

end Mathri.Asinh.F32.P0.Inst
