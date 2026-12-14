/-
`mathri_asinhf_p0`, `mathri_acoshf_p0` and `mathri_atanhf_p0`: faithful in every rounding mode
with no axiom, with FMA (`<f>_p0`, `<f>_p0_any`: the binary64 `log2` kernel
`Mathri.Asinh.l64fKerIR`), and their FMA-free variants under the same names (`<f>_p0NoFma`,
`<f>_p0NoFma_any`: the kernel `Mathri.Log2.l64nKerIR`). All have the words of
`Mathri.Log2.F64.Data.W` and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Asinh.F32.P0.Spec`).
-/
module

public import Mathri.Asinh.F32.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F32.P0.Inst

open Mathri.Asinh Mathri.Log2.F64.Data
open Mathri.Log2.F64.Inst (inst pinst)

def asinhf_p0 : CertifiedAsinhf where
  fn := asinhfFnFma W "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.asinhf_p0"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (asinhfFnFma_faithful inst pinst _ .nearest)

/-- `asinhf_p0` is faithful in every rounding mode. -/
theorem asinhf_p0_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0.fn.runM m) 0 :=
  asinhfFnFma_faithful inst pinst _ m

def asinhf_p0NoFma : CertifiedAsinhf where
  fn := asinhfFnB W "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma"
  sound := fn1_rn (S := fun f => AsinhSpec32 f 0) (asinhfFnB_faithful inst pinst _ .nearest)

/-- `asinhf_p0NoFma` is faithful in every rounding mode. -/
theorem asinhf_p0NoFma_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0NoFma.fn.runM m) 0 :=
  asinhfFnB_faithful inst pinst _ m

def acoshf_p0 : CertifiedAcoshf where
  fn := acoshfFnFma W "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.acoshf_p0"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (acoshfFnFma_faithful inst pinst _ .nearest)

/-- `acoshf_p0` is faithful in every rounding mode. -/
theorem acoshf_p0_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0.fn.runM m) 0 :=
  acoshfFnFma_faithful inst pinst _ m

def acoshf_p0NoFma : CertifiedAcoshf where
  fn := acoshfFnB W "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma"
  sound := fn1_rn (S := fun f => AcoshSpec32 f 0) (acoshfFnB_faithful inst pinst _ .nearest)

/-- `acoshf_p0NoFma` is faithful in every rounding mode. -/
theorem acoshf_p0NoFma_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0NoFma.fn.runM m) 0 :=
  acoshfFnB_faithful inst pinst _ m

def atanhf_p0 : CertifiedAtanhf where
  fn := atanhfFnFma W "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.atanhf_p0"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (atanhfFnFma_faithful inst pinst _ .nearest)

/-- `atanhf_p0` is faithful in every rounding mode. -/
theorem atanhf_p0_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0.fn.runM m) 0 :=
  atanhfFnFma_faithful inst pinst _ m

def atanhf_p0NoFma : CertifiedAtanhf where
  fn := atanhfFnB W "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma"
  sound := fn1_rn (S := fun f => AtanhSpec32 f 0) (atanhfFnB_faithful inst pinst _ .nearest)

/-- `atanhf_p0NoFma` is faithful in every rounding mode. -/
theorem atanhf_p0NoFma_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0NoFma.fn.runM m) 0 :=
  atanhfFnB_faithful inst pinst _ m

end Mathri.Asinh.F32.P0.Inst
