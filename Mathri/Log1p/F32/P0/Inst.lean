/-
`mathri_log1pf_p0`: faithful in every rounding mode with no axiom, with FMA (`log1pf_p0`,
`log1pf_p0_any`: the binary64 `log2` kernel `Mathri.Asinh.l64fKerIR`), and its FMA-free variant
under the same name (`log1pf_p0NoFma`, `log1pf_p0NoFma_any`: the kernel `Mathri.Log2.l64nKerIR`),
a program of its own. Both have the words of `Mathri.Log2.F64.Data.W` and the last rounding
`Mathri.F32.rndBIR` (`Mathri.Log1p.F32.P0.Spec`).
-/
module

public import Mathri.Log1p.F32.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log1p.F32.P0.Inst

open Mathri.Log1p Mathri.Log2.F64.Data
open Mathri.Log2.F64.Inst (inst pinst)

def log1pf_p0 : CertifiedLog1pf where
  fn := log1pfFnFma W "mathri_log1pf_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F32.P0.Inst.log1pf_p0"
  sound := fn1_rn (S := fun f => Log1pSpec32 f 0)
    (log1pfFnFma_faithful inst pinst _ .nearest)

/-- `log1pf_p0` is faithful in every rounding mode. -/
theorem log1pf_p0_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pf_p0.fn.runM m) 0 :=
  log1pfFnFma_faithful inst pinst _ m

def log1pf_p0NoFma : CertifiedLog1pf where
  fn := log1pfFnB W "mathri_log1pf_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F32.P0.Inst.log1pf_p0NoFma"
  sound := fn1_rn (S := fun f => Log1pSpec32 f 0)
    (log1pfFnB_faithful inst pinst _ .nearest)

/-- `log1pf_p0NoFma` is faithful in every rounding mode. -/
theorem log1pf_p0NoFma_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pf_p0NoFma.fn.runM m) 0 :=
  log1pfFnB_faithful inst pinst _ m

end Mathri.Log1p.F32.P0.Inst
