/-
`mathri_tanf_p0` with FMA: faithful in every rounding mode with no axiom (`certified`, `any`). It
runs the tables of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Gen`), the kernel
`Mathri.Sin.KerImpl.fma` and the last rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words in the other modes (`Mathri.Tan.F32.P0.Spec`). Without FMA the
name runs `Mathri.Tan.F32.P0.NoFma`.
-/
module

public import Mathri.Tan.F32.P0.Spec
public import Mathri.Tan.F32.Inst
public import Mathri.Sin.F32.P0.AnyKerFma
public import Mathri.Tan.F32.P0.RowAny

@[expose] public section

namespace Mathri.Tan.F32.P0.Gen

open Mathri.Sin Mathri.Tan

/-- The program of round-to-nearest, itself faithful in every mode. -/
def base : IR.Fn1 := tfFnG .fma Mathri.Sin.F32.CR.Gen.W "mathri_tanf_p0"

theorem base_any (m : IR.Mode) : TanSpecFull (base.runM m) 0 := tfFnG_faithful .fma Mathri.Tan.F32.Inst.inst _ m

/-- `base`, and in the directed modes the row kernel where it applies. -/
def fn : IR.Fn1 := Row.rowFn base "tanf_p0_far"

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedTanFull where
  fn := fn
  p := 0
  theorem_ := "Mathri.Tan.F32.P0.Gen.certified"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ Row.rowFn_spec base_any _ .nearest

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : TanSpecFull (certified.fn.runM m) 0 := Row.rowFn_spec base_any _ m

end Mathri.Tan.F32.P0.Gen
