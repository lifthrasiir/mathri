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

@[expose] public section

namespace Mathri.Tan.F32.P0.Gen

open Mathri.Sin Mathri.Tan

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedTanFull where
  fn := tfFnG .fma Mathri.Sin.F32.CR.Gen.W "mathri_tanf_p0"
  p := 0
  theorem_ := "Mathri.Tan.F32.P0.Gen.certified"
  sound := tfFnG_faithful_rn .fma Mathri.Tan.F32.Inst.inst _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : TanSpecFull (certified.fn.runM m) 0 :=
  tfFnG_faithful .fma Mathri.Tan.F32.Inst.inst _ m

end Mathri.Tan.F32.P0.Gen
