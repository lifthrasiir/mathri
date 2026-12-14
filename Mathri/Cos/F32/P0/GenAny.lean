/-
`mathri_cosf_p0_any`: the binary64 program of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Gen`) without its
exceptions, with the index of its fast reduction corrected and the last rounding
`Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes):
faithful in every rounding mode with no axiom, with the kernel with FMA (`certified`, `any`) and its
FMA-free variant under the same name (`noFma`, `noFma_any`; `Mathri.Cos.anyCosFnG`), the program
that `mathri_cosf_p0` and `mathri_cosf_p3` run outside round-to-nearest.
-/
module

public import Mathri.Cos.F32.P0.AnySpec
public import Mathri.Sin.F32.P0.AnyKerFma
public import Mathri.Cos.F32.NoFma

@[expose] public section

namespace Mathri.Cos.F32.P0.GenAny

open Mathri.Sin Mathri.Cos

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedCosFull where
  fn := anyCosFnG .fma Mathri.Sin.F32.CR.Gen.W "mathri_cosf_p0_any"
  p := 0
  theorem_ := "Mathri.Cos.F32.P0.GenAny.certified"
  sound := anyCosFnG_faithful_rn .fma Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : CosSpecFull (certified.fn.runM m) 0 :=
  anyCosFnG_faithful .fma Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32 m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedCosFull where
  fn := anyCosFnG .plain Mathri.Sin.F32.CR.Gen.W "mathri_cosf_p0_any"
  p := 0
  theorem_ := "Mathri.Cos.F32.P0.GenAny.noFma"
  sound := anyCosFnG_faithful_rn .plain Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : CosSpecFull (noFma.fn.runM m) 0 :=
  anyCosFnG_faithful .plain Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32 m

end Mathri.Cos.F32.P0.GenAny
