/-
`mathri_sinf_p0_any`: the binary64 program of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Gen`) without its
exceptions, with the index of its fast reduction corrected and the last rounding
`Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes):
faithful in every rounding mode with no axiom, with the kernel with FMA (`certified`, `any`) and its
FMA-free variant under the same name (`noFma`, `noFma_any`; `Mathri.Sin.anySinFnG`), the program
that `mathri_sinf_p0` and `mathri_sinf_p3` run outside round-to-nearest.
-/
module

public import Mathri.Sin.F32.P0.AnySpec
public import Mathri.Sin.F32.P0.AnyKerFma
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.Sin.F32.P0.GenAny

open Mathri.Sin

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedSinFull where
  fn := anySinFnG .fma Mathri.Sin.F32.CR.Gen.W "mathri_sinf_p0_any"
  p := 0
  theorem_ := "Mathri.Sin.F32.P0.GenAny.certified"
  sound := anySinFnG_faithful_rn .fma Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : SinSpecFull (certified.fn.runM m) 0 :=
  anySinFnG_faithful .fma Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32 m

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedSinFull where
  fn := anySinFnG .plain Mathri.Sin.F32.CR.Gen.W "mathri_sinf_p0_any"
  p := 0
  theorem_ := "Mathri.Sin.F32.P0.GenAny.noFma"
  sound := anySinFnG_faithful_rn .plain Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : SinSpecFull (noFma.fn.runM m) 0 :=
  anySinFnG_faithful .plain Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32 m

end Mathri.Sin.F32.P0.GenAny
