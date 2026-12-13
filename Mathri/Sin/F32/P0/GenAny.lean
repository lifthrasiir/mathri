/-
`mathri_sinf_p0_any`: the binary64 program of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Gen`) without its
exceptions, with the index of its fast reduction corrected and its last rounding on the words
(`Mathri.Sin.anySinFn`): faithful in every rounding mode with no axiom (`any`), the program that
`mathri_sinf_p0` and `mathri_sinf_p3` run outside round-to-nearest.
-/
module

public import Mathri.Sin.F32.AnyMode.Spec
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.Sin.F32.P0.GenAny

open Mathri.Sin

/-- The faithful function, in every rounding mode. -/
def certified : CertifiedSinFull where
  fn := anySinFn Mathri.Sin.F32.CR.Gen.W "mathri_sinf_p0_any"
  p := 0
  theorem_ := "Mathri.Sin.F32.P0.GenAny.certified"
  sound := anySinFn_faithful_rn Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : SinSpecFull (certified.fn.runM m) 0 :=
  anySinFn_faithful Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdist32 m

end Mathri.Sin.F32.P0.GenAny
