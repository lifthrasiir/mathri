/-
`mathri_cosf_p0_any`: the binary64 program of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Gen`) without its
exceptions, with the index of its fast reduction corrected and its last rounding on the words
(`Mathri.Cos.anyCosFn`): faithful in every rounding mode with no axiom (`any`), the program that
`mathri_cosf_p0` and `mathri_cosf_p3` run outside round-to-nearest.
-/
module

public import Mathri.Cos.F32.AnyMode.Spec
public import Mathri.Cos.F32.NoFma

@[expose] public section

namespace Mathri.Cos.F32.P0.GenAny

open Mathri.Sin Mathri.Cos

/-- The faithful function, in every rounding mode. -/
def certified : CertifiedCosFull where
  fn := anyCosFn Mathri.Sin.F32.CR.Gen.W "mathri_cosf_p0_any"
  p := 0
  theorem_ := "Mathri.Cos.F32.P0.GenAny.certified"
  sound := anyCosFn_faithful_rn Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : CosSpecFull (certified.fn.runM m) 0 :=
  anyCosFn_faithful Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W _
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.NoFma.hdistCos32 m

end Mathri.Cos.F32.P0.GenAny
