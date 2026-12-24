/-
`mathri_cbrtf_cr` (docs/cbrtf.md): the binary32 `cbrt`, correctly rounded in every rounding mode,
with no axiom: with FMA, a cubic on the binary32 word (`Mathri.Cbrt.F32.d3Fn_spec`); without
(`crNoFma`), the quintic of `Mathri.Cbrt.F32.Fn` (`Mathri.Cbrt.F32.fn_spec`).
-/
module

public import Mathri.Cbrt.F32.CR.D3Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.CR.Gen

/-- `mathri_cbrtf_cr`. -/
def fn : Mathri.IR.Fn1 := Mathri.Cbrt.F32.d3Fn

/-- **`mathri_cbrtf_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec32RM m (fn.runM m) := Mathri.Cbrt.F32.d3Fn_spec m

/-- `mathri_cbrtf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedCbrtfCR where
  fn := fn
  theorem_ := "Mathri.Cbrt.F32.CR.Gen.cr"
  sound := Mathri.Cbrt.F32.d3Fn_cr

/-- **The FMA-free `mathri_cbrtf_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem specNoFma (m : Mathri.IR.Mode) : CbrtSpec32RM m (Mathri.Cbrt.F32.fn.runM m) :=
  Mathri.Cbrt.F32.fn_spec m

/-- The FMA-free `mathri_cbrtf_cr`. -/
def crNoFma : CertifiedCbrtfCR where
  fn := Mathri.Cbrt.F32.fn
  theorem_ := "Mathri.Cbrt.F32.CR.Gen.crNoFma"
  sound := Mathri.Cbrt.F32.fn_cr

end Mathri.Cbrt.F32.CR.Gen
