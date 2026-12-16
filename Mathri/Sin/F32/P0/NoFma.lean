/-
The FMA-free SPMD program of `sinf`: faithful in every rounding mode with no axiom (`certified`,
`any`), in binary64 without FMA and without tables below `2^20`. It shares the reductions, the
polynomials and the last rounding of the FMA-free `mathri_tanf_p0` (`Mathri.Tan.F32.P0.NoFma`) and
picks `±s` or `±c` by the quadrant on the words (`Mathri.Sin.nsKIR`). It is meant for the SPMD
versions: scalar code runs `mathri_sinf_p0_scalar` (`Mathri.NoFma.sinfP0`), faster there.
-/
module

public import Mathri.Sin.F32.P0.NoFma.Spec
public import Mathri.Tan.F32.P0.NoFma.Cert
public import Mathri.Tan.F32.Inst

@[expose] public section

namespace Mathri.Sin.F32.P0.NoFma

open Mathri.Sin

/-- The faithful FMA-free function, in every rounding mode. -/
def certified : CertifiedSinFull where
  fn := nsFn Mathri.Tan.F32.P0.NoFma.Cert.poly Mathri.Sin.F32.CR.Gen.W "mathri_sinf_p0"
  p := 0
  theorem_ := "Mathri.Sin.F32.P0.NoFma.certified"
  sound := nsFn_faithful_rn Mathri.Tan.F32.P0.NoFma.Cert.inst Mathri.Tan.F32.Inst.inst _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : SinSpecFull (certified.fn.runM m) 0 :=
  nsFn_faithful Mathri.Tan.F32.P0.NoFma.Cert.inst Mathri.Tan.F32.Inst.inst _ m

end Mathri.Sin.F32.P0.NoFma