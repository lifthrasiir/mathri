/-
The FMA-free SPMD program of `cosf`: faithful in every rounding mode with no axiom (`certified`,
`any`): the program of the FMA-free SPMD `sinf` (`Mathri.Sin.F32.P0.NoFma`) at the index `i + 64`,
without the sign of the Payne–Hanek path, `1` below `2^-12`. It is meant for the SPMD versions:
scalar code runs `mathri_cosf_p0_scalar` (`Mathri.NoFma.cosfP0`), faster there.
-/
module

public import Mathri.Cos.F32.P0.NoFma.Spec
public import Mathri.Tan.F32.P0.NoFma.Cert
public import Mathri.Tan.F32.Inst

@[expose] public section

namespace Mathri.Cos.F32.P0.NoFma

open Mathri.Cos Mathri.Sin

/-- The faithful FMA-free function, in every rounding mode. -/
def certified : CertifiedCosFull where
  fn := ncFn Mathri.Tan.F32.P0.NoFma.Cert.poly Mathri.Sin.F32.CR.Gen.W "mathri_cosf_p0"
  p := 0
  theorem_ := "Mathri.Cos.F32.P0.NoFma.certified"
  sound := ncFn_faithful_rn Mathri.Tan.F32.P0.NoFma.Cert.inst Mathri.Tan.F32.Inst.inst _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : CosSpecFull (certified.fn.runM m) 0 :=
  ncFn_faithful Mathri.Tan.F32.P0.NoFma.Cert.inst Mathri.Tan.F32.Inst.inst _ m

end Mathri.Cos.F32.P0.NoFma