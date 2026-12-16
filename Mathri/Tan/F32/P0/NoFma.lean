/-
The FMA-free `mathri_tanf_p0`: faithful in every rounding mode with no axiom (`certified`,
`any`), in binary64 without FMA and without tables below `2^20`. The reductions and the last
rounding are those of `Mathri.Tan.F32.P0.Gen` (`tfRedM`, Payne–Hanek on the words of
`mathri_sinf_cr`, `Mathri.F32.rndBIR`); the kernel is `sin` and `cos` of `π·y/128`, `|y| ≤ 32.52`,
by two polynomials in `y²` (`Mathri.Tan.F32.P0.NoFma.Cert`), quotient picked by the quadrant
(`Mathri.Tan.nfQIR`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Spec
public import Mathri.Tan.F32.P0.NoFma.Cert
public import Mathri.Tan.F32.Inst

@[expose] public section

namespace Mathri.Tan.F32.P0.NoFma

open Mathri.Tan

/-- The faithful FMA-free function, in every rounding mode. -/
def certified : CertifiedTanFull where
  fn := nfFn Cert.poly Mathri.Sin.F32.CR.Gen.W "mathri_tanf_p0"
  p := 0
  theorem_ := "Mathri.Tan.F32.P0.NoFma.certified"
  sound := nfFn_faithful_rn Cert.inst Mathri.Tan.F32.Inst.inst _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : TanSpecFull (certified.fn.runM m) 0 :=
  nfFn_faithful Cert.inst Mathri.Tan.F32.Inst.inst _ m

end Mathri.Tan.F32.P0.NoFma
