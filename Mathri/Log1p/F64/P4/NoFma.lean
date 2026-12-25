/-
The FMA-free `mathri_log1p_p4`: within 2^4 ulp, the kernel of the FMA-free `mathri_log1p_cr` without compensation
and with a quartic (`Mathri.Log1p.F64.NoFma.Mid`) for `2^-26 ≤ |x| < 2^1019`, with
`Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma` elsewhere. No axiom.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P4.NoFma

open Mathri.Log1p Mathri.Log1p.F64

def p4 : CertifiedLog1p where
  fn := dnMidFn true true DDData.Q4 0x3e50000000000000#64 P0.Inst.log1p_p0NoFma.fn "log1p_p0_full_nf" "mathri_log1p_p4"
  p := 4
  theorem_ := "Mathri.Log1p.F64.P4.NoFma.p4"
  sound := midProgN_spec DDData.instQ4 P0.Inst.log1p_p0NoFma.sound (by decide +kernel) _ _

end Mathri.Log1p.F64.P4.NoFma
