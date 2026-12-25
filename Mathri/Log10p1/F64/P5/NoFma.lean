/-
The FMA-free `mathri_log10p1_p5`: within 2^5 ulp, the kernel of the FMA-free `mathri_log10p1_cr` without compensation
and with a quartic (`Mathri.Log1p.F64.NoFma.Mid`) for `2^-26 ≤ |x| < 2^1019`, with
`Mathri.Log10p1.F64.P0.Inst.log10p1_p0NoFma` elsewhere. No axiom.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.P5.NoFma

open Mathri.Log1p Mathri.Log10p1 Mathri.Log10p1.F64

def p5 : CertifiedLog10p1 where
  fn := dnMidFn false true DDData.Q4 0x3e50000000000000#64 P0.Inst.log10p1_p0NoFma.fn "log10p1_p0_full_nf" "mathri_log10p1_p5"
  p := 5
  theorem_ := "Mathri.Log10p1.F64.P5.NoFma.p5"
  sound := midProgN_spec DDData.instQ4N P0.Inst.log10p1_p0NoFma.sound (by norm_num) (by decide +kernel) _ _

end Mathri.Log10p1.F64.P5.NoFma
