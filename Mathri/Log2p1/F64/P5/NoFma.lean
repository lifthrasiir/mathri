/-
The FMA-free `mathri_log2p1_p5`: within 2^5 ulp, the kernel of the FMA-free `mathri_log2p1_cr` without compensation
and with a quartic (`Mathri.Log1p.F64.NoFma.Mid`) for `2^-26 ≤ |x| < 2^1019`, with
`Mathri.Log2p1.F64.P0.Inst.noFma` elsewhere. No axiom.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P5.NoFma

open Mathri.Log1p Mathri.Log2p1 Mathri.Log2p1.F64

def p5 : CertifiedLog2p1 where
  fn := dnMidFn false true DDData.Q4 0x3e50000000000000#64 P0.Inst.noFma.fn "log2p1_p0_full_nf" "mathri_log2p1_p5"
  p := 5
  theorem_ := "Mathri.Log2p1.F64.P5.NoFma.p5"
  sound := midProgN_spec DDData.instQ4N P0.Inst.noFma.sound (by norm_num) (by decide +kernel) _ _

end Mathri.Log2p1.F64.P5.NoFma
