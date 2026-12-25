/-
The FMA-free variant of `mathri_log2p1_p12`: within 2^12 ulp, as the quartic's
(`Mathri.Log1p.F64.NoFma.Mid`) with a cubic. No axiom.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P12.NoFma

open Mathri.Log1p Mathri.Log2p1 Mathri.Log2p1.F64

def p12 : CertifiedLog2p1 where
  fn := dnMidFn false false DDData.Q3 0x3e50000000000000#64 P0.Inst.noFma.fn "log2p1_p0_full_nf" "mathri_log2p1_p12"
  p := 12
  theorem_ := "Mathri.Log2p1.F64.P12.NoFma.p12"
  sound := midProgN_spec DDData.instQ3N P0.Inst.noFma.sound (by norm_num) (by decide +kernel) _ _

end Mathri.Log2p1.F64.P12.NoFma
