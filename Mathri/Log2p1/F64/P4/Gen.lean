/-
`mathri_log2p1_p4`: within 2^4 ulp, the kernel of `mathri_log2p1_cr`'s fast path without compensation and with a
quartic (`Mathri.Log1p.F64.DDMid`) for `2^-26 ≤ |x| < 2^1019`, with `Mathri.Log2p1.F64.P0.Inst.certified` elsewhere.
It needs FMA. No axiom.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P4.Gen

open Mathri.Log1p Mathri.Log2p1

def p4 : CertifiedLog2p1 where
  fn := ddMidFn false true DDData.Q4 0x3e50000000000000#64 P0.Inst.certified.fn "log2p1_p0_full" "mathri_log2p1_p4"
  p := 4
  theorem_ := "Mathri.Log2p1.F64.P4.Gen.p4"
  sound := midProg_spec DDData.instQ4 P0.Inst.certified.sound (by decide +kernel) _ _

end Mathri.Log2p1.F64.P4.Gen
