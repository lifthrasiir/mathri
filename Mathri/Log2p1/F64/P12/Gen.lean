/-
`mathri_log2p1_p12`: within 2^12 ulp, the kernel of `mathri_log2p1_cr`'s fast path without compensation and with a
cubic (`Mathri.Log1p.F64.DDMid`) for `2^-26 ≤ |x| < 2^1019`, with `Mathri.Log2p1.F64.P0.Inst.certified` elsewhere.
It needs FMA. No axiom.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P12.Gen

open Mathri.Log1p Mathri.Log2p1

def p12 : CertifiedLog2p1 where
  fn := ddMidFn false false DDData.Q3 0x3e50000000000000#64 P0.Inst.certified.fn "log2p1_p0_full" "mathri_log2p1_p12"
  p := 12
  theorem_ := "Mathri.Log2p1.F64.P12.Gen.p12"
  sound := midProg_spec DDData.instQ3 P0.Inst.certified.sound (by decide +kernel) _ _

end Mathri.Log2p1.F64.P12.Gen
