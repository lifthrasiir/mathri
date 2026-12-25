/-
The FMA-free variant of `mathri_log2p1_p0`: `h + l` of `Mathri.Log1p.F64.NoFma.Fn` for `2^-23 ≤ |x| < 2^1019`,
faithful, with `Mathri.Log2p1.F64.P0.Inst.noFma` elsewhere. No axiom.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.P0.NoFma

open Mathri.Log1p Mathri.Log2p1 Mathri.Log2p1.F64

def p0 : CertifiedLog2p1 where
  fn := dnP0Fn false DDData.DN DDData.W 0x3e80000000000000#64 P0.Inst.noFma.fn "log2p1_p0_full_nf" "mathri_log2p1_p0"
  p := 0
  theorem_ := "Mathri.Log2p1.F64.P0.NoFma.p0"
  sound := p0ProgN_spec DDData.instN P0.Inst.noFma.sound (by decide +kernel) _ _

end Mathri.Log2p1.F64.P0.NoFma
