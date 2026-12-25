/-
The FMA-free variant of `mathri_log1p_p0`: `h + l` of `Mathri.Log1p.F64.NoFma.Fn` for `2^-26 ≤ |x| < 2^1019`,
faithful, with `Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma` elsewhere. No axiom.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P0.NoFma

open Mathri.Log1p Mathri.Log1p.F64

def p0 : CertifiedLog1p where
  fn := dnP0Fn true DDData.DN DDData.W 0x3e50000000000000#64 P0.Inst.log1p_p0NoFma.fn "log1p_p0_full_nf" "mathri_log1p_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F64.P0.NoFma.p0"
  sound := p0ProgN_spec DDData.instN P0.Inst.log1p_p0NoFma.sound (by decide +kernel) _ _

end Mathri.Log1p.F64.P0.NoFma
