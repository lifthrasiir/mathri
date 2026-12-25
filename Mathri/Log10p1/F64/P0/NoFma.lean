/-
The FMA-free variant of `mathri_log10p1_p0`: `h + l` of `Mathri.Log1p.F64.NoFma.Fn` for `2^-23 ≤ |x| < 2^1019`,
faithful, with `Mathri.Log10p1.F64.P0.Inst.log10p1_p0NoFma` elsewhere. No axiom.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.P0.NoFma

open Mathri.Log1p Mathri.Log10p1 Mathri.Log10p1.F64

def p0 : CertifiedLog10p1 where
  fn := dnP0Fn false DDData.DN DDData.W 0x3e80000000000000#64 P0.Inst.log10p1_p0NoFma.fn "log10p1_p0_full_nf" "mathri_log10p1_p0"
  p := 0
  theorem_ := "Mathri.Log10p1.F64.P0.NoFma.p0"
  sound := p0ProgN_spec DDData.instN P0.Inst.log10p1_p0NoFma.sound (by decide +kernel) _ _

end Mathri.Log10p1.F64.P0.NoFma
