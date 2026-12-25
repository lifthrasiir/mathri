/-
`mathri_log1p_p0`: faithful, the kernel of `mathri_log1p_cr`'s fast path without its rounding test
(`Mathri.Log1p.ddP0Fn`) for `2^-26 ≤ |x| < 2^1019`, with `Mathri.Log1p.F64.P0.Inst.log1p_p0` elsewhere. No axiom.
The FMA-free variant is a program of its own, in the same module as the latter.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P0.Gen

open Mathri.Log1p Mathri.Log1p

def p0 : CertifiedLog1p where
  fn := ddP0Fn true DDData.D 0x3e50000000000000#64 Inst.log1p_p0.fn "log1p_p0_full" "mathri_log1p_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F64.P0.Gen.p0"
  sound := p0Prog_spec DDData.inst Inst.log1p_p0.sound (by decide +kernel) _ _

end Mathri.Log1p.F64.P0.Gen
