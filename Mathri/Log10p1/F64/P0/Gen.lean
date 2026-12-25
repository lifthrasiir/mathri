/-
`mathri_log10p1_p0`: faithful, the kernel of `mathri_log10p1_cr`'s fast path without its rounding test
(`Mathri.Log1p.ddP0Fn`) for `2^-23 ≤ |x| < 2^1019`, with `Mathri.Log10p1.F64.P0.Inst.log10p1_p0` elsewhere. No axiom.
The FMA-free variant is a program of its own, in the same module as the latter.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.P0.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.P0.Gen

open Mathri.Log1p Mathri.Log10p1

def p0 : CertifiedLog10p1 where
  fn := ddP0Fn false DDData.D 0x3e80000000000000#64 Inst.log10p1_p0.fn "log10p1_p0_full" "mathri_log10p1_p0"
  p := 0
  theorem_ := "Mathri.Log10p1.F64.P0.Gen.p0"
  sound := p0Prog_spec DDData.inst Inst.log10p1_p0.sound (by decide +kernel) _ _

end Mathri.Log10p1.F64.P0.Gen
