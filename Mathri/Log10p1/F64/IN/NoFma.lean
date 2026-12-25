/-
The FMA-free variant of `mathri_log10p1_in`: the neighbour test of `Mathri.Log1p.F64.NoFma.Fn` for
`2^-23 ≤ |x| < 2^1019`,
`lpTnIn` for `2^-1018 ≤ |x| < 2^-40`, and `Mathri.Log10p1.F64.IN.Inst.log10p1_inNoFma` elsewhere and where the test fails, which alone
needs the axioms.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.IN.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.IN.NoFma

open Mathri.Log1p Mathri.Log10p1 Mathri.Log10p1.F64

def fast : CertifiedLog10p1In where
  fn := dnInFn false DDData.DN DDData.W 0x3e80000000000000#64 IN.Inst.log10p1_inNoFma.fn "log10p1_in_full_nf" "mathri_log10p1_in"
  theorem_ := "Mathri.Log10p1.F64.IN.NoFma.fast"
  sound := inProgN_spec DDData.instN IN.Inst.log10p1_inNoFma.sound _ _

end Mathri.Log10p1.F64.IN.NoFma
