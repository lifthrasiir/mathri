/-
The FMA-free variant of `mathri_log1p_in`: the neighbour test of `Mathri.Log1p.F64.NoFma.Fn` for
`2^-26 ≤ |x| < 2^1019`, and `Mathri.Log1p.F64.IN.Inst.log1p_inNoFma` elsewhere and where the test fails, which alone
needs the axioms.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.IN.Inst

@[expose] public section

namespace Mathri.Log1p.F64.IN.NoFma

open Mathri.Log1p Mathri.Log1p.F64

def fast : CertifiedLog1pIn where
  fn := dnInFn true DDData.DN DDData.W 0x3e50000000000000#64 IN.Inst.log1p_inNoFma.fn "log1p_in_full_nf" "mathri_log1p_in"
  theorem_ := "Mathri.Log1p.F64.IN.NoFma.fast"
  sound := inProgN_spec DDData.instN IN.Inst.log1p_inNoFma.sound _ _

end Mathri.Log1p.F64.IN.NoFma
