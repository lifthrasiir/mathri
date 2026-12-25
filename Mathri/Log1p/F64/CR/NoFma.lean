/-
The FMA-free variant of `mathri_log1p_cr`: the kernel and the rounding test of `Mathri.Log1p.F64.NoFma.Fn` for
`2^-26 ≤ |x| < 2^1019`, in front of `Mathri.Log1p.F64.CR.Inst.log1p_crNoFma`, under the axiom of its accurate paths.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.CR.Inst

@[expose] public section

namespace Mathri.Log1p.F64.CR.NoFma

open Mathri.Log1p Mathri.Log1p.F64

def cr : CertifiedLog1pCR where
  fn := dnCrFn true DDData.DN DDData.W 0x3e50000000000000#64 CR.Inst.log1p_crNoFma.fn "log1p_slow_nf" "mathri_log1p_cr"
  theorem_ := "Mathri.Log1p.F64.CR.NoFma.cr"
  sound := crProgN_spec DDData.instN CR.Inst.log1p_crNoFma.sound _ _

end Mathri.Log1p.F64.CR.NoFma
