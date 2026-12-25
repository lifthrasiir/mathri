/-
The FMA-free variant of `mathri_log10p1_cr`: the kernel and the rounding test of `Mathri.Log1p.F64.NoFma.Fn` for
`2^-23 ≤ |x| < 2^1019`, and
`lpTnCr` for `2^-1018 ≤ |x| < 2^-40`, in front of `Mathri.Log10p1.F64.CR.Inst.log10p1_crNoFma`, under the axiom of its accurate paths.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.CR.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.CR.NoFma

open Mathri.Log1p Mathri.Log10p1 Mathri.Log10p1.F64

def cr : CertifiedLog10p1CR where
  fn := dnCrFn false DDData.DN DDData.W 0x3e80000000000000#64 CR.Inst.log10p1_crNoFma.fn "log10p1_slow_nf" "mathri_log10p1_cr"
  theorem_ := "Mathri.Log10p1.F64.CR.NoFma.cr"
  sound := crProgN_spec DDData.instN CR.Inst.log10p1_crNoFma.sound _ _

end Mathri.Log10p1.F64.CR.NoFma
