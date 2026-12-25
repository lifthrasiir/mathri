/-
The FMA-free variant of `mathri_log2p1_cr`: the kernel and the rounding test of `Mathri.Log1p.F64.NoFma.Fn` for
`2^-23 ≤ |x| < 2^1019`, and
`lpTnCr` for `2^-1018 ≤ |x| < 2^-40`, in front of `Mathri.Log2p1.F64.CR.Inst.noFma`, under the axiom of its accurate paths.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.CR.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.CR.NoFma

open Mathri.Log1p Mathri.Log2p1 Mathri.Log2p1.F64

def cr : CertifiedLog2p1CR where
  fn := dnCrFn false DDData.DN DDData.W 0x3e80000000000000#64 CR.Inst.noFma.fn "log2p1_slow_nf" "mathri_log2p1_cr"
  theorem_ := "Mathri.Log2p1.F64.CR.NoFma.cr"
  sound := crProgN_spec DDData.instN CR.Inst.noFma.sound _ _

end Mathri.Log2p1.F64.CR.NoFma
