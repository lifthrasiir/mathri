/-
`mathri_log2p1_cr`, the correctly rounded binary64 `log2p1`: the kernel of `Mathri.Log1p.F64.DDFn` with its
rounding test for `2^-23 ≤ |x| < 2^1019`, and
`lpTnCr` for `2^-1018 ≤ |x| < 2^-40`, in front of the program without it
(`Mathri.Log2p1.F64.CR.Inst.certified`, kept as the work version `mathri_log2p1_cr_base2`), under the axiom of its
accurate paths. The FMA-free variant is that program's.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.CR.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.CR.Gen

open Mathri.Log1p Mathri.Log2p1

/-- The correctly rounded function. -/
def cr : CertifiedLog2p1CR where
  fn := ddCrFn false DDData.D 0x3e80000000000000#64 Inst.certified.fn "log2p1_slow" "mathri_log2p1_cr"
  theorem_ := "Mathri.Log2p1.F64.CR.Gen.cr"
  sound := crProg_spec DDData.inst Inst.certified.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog2p1CR where
  fn := { Inst.certified.fn with name := "mathri_log2p1_cr_base2" }
  theorem_ := "Mathri.Log2p1.F64.CR.Gen.base2"
  sound := Inst.certified.sound

end Mathri.Log2p1.F64.CR.Gen
