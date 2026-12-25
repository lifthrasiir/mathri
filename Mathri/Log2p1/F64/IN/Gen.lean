/-
`mathri_log2p1_in`, the strict enclosure of the binary64 `log2p1`: the kernel of `mathri_log2p1_cr`'s fast path with
the neighbour test (`Mathri.Log1p.ddInFn`) for `2^-23 ≤ |x| < 2^1019`,
`lpTnIn` for `2^-1018 ≤ |x| < 2^-40`, and `Mathri.Log2p1.F64.IN.Inst.certified`
elsewhere and where the test fails, which alone needs the axioms.
-/
module

public import Mathri.Log2p1.F64.DDProg
public import Mathri.Log2p1.F64.DDData
public import Mathri.Log2p1.F64.IN.Inst

@[expose] public section

namespace Mathri.Log2p1.F64.IN.Gen

open Mathri.Log1p Mathri.Log2p1

def fast : CertifiedLog2p1In where
  fn := ddInFn false DDData.D 0x3e80000000000000#64 Inst.certified.fn "log2p1_in_full" "mathri_log2p1_in"
  theorem_ := "Mathri.Log2p1.F64.IN.Gen.fast"
  sound := inProg_spec DDData.inst Inst.certified.sound _ _

end Mathri.Log2p1.F64.IN.Gen
