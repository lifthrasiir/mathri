/-
`mathri_log10p1_in`, the strict enclosure of the binary64 `log10p1`: the kernel of `mathri_log10p1_cr`'s fast path with
the neighbour test (`Mathri.Log1p.ddInFn`) for `2^-23 ≤ |x| < 2^1019`,
`lpTnIn` for `2^-1018 ≤ |x| < 2^-40`, and `Mathri.Log10p1.F64.IN.Inst.log10p1_in`
elsewhere and where the test fails, which alone needs the axioms.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.IN.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.IN.Gen

open Mathri.Log1p Mathri.Log10p1

def fast : CertifiedLog10p1In where
  fn := ddInFn false DDData.D 0x3e80000000000000#64 Inst.log10p1_in.fn "log10p1_in_full" "mathri_log10p1_in"
  theorem_ := "Mathri.Log10p1.F64.IN.Gen.fast"
  sound := inProg_spec DDData.inst Inst.log10p1_in.sound _ _

end Mathri.Log10p1.F64.IN.Gen
