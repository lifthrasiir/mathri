/-
`mathri_log1p_in`, the strict enclosure of the binary64 `log1p`: the kernel of `mathri_log1p_cr`'s fast path with
the neighbour test (`Mathri.Log1p.ddInFn`) for `2^-26 ≤ |x| < 2^1019`, and `Mathri.Log1p.F64.IN.Inst.log1p_in`
elsewhere and where the test fails, which alone needs the axioms.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.IN.Inst

@[expose] public section

namespace Mathri.Log1p.F64.IN.Gen

open Mathri.Log1p Mathri.Log1p

def fast : CertifiedLog1pIn where
  fn := ddInFn true DDData.D 0x3e50000000000000#64 Inst.log1p_in.fn "log1p_in_full" "mathri_log1p_in"
  theorem_ := "Mathri.Log1p.F64.IN.Gen.fast"
  sound := inProg_spec DDData.inst Inst.log1p_in.sound _ _

end Mathri.Log1p.F64.IN.Gen
