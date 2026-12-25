/-
`mathri_log10p1_cr`, the correctly rounded binary64 `log10p1`: the kernel of `Mathri.Log1p.F64.DDFn` with its
rounding test for `2^-23 ≤ |x| < 2^1019`, and
`lpTnCr` for `2^-1018 ≤ |x| < 2^-40`, in front of the program without it
(`Mathri.Log10p1.F64.CR.Inst.log10p1_cr`, kept as the work version `mathri_log10p1_cr_base2`), under the axiom of its
accurate paths. The FMA-free variant is that program's.
-/
module

public import Mathri.Log10p1.F64.DDProg
public import Mathri.Log10p1.F64.DDData
public import Mathri.Log10p1.F64.CR.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.CR.Gen

open Mathri.Log1p Mathri.Log10p1

/-- The correctly rounded function. -/
def cr : CertifiedLog10p1CR where
  fn := ddCrFn false DDData.D 0x3e80000000000000#64 Inst.log10p1_cr.fn "log10p1_slow" "mathri_log10p1_cr"
  theorem_ := "Mathri.Log10p1.F64.CR.Gen.cr"
  sound := crProg_spec DDData.inst Inst.log10p1_cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog10p1CR where
  fn := { Inst.log10p1_cr.fn with name := "mathri_log10p1_cr_base2" }
  theorem_ := "Mathri.Log10p1.F64.CR.Gen.base2"
  sound := Inst.log10p1_cr.sound

end Mathri.Log10p1.F64.CR.Gen
