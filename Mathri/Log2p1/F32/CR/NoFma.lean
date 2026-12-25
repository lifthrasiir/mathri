/-
`mathri_log2p1f_cr_v` without FMA (docs/log1pf.md): the program of `Mathri.Log2p1.F32.CR.GenV` with every FMA a
product and a sum, around the slow program without FMA. What the SPMD versions of `mathri_log2p1f_cr` run on
x86 without FMA.
-/
module

public import Mathri.Log2p1.F32.CR.GenV
public import Mathri.Log2p1.F32.CR.Gen

@[expose] public section

namespace Mathri.Log2p1.F32.CR.NoFma

/-- `mathri_log2p1f_cr_v` without FMA. -/
def fn : Mathri.IR.Fn1 := GenV.fnOf true Mathri.Log2p1.F32.CR.Gen.fn "log2p1f_cr_slow_nf"

/-- **It is correctly rounded in every rounding mode**, under `Mathri.TMD.log2p1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log2p1Spec32RM m (fn.runM m) :=
  GenV.specOf true Mathri.Log2p1.F32.CR.Gen.spec _ m

/-- `mathri_log2p1f_cr_v` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog2p1fCR where
  fn := fn
  theorem_ := "Mathri.Log2p1.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log2p1Spec32CR_of_RM (spec .nearest)

end Mathri.Log2p1.F32.CR.NoFma
