/-
`mathri_expf_p0_dir`: `mathri_expf_cr` on the hot path, and inside the shell of the family's ends
elsewhere (`Mathri.Exp2.e2FnGC`), faithful in every rounding mode on the axiom of `cr`
(`Mathri.Exp.efFnGC_spec`), with FMA (`certified`, `any`) and without (`noFma`, `noFma_any`). It
serves no name of its own: `mathri_expf_p6`, `_p16` and their FMA-free variants run it outside
round-to-nearest (`Mathri.Registry.altModes32`, `altModes32NoFma`), where `cr`'s own ends (`MAX`
for an overflow in round-down, the least subnormal for an underflow in round-up) are not the
family's.
-/
module

public import Mathri.Exp.F32.P0.DirSpec
public import Mathri.Exp.F32.P0.Spec
public import Mathri.Exp.F32.CR.GenFma
public import Mathri.Exp.F32.CR.NoFma

@[expose] public section

namespace Mathri.Exp.F32.P0.GenDir

open Mathri.Exp Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExpf where
  fn := e2FnGC 0x42b00000 wHiE32 wLoE32 CR.GenFma.fn "expf_cr_core" "mathri_expf_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDir.certified"
  sound := expSpec32_rn (efFnGC_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : ExpSpec32 (certified.fn.runM m) 0 :=
  efFnGC_spec CR.GenFma.spec _ _ m

/-- `cr` without FMA inside the ends. -/
def noFma : CertifiedExpf where
  fn := e2FnGC 0x42b00000 wHiE32 wLoE32 CR.NoFma.fn "expf_cr_core_nf" "mathri_expf_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDir.noFma"
  sound := expSpec32_rn (efFnGC_spec CR.NoFma.spec _ _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : ExpSpec32 (noFma.fn.runM m) 0 :=
  efFnGC_spec CR.NoFma.spec _ _ m

end Mathri.Exp.F32.P0.GenDir
