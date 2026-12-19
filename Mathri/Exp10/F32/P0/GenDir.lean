/-
`mathri_exp10f_p0_dir`: `mathri_exp10f_cr` on `|x| < 37.5`, and inside the shell of the
family's ends elsewhere (`Mathri.Exp2.e2FnGC`), faithful in every rounding mode on the axiom `Mathri.TMD.exp10f_cell`
(`Mathri.Exp10.e10FnGC_spec`), with FMA (`certified`, `any`) and without (`noFma`, `noFma_any`). It
serves no name of its own: `mathri_exp10f_p7`, `_p16` and the FMA-free `_p6`, `_p16` run it outside
round-to-nearest (`Mathri.Registry.altModes32`, `altModes32NoFma`), where `cr`'s own ends (`MAX`
for an overflow in round-down, the least subnormal for an underflow in round-up) are not the
family's.
-/
module

public import Mathri.Exp10.F32.P0.DirSpec
public import Mathri.Exp10.F32.CR.GenFma
public import Mathri.Exp10.F32.CR.NoFma

@[expose] public section

namespace Mathri.Exp10.F32.P0.GenDir

open Mathri.Exp10 Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExp10f where
  fn := e2FnGC 0x42160000 wHiT32 wLoT32 CR.GenFma.fn "exp10f_cr_core"
    "mathri_exp10f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenDir.certified"
  sound := exp10Spec32_rn (e10FnGC_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10Spec32 (certified.fn.runM m) 0 :=
  e10FnGC_spec CR.GenFma.spec _ _ m

/-- `cr` without FMA inside the ends. -/
def noFma : CertifiedExp10f where
  fn := e2FnGC 0x42160000 wHiT32 wLoT32 CR.NoFma.fn "exp10f_cr_core_nf"
    "mathri_exp10f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenDir.noFma"
  sound := exp10Spec32_rn (e10FnGC_spec CR.NoFma.spec _ _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Exp10Spec32 (noFma.fn.runM m) 0 :=
  e10FnGC_spec CR.NoFma.spec _ _ m

end Mathri.Exp10.F32.P0.GenDir
