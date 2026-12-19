/-
`mathri_exp2f_p0_dir`: `mathri_exp2f_cr` on the hot path, and inside the shell of the family's ends
elsewhere (`Mathri.Exp2.e2FnGC`), faithful in every rounding mode on the axiom of `cr`
(`Mathri.Exp2.e2FnGCD_spec`), with FMA (`certified`, `any`) and without (`noFma`, `noFma_any`). It
serves no name of its own: `mathri_exp2f_p6`, `_p16` and their FMA-free variants run it outside
round-to-nearest (`Mathri.Registry.altModes32`, `altModes32NoFma`), where `cr`'s own ends (`MAX`
for an overflow in round-down, the least subnormal for an underflow in round-up) are not the
family's.
-/
module

public import Mathri.Exp2.F32.P0.DirSpec
public import Mathri.Exp2.F32.P0.Spec
public import Mathri.Exp2.F32.CR.GenFma
public import Mathri.Exp2.F32.CR.NoFma

@[expose] public section

namespace Mathri.Exp2.F32.P0.GenDir

open Mathri.Exp2 Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExp2f where
  fn := e2FnGC 0x43000000 wHi32 wLo32 CR.GenFma.fn "exp2f_cr_core" "mathri_exp2f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDir.certified"
  sound := exp2Spec32_rn (e2FnGCD_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2Spec32 (certified.fn.runM m) 0 :=
  e2FnGCD_spec CR.GenFma.spec _ _ m

/-- `cr` without FMA inside the ends. -/
def noFma : CertifiedExp2f where
  fn := e2FnGC 0x43000000 wHi32 wLo32 CR.NoFma.fn "exp2f_cr_core_nf" "mathri_exp2f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDir.noFma"
  sound := exp2Spec32_rn (e2FnGCD_spec CR.NoFma.spec _ _ .nearest)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Exp2Spec32 (noFma.fn.runM m) 0 :=
  e2FnGCD_spec CR.NoFma.spec _ _ m

end Mathri.Exp2.F32.P0.GenDir
