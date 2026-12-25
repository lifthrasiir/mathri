/-
`mathri_exp2m1f_p0_dir`: `mathri_exp2m1f_cr` with `+∞` for `MAX`, that is from `128` up
(`Mathri.Exp2.e2FnGM`), faithful in every rounding mode on the axiom `Mathri.TMD.exp2m1f_cell`
(`Mathri.Exp2m1.e2m1FnGM_spec`). It uses no FMA. It serves no name of its own: the FMA-free
`mathri_exp2m1f_p0`, `_p3` and `_p14` run it outside round-to-nearest
(`Mathri.Registry.altModes32NoFma`), where `cr`'s own overflow (`MAX` in round-down and
round-toward-zero) is not the family's `+∞`.
-/
module

public import Mathri.Exp2m1.F32.P0.DirSpec
public import Mathri.Exp2m1.F32.CR.Gen

@[expose] public section

namespace Mathri.Exp2m1.F32.P0.GenDir

open Mathri.Exp2m1 Mathri.Exp2

/-- `cr` with `+∞` from `128` up. -/
def certified : CertifiedExp2m1f where
  fn := e2FnGM CR.Gen.fn "mathri_exp2m1f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp2m1.F32.P0.GenDir.certified"
  sound := e2m1FnGM_spec_rn CR.Gen.spec _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2m1Spec32 (certified.fn.runM m) 0 :=
  e2m1FnGM_spec CR.Gen.spec _ m

end Mathri.Exp2m1.F32.P0.GenDir
