/-
`mathri_exp10m1f_p0_dir`: `mathri_exp10m1f_cr` with `+∞` for `MAX`, that is from `0x1.344136p5` up
(`Mathri.Exp2.e2FnGM`), faithful in every rounding mode on the axiom `Mathri.TMD.exp10m1f_cell`
(`Mathri.Exp10m1.x1FnGM_spec`). It uses no FMA. It serves no name of its own: the FMA-free
`mathri_exp10m1f_p0`, `_p4` and `_p14` run it outside round-to-nearest
(`Mathri.Registry.altModes32NoFma`), where `cr`'s own overflow (`MAX` in round-down and
round-toward-zero) is not the family's `+∞`.
-/
module

public import Mathri.Exp10m1.F32.P0.DirSpec
public import Mathri.Exp10m1.F32.CR.Gen

@[expose] public section

namespace Mathri.Exp10m1.F32.P0.GenDir

open Mathri.Exp10m1 Mathri.Exp2

/-- `cr` with `+∞` from `0x1.344136p5` up. -/
def certified : CertifiedExp10m1f where
  fn := e2FnGM CR.Gen.fn "mathri_exp10m1f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenDir.certified"
  sound := x1FnGM_spec_rn CR.Gen.spec _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10m1Spec32 (certified.fn.runM m) 0 :=
  x1FnGM_spec CR.Gen.spec _ m

end Mathri.Exp10m1.F32.P0.GenDir
