/-
`mathri_exp2m1f_in`, the strict enclosure of `2^x - 1` in every rounding mode under the axiom of
`mathri_exp2m1f_cr`, `Mathri.TMD.exp2m1f_cell` (`Mathri.Exp2m1.e2m1fInFn_spec`): the kernel of
`mathri_exp2m1f_cr` inside the interval shell of the binary32 `b^x - 1` functions, with the ends
of a binary64 by `tail3FM` (the kernel is exact at the integers from `-24` to `24`, where
`2^x - 1` is a binary32). Its listed inputs are the exceptions of `mathri_exp2m1f_cr`, their hash and checks
(`Mathri.Exp2m1.F32.CR.Gen`): nothing of its own is generated. The kernel has no FMA: one program
serves both targets. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Exp2m1.F32.IN.Spec
public import Mathri.Exp2m1.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp2m1.Promise

@[expose] public section

namespace Mathri.Exp2m1.F32.IN.Gen

open Mathri.Exp2m1

/-- `mathri_exp2m1f_in`. -/
def fn : Mathri.IR.Fn1I := e2m1fInFn CR.Gen.E CR.Gen.H "mathri_exp2m1f_in"

/-- **`mathri_exp2m1f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2m1Spec32In (fn.runM m) :=
  e2m1fInFn_spec Mathri.TMD.exp2m1f_cell CR.Gen.excOK_ CR.Gen.nearOK CR.Gen.hashOK _ m

/-- The enclosure. -/
def certified : CertifiedExp2m1fIn where
  fn := fn
  theorem_ := "Mathri.Exp2m1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp2m1f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp2m1fIn
  onRun f := Exp2m1Spec32In f
  promise_iff f := by
    show Exp2m1Spec32In f.run ↔ Exp2m1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp2m1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp2m1.F32.IN.Gen.spec"

end Mathri.Exp2m1.F32.IN.Gen
