/-
`mathri_exp2m1f_in`, the strict enclosure of `2^x - 1` in every rounding mode under the axiom of
`mathri_exp2m1f_cr`, `Mathri.TMD.exp2m1f_cell` (`Mathri.Exp2m1.e2m1fInFn_spec`): the kernel of
`mathri_exp2m1f_cr` inside the interval shell of the binary32 `b^x - 1` functions, with the ends of
a binary64 by `tail3FM` (the kernel is exact at the integers from `-24` to `24`, where `2^x - 1` is
a binary32). Its listed inputs are the exceptions of `mathri_exp2m1f_cr`, their hash and checks
(`Mathri.Exp2m1.F32.CR.Gen`): nothing of its own is generated. The kernel has no FMA. With FMA the
kernel in binary64 arithmetic of `Mathri.Exp2m1.wide2` with the neighbour test comes first in
round-to-nearest (`Mathri.Expm1.wideInFn`), and needs no axiom. The C runs both without the
rounding-mode guard (`Mathri.Registry.anyModesIn`).
Without FMA the same comes first on `Mathri.Exp2m1.wide2N`. With FMA the table kernel of `mathri_exp2m1f_cr` comes
first in the other modes (`Mathri.Exp2m1.F32.IN.DirTab`).
-/
module

public import Mathri.Exp2m1.F32.IN.Spec
public import Mathri.Exp2m1.F32.IN.DirTab
public import Mathri.Exp2m1.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp2m1.Promise
public import Mathri.Exp2m1.F32.NoFma.WideKer
public import Mathri.Exp2m1.F32.WideKer
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp2m1.F32.IN.Gen

open Mathri.Exp2m1

/-- The program on the kernel of `mathri_exp2m1f_cr` without FMA: the slow path, with FMA and without. -/
def fnCell : Mathri.IR.Fn1I := e2m1fInFn CR.Gen.E CR.Gen.H "mathri_exp2m1f_in_cell"

theorem specCell (m : Mathri.IR.Mode) : Exp2m1Spec32In (fnCell.runM m) :=
  e2m1fInFn_spec Mathri.TMD.exp2m1f_cell CR.Gen.excOK_ CR.Gen.nearOK CR.Gen.hashOK _ m

/-- `mathri_exp2m1f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := Mathri.Expm1.wideInFn wide2R wide2Hn (wide2NIR Mathri.Exp2.F64.CR.QuickData.T512) fnCell
  "exp2m1f_in_cell" "mathri_exp2m1f_in"

/-- **`mathri_exp2m1f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Exp2m1Spec32In (fnNoFma.runM m) :=
  wide2NIn_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 specCell _ _ m

/-- What runs in the other modes, and in round-to-nearest outside the range, with FMA: the table kernel of
`mathri_exp2m1f_cr` in front of `fnCell`. -/
def rest : Mathri.IR.Fn1I := DirTab.fn fnCell "exp2m1f_in_cell" fnCell "mathri_exp2m1f_in"

/-- `mathri_exp2m1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := Mathri.Expm1.wideInFn wide2R wide2Hn (wide2IR Mathri.Exp2.F64.CR.QuickData.T512) rest
  "exp2m1f_in_rest" "mathri_exp2m1f_in"

/-- **`mathri_exp2m1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2m1Spec32In (fn.runM m) :=
  wide2In_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    (fun m => DirTab.spec_of Mathri.TMD.exp2m1f_cell (specCell m) (specCell m) _ _) _ _ m

/-- The enclosure with FMA. -/
def certified : CertifiedExp2m1fIn where
  fn := fn
  theorem_ := "Mathri.Exp2m1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp2m1f_in` with FMA in every rounding mode. -/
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

/-- The enclosure without FMA. -/
def noFma : CertifiedExp2m1fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Exp2m1.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_exp2m1f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := exp2m1fIn
  onRun f := Exp2m1Spec32In f
  promise_iff f := by
    show Exp2m1Spec32In f.run ↔ Exp2m1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Exp2m1.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Exp2m1.F32.IN.Gen.specNoFma"

end Mathri.Exp2m1.F32.IN.Gen
