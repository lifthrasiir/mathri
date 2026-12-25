/-
`mathri_exp10m1f_in`, the strict enclosure of `10^x - 1` in every rounding mode under the axiom of
`mathri_exp10m1f_cr`, `Mathri.TMD.exp10m1f_cell` (`Mathri.Exp10m1.x1InFn_spec`): the kernel and the
exceptions of `mathri_exp10m1f_cr` (`Mathri.Exp10m1.F32.CR.Gen`, checked there) inside the interval
shell of the binary32 `b^x - 1` functions. The program has no FMA. With FMA the kernel in binary64
arithmetic of `Mathri.Exp10m1.wide10` with the neighbour test comes first in round-to-nearest
(`Mathri.Expm1.wideInFn`), and needs no axiom. The C runs both without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
Without FMA the same comes first on `Mathri.Exp10m1.wide10N`.
-/
module

public import Mathri.Exp10m1.F32.IN.Spec
public import Mathri.Exp10m1.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp10m1.Promise
public import Mathri.Exp10m1.F32.NoFma.WideKer
public import Mathri.Exp10m1.F32.WideKer
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp10m1.F32.IN.Gen

open Mathri.Exp10m1 Mathri.Exp10m1.F32.Data

/-- The program on the kernel of `mathri_exp10m1f_cr` without FMA: the slow path, with FMA and without. -/
def fnCell : Mathri.IR.Fn1I := x1InFn W CR.Gen.X CR.Gen.H "mathri_exp10m1f_in_cell"

theorem specCell (m : Mathri.IR.Mode) : Exp10m1Spec32In (fnCell.runM m) :=
  x1InFn_spec CR.Gen.ok Mathri.TMD.exp10m1f_cell CR.Gen.hashOK _ m

/-- `mathri_exp10m1f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := Mathri.Expm1.wideInFn wide10R wide10Hn (wide10NIR Mathri.Exp2.F64.CR.QuickData.T512) fnCell
  "exp10m1f_in_cell" "mathri_exp10m1f_in"

/-- **`mathri_exp10m1f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Exp10m1Spec32In (fnNoFma.runM m) :=
  wide10NIn_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 specCell _ _ m

/-- `mathri_exp10m1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := Mathri.Expm1.wideInFn wide10R wide10Hn (wide10IR Mathri.Exp2.F64.CR.QuickData.T512) fnCell
  "exp10m1f_in_cell" "mathri_exp10m1f_in"

/-- **`mathri_exp10m1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp10m1Spec32In (fn.runM m) :=
  wide10In_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 specCell _ _ m

/-- The enclosure with FMA. -/
def certified : CertifiedExp10m1fIn where
  fn := fn
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp10m1f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := exp10m1fIn
  onRun f := Exp10m1Spec32In f
  promise_iff f := by
    show Exp10m1Spec32In f.run ↔ Exp10m1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp10m1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.spec"

/-- The enclosure without FMA. -/
def noFma : CertifiedExp10m1fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_exp10m1f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := exp10m1fIn
  onRun f := Exp10m1Spec32In f
  promise_iff f := by
    show Exp10m1Spec32In f.run ↔ Exp10m1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Exp10m1.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.specNoFma"

end Mathri.Exp10m1.F32.IN.Gen
