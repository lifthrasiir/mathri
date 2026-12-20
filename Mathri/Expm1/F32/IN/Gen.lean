/-
`mathri_expm1f_in`, the strict enclosure of `e^x - 1` in every rounding mode under the axiom of
`mathri_expm1f_cr`, `Mathri.TMD.expm1f_cell` (`Mathri.Expm1.e1InFn_spec`): the kernel of
`mathri_expm1f_cr` (`Mathri.Expm1.F32.CR.GenFma` with FMA, `Mathri.Expm1.F32.CR.Gen` without)
inside the interval shell of the binary32 `b^x - 1` functions. The inputs of the axiom whose kernel
binary64 `_cr` does not check in the cell itself (it checks only that the two round alike), and the
one exception of `_cr`, are listed with the midpoint of their cell
(`Mathri.Expm1.F32.IN.Data`, written by `tools/gen_in_cells.py … --signed --only …`); every other
listed input is evaluated by `_cr`'s certificates. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Expm1.F32.IN.Spec
public import Mathri.Expm1.F32.IN.Data
public import Mathri.Expm1.F32.CR.Gen
public import Mathri.Expm1.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Expm1.Promise

@[expose] public section

namespace Mathri.Expm1.F32.IN.Gen

open Mathri.Expm1 Mathri.Sinh Mathri.CellPoly
open Mathri.Expm1.F32.IN.Data

theorem excOK : e1ExcOK E Mathri.TMD.expm1fCellNear = true := by decide +kernel

theorem exOK : (E.map Prod.fst).contains wEx = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem same : hcpEvSame E (Mathri.Expm1.F32.CR.Cert.ev0 ++ Mathri.Expm1.F32.CR.Cert.ev1 ++
    Mathri.Expm1.F32.CR.Cert.ev2 ++ Mathri.Expm1.F32.CR.Cert.ev3 ++ Mathri.Expm1.F32.CR.Cert.ev4 ++
    Mathri.Expm1.F32.CR.Cert.ev5 ++ Mathri.Expm1.F32.CR.Cert.ev6) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sameFma : hcpEvSame E (Mathri.Expm1.F32.CR.CertFma.ev0 ++ Mathri.Expm1.F32.CR.CertFma.ev1 ++
    Mathri.Expm1.F32.CR.CertFma.ev2 ++ Mathri.Expm1.F32.CR.CertFma.ev3 ++
    Mathri.Expm1.F32.CR.CertFma.ev4 ++ Mathri.Expm1.F32.CR.CertFma.ev5 ++
    Mathri.Expm1.F32.CR.CertFma.ev6) = true := by decide +kernel

/-- `mathri_expm1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := e1InFn CR.GenFma.W E H "mathri_expm1f_in"

/-- **`mathri_expm1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Expm1Spec32In (fn.runM m) :=
  e1InFn_spec CR.GenFma.ok excOK sameFma exOK hashOK _ m

/-- `mathri_expm1f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := e1InFn CR.Gen.W E H "mathri_expm1f_in"

/-- **`mathri_expm1f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Expm1Spec32In (fnNoFma.runM m) :=
  e1InFn_spec CR.Gen.ok excOK same exOK hashOK _ m

/-- The enclosure with FMA. -/
def certified : CertifiedExpm1fIn where
  fn := fn
  theorem_ := "Mathri.Expm1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedExpm1fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Expm1.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_expm1f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := expm1fIn
  onRun f := Expm1Spec32In f
  promise_iff f := by
    show Expm1Spec32In f.run ↔ Expm1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Expm1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Expm1.F32.IN.Gen.spec"

/-- `mathri_expm1f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := expm1fIn
  onRun f := Expm1Spec32In f
  promise_iff f := by
    show Expm1Spec32In f.run ↔ Expm1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Expm1.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Expm1.F32.IN.Gen.specNoFma"

end Mathri.Expm1.F32.IN.Gen
