/-
`mathri_exp10f_in`, the strict enclosure of `10^x` in every rounding mode under the axiom of
`mathri_exp10f_cr`, `Mathri.TMD.exp10f_cell` (`Mathri.Exp10.e10fInFn_spec`): the kernel of
`mathri_exp10f_cr` (`Mathri.Exp10.F32.CR.GenFma` with FMA, `Mathri.Exp10.F32.CR.Gen` without)
inside the interval shell `Mathri.Exp10.e10fInFn`, with every input the axiom lists given the
midpoint of its cell and the integers `1 … 10` their exact `10^x` (`Mathri.Exp10.F32.IN.Data`,
written by `tools/gen/common/gen_in_cells.py`; checked here). The
C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`). Outside the kernel's range the ends of
a tiny and a huge `x` come first, by selects (`Mathri.Exp10.exp10OuterFn`).
-/
module

public import Mathri.Exp10.F32.IN.Spec
public import Mathri.Exp10.F32.IN.Data
public import Mathri.Exp10.F32.IN.Outer
public import Mathri.Exp10.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp10.Promise

@[expose] public section

namespace Mathri.Exp10.F32.IN.Gen

open Mathri.Exp10 Mathri.Exp Mathri.CellPoly
open Mathri.Exp10.F32.IN.Data

set_option maxRecDepth 100000 in
theorem excOK : e10CPExcOK E Mathri.TMD.exp10fCellNear CR.Gen.exact = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem exactCover : e10ExactCover E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cover : (Mathri.TMD.exp10fCellNear.map Prod.fst).all
    (fun w => (E.map Prod.fst).contains w) = true := by
  decide +kernel

/-- The program with FMA on every input, `Mathri.Exp10.e10fInFn`. -/
def whole : Mathri.IR.Fn1I := e10fInFn (efKerCPFmaIR CR.Gen.E) E H "mathri_exp10f_in"

/-- What runs outside the kernel's range: the ends of a tiny and a huge `x` in front of `whole`. -/
def rest : Mathri.IR.Fn1I := exp10OuterFn false whole "exp10f_in_rest" "mathri_exp10f_in"

/-- `mathri_exp10f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := e10fMidFn (efKerCPFmaIR CR.Gen.E) E H rest "exp10f_in_outer" "mathri_exp10f_in"

theorem wholeSpec (m : Mathri.IR.Mode) : Exp10Spec32In (whole.runM m) :=
  e10fInFn_spec (fun m ux x => efKerCPFmaIR_evalM m CR.Gen.E ux x) CR.GenFma.kerOK.ker
    Mathri.TMD.exp10f_cell excOK CR.Gen.exactOK exactCover cover hashOK _ m

/-- **`mathri_exp10f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp10Spec32In (fn.runM m) :=
  e10fMidFn_spec wholeSpec (fun m => exp10OuterFn_spec false (wholeSpec m) _ _) _ _ m

/-- The program without FMA on every input, `Mathri.Exp10.e10fInFn`. -/
def wholeNoFma : Mathri.IR.Fn1I := e10fInFn (efKerIR CR.Gen.E) E H "mathri_exp10f_in"

/-- What runs outside the kernel's range: the ends of a tiny and a huge `x` in front of `wholeNoFma`. -/
def restNoFma : Mathri.IR.Fn1I := exp10OuterFn false wholeNoFma "exp10f_in_nf_rest" "mathri_exp10f_in"

/-- `mathri_exp10f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := e10fMidFn (efKerIR CR.Gen.E) E H restNoFma "exp10f_in_nf_outer" "mathri_exp10f_in"

theorem wholeSpecNoFma (m : Mathri.IR.Mode) : Exp10Spec32In (wholeNoFma.runM m) :=
  e10fInFn_spec (fun m ux x => efKerIR_evalM_cp m CR.Gen.E ux x) CR.Gen.ok.kerOK.ker
    Mathri.TMD.exp10f_cell excOK CR.Gen.exactOK exactCover cover hashOK _ m

/-- **`mathri_exp10f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Exp10Spec32In (fnNoFma.runM m) :=
  e10fMidFn_spec wholeSpecNoFma (fun m => exp10OuterFn_spec false (wholeSpecNoFma m) _ _) _ _ m

/-- The enclosure with FMA. -/
def certified : CertifiedExp10fIn where
  fn := fn
  theorem_ := "Mathri.Exp10.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedExp10fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Exp10.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_exp10f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := exp10fIn
  onRun f := Exp10Spec32In f
  promise_iff f := by
    show Exp10Spec32In f.run ↔ Exp10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp10.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp10.F32.IN.Gen.spec"

/-- `mathri_exp10f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := exp10fIn
  onRun f := Exp10Spec32In f
  promise_iff f := by
    show Exp10Spec32In f.run ↔ Exp10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Exp10.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Exp10.F32.IN.Gen.specNoFma"

end Mathri.Exp10.F32.IN.Gen
