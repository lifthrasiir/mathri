/-
`mathri_lgammaf_in` (docs/lgamma.md): the strict enclosure of the binary32 `log |Γ(x)|` in every
rounding mode, under `Mathri.TMD.lgammaf_cell` (`Mathri.Lgamma.lgInFn_spec`). It runs the paths of
`mathri_lgammaf_cr` (`Mathri.Lgamma.F32.CR.Gen`: the logarithm of `asinhf`, the kernel of
`tgammaf`, Stirling's series and the reflection) and its 991 exceptions, then the ends of that
binary64 in the caller's mode (`Mathri.F32.tail2IR`). The program has no FMA: it is
`mathri_lgammaf_in` without FMA (`noFma`). With FMA and to nearest, the cells of `mathri_lgammaf_cr`
with the neighbour test come first (`Mathri.Lgamma.lgQuickIn_spec`), and it is called cold. The C runs
both without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Lgamma.F32.IN.Spec
public import Mathri.Lgamma.F32.IN.Quick
public import Mathri.Lgamma.F32.CR.Estrin.Gen
public import Mathri.Lgamma.F32.CR.Gen
public import Mathri.Lgamma.Promise
public import Mathri.Promise.AnyModeIn
import Mathri.Lgamma.F32.CR.Exc

@[expose] public section

namespace Mathri.Lgamma.F32.IN.Gen

open Mathri.Lgamma Mathri.Tgamma.F32.Data Mathri.Lgamma.F32.CR.Exc Mathri.Asinh
open Mathri.Asinh.F32.CR.CellPoly.Inst

/-- Every cell the axiom lists is at least the second. -/
theorem big : lgNearBig Mathri.TMD.lgammafCellNear = true := by decide +kernel

/-- `mathri_lgammaf_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := lgInFn asinhfW words H K V "mathri_lgammaf_in"

/-- **`mathri_lgammaf_in` without FMA encloses `log |Γ(x)|` strictly in every rounding mode**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem specNoFma (m : Mathri.IR.Mode) : LgammaSpec32In (fnNoFma.runM m) :=
  lgInFn_spec Mathri.Lgamma.F32.CR.Gen.ok Mathri.TMD.lgammaf_cell big
    Mathri.Lgamma.F32.CR.Gen.hashOK _ m

/-- `mathri_lgammaf_in` with FMA. -/
def fn : Mathri.IR.Fn1I :=
  lgQuickInFn CR.Estrin.Data.T CR.Estrin.Data.U CR.Estrin.Data.Q "lgammaf_in_slow" fnNoFma
    "mathri_lgammaf_in"

/-- **`mathri_lgammaf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : LgammaSpec32In (fn.runM m) :=
  lgQuickIn_spec CR.Estrin.Gen.ok specNoFma _ _ m

/-- The enclosure with FMA. -/
def certified : CertifiedLgammafIn where
  fn := fn
  theorem_ := "Mathri.Lgamma.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedLgammafIn where
  fn := fnNoFma
  theorem_ := "Mathri.Lgamma.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_lgammaf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := lgammafIn
  onRun f := LgammaSpec32In f
  promise_iff f := by
    show LgammaSpec32In f.run ↔ LgammaSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Lgamma.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Lgamma.F32.IN.Gen.spec"

/-- `mathri_lgammaf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := lgammafIn
  onRun f := LgammaSpec32In f
  promise_iff f := by
    show LgammaSpec32In f.run ↔ LgammaSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Lgamma.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Lgamma.F32.IN.Gen.specNoFma"

end Mathri.Lgamma.F32.IN.Gen
