/-
`mathri_lgammaf_in` (docs/lgamma.md): the strict enclosure of the binary32 `log |Γ(x)|` in every
rounding mode, under `Mathri.TMD.lgammaf_cell` (`Mathri.Lgamma.lgInFn_spec`). It runs the paths of
`mathri_lgammaf_cr` (`Mathri.Lgamma.F32.CR.Gen`: the logarithm of `asinhf`, the kernel of
`tgammaf`, Stirling's series and the reflection) and its 991 exceptions, then the ends of that
binary64 in the caller's mode (`Mathri.F32.tail2IR`). The program has no FMA: it serves both
ladders. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Lgamma.F32.IN.Spec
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

/-- `mathri_lgammaf_in`. -/
def fn : Mathri.IR.Fn1I := lgInFn asinhfW words H K V "mathri_lgammaf_in"

/-- **`mathri_lgammaf_in` encloses `log |Γ(x)|` strictly in every rounding mode**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : LgammaSpec32In (fn.runM m) :=
  lgInFn_spec Mathri.Lgamma.F32.CR.Gen.ok Mathri.TMD.lgammaf_cell big
    Mathri.Lgamma.F32.CR.Gen.hashOK _ m

/-- The enclosure of `log |Γ(x)|`. -/
def certified : CertifiedLgammafIn where
  fn := fn
  theorem_ := "Mathri.Lgamma.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_lgammaf_in` in every rounding mode. -/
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

end Mathri.Lgamma.F32.IN.Gen
