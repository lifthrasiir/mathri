/-
`mathri_tgammaf_in`, the strict enclosure of `Γ(x)` in every rounding mode under the axiom of
`mathri_tgammaf_cr`, `Mathri.TMD.tgammaf_cell` (`Mathri.Tgamma.tgInFn_spec`): the kernel of
`mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.GenFma` with FMA, `Mathri.Tgamma.F32.CR.Gen` without)
and its 152 exceptions inside the interval shell of `Mathri.Tgamma.F32.IN.Fn`. The C runs it
without the rounding-mode guard (`Mathri.Registry.anyModesIn`). With FMA and to nearest, the cells
of `mathri_tgammaf_cr` with the neighbour test come first (`Mathri.Tgamma.tgQuickIn_spec`), and that
program, `full`, is called cold.
-/
module

public import Mathri.Tgamma.F32.IN.Spec
public import Mathri.Tgamma.F32.IN.Quick
public import Mathri.Tgamma.F32.CR.Estrin.Gen
public import Mathri.Tgamma.F32.CR.Gen
public import Mathri.Tgamma.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F32.IN.Gen

open Mathri.Tgamma Mathri.Tgamma.F32.Data Mathri.Tgamma.F32.CR.Exc

/-- The program of every mode, with FMA. -/
def full : Mathri.IR.Fn1I := tgInFn CR.GenFma.wordsF X H "mathri_tgammaf_in"

theorem fullSpec (m : Mathri.IR.Mode) : TgammaSpec32In (full.runM m) :=
  tgInFn_spec CR.GenFma.ok Mathri.TMD.tgammaf_cell CR.Gen.hashOK _ m

/-- `mathri_tgammaf_in` with FMA. -/
def fn : Mathri.IR.Fn1I :=
  tgQuickInFn CR.Estrin.Data.T "tgammaf_in_slow" full "mathri_tgammaf_in"

/-- **`mathri_tgammaf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : TgammaSpec32In (fn.runM m) :=
  tgQuickIn_spec CR.Estrin.Gen.ok fullSpec _ _ m

/-- `mathri_tgammaf_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := tgInFn words X H "mathri_tgammaf_in"

/-- **`mathri_tgammaf_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : TgammaSpec32In (fnNoFma.runM m) :=
  tgInFn_spec CR.Gen.ok Mathri.TMD.tgammaf_cell CR.Gen.hashOK _ m

/-- The enclosure with FMA. -/
def certified : CertifiedTgammafIn where
  fn := fn
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The program of every mode, with FMA: what the registry runs while `InImpl` has no SPMD program of
its own, since the lanes would read a row of coefficients each. -/
def certifiedFull : CertifiedTgammafIn where
  fn := full
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.certifiedFull"
  sound := full.runM_nearest ▸ fullSpec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedTgammafIn where
  fn := fnNoFma
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_tgammaf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := tgammafIn
  onRun f := TgammaSpec32In f
  promise_iff f := by
    show TgammaSpec32In f.run ↔ TgammaSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Tgamma.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.spec"

/-- The program of every mode with FMA, in every rounding mode. -/
def anyFull : AnyModeIn where
  F := tgammafIn
  onRun f := TgammaSpec32In f
  promise_iff f := by
    show TgammaSpec32In f.run ↔ TgammaSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := full
  implThm := "Mathri.Tgamma.F32.IN.Gen.certifiedFull"
  anyMode := fullSpec
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.fullSpec"

/-- `mathri_tgammaf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := tgammafIn
  onRun f := TgammaSpec32In f
  promise_iff f := by
    show TgammaSpec32In f.run ↔ TgammaSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Tgamma.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Tgamma.F32.IN.Gen.specNoFma"

end Mathri.Tgamma.F32.IN.Gen
