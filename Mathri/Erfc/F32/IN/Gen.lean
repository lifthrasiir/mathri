/-
`mathri_erfcf_in`, the strict enclosure of `erfc x` in every rounding mode under the axiom of
`mathri_erfcf_cr`, `Mathri.TMD.erfcf_cell` (`Mathri.Erfc.erfcInFn_spec`): the kernel value of
`mathri_erfcf_cr` (`Mathri.Erfc.F32.CR.GenFma` with FMA, `Mathri.Erfc.F32.CR.Gen` without) and the
40 exceptions of `_cr` (`Mathri.Erfc.F32.CR.Gen.X`), inside the interval shell
`Mathri.Erfc.erfcInFn`: the ends of the binary64 by one comparison and two selects
(`Mathri.F32.tail2IR`), `[+0, 2^-149]` below `2^-149`. The C runs it without the rounding-mode
guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Erfc.F32.IN.CellSpec
public import Mathri.Erfc.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F32.IN.Gen

open Mathri.Erfc Mathri.Erfc.F32.Data
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- `mathri_erfcf_in` with FMA. -/
def fn : Mathri.IR.Fn1I :=
  erfcInFmaFn Mathri.Erf.F32.Data.words T512 words CR.Gen.X CR.Gen.H "mathri_erfcf_in"

/-- **`mathri_erfcf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ErfcSpec32In (fn.runM m) :=
  erfcInFn_spec Mathri.Erf.hornerFM_HornerErr (fun m _ hx hxa => expEF_spec tab512OK m hx hxa)
    CR.GenFma.ok Mathri.TMD.erfcf_cell CR.Gen.hashOK
    (fun m ux x => by rw [erfcValFIR_evalM]; rfl) _ m

/-- `mathri_erfcf_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I :=
  erfcInNfFn Mathri.Erf.F32.Data.words T512 words CR.Gen.X CR.Gen.H "mathri_erfcf_in"

/-- **`mathri_erfcf_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : ErfcSpec32In (fnNoFma.runM m) :=
  erfcInFn_spec Mathri.Erf.hornerM_HornerErr
    (fun m _ hx hxa => Mathri.Exp.expE_spec tab512OK m hx hxa)
    CR.Gen.ok Mathri.TMD.erfcf_cell CR.Gen.hashOK
    (fun m ux x => by rw [erfcValIR_evalM]; rfl) _ m

/-- The enclosure with FMA. -/
def certified : CertifiedErfcfIn where
  fn := fn
  theorem_ := "Mathri.Erfc.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedErfcfIn where
  fn := fnNoFma
  theorem_ := "Mathri.Erfc.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_erfcf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := erfcfIn
  onRun f := ErfcSpec32In f
  promise_iff f := by
    show ErfcSpec32In f.run ↔ ErfcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Erfc.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Erfc.F32.IN.Gen.spec"

/-- `mathri_erfcf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := erfcfIn
  onRun f := ErfcSpec32In f
  promise_iff f := by
    show ErfcSpec32In f.run ↔ ErfcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Erfc.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Erfc.F32.IN.Gen.specNoFma"

end Mathri.Erfc.F32.IN.Gen
