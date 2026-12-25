/-
`mathri_geluf_in` (docs/geluf.md), the strict enclosure of `gelu x` in every rounding mode under the
axiom of `mathri_geluf_cr`, `Mathri.TMD.geluf_cell`: its core and its exceptions
(`Mathri.Special.Gelu.F32.CR.Gen`) in the interval shell `Mathri.Special.Silu.gateInFn`. The C runs it without the
rounding-mode guard (`anyModesIn`). No FMA: it serves both kinds of targets.
-/
module

public import Mathri.Special.Gelu.F32.CR.Gen
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Gelu.F32.IN.Gen

open Mathri.Special.Silu Mathri.Special.Gelu
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_geluf_in`. -/
def fn : Mathri.IR.Fn1I :=
  gateInFn (geluCIR T512 F32.Data.words) Gelu.wB Gelu.wE CR.Exc.X CR.Exc.H "mathri_geluf_in"

/-- **`mathri_geluf_in` keeps its promise in every rounding mode**, under `Mathri.TMD.geluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : GeluSpec32In (fn.runM m) := by
  rw [show fn.runM m = _ from
    funext (gateInFn_runM (geluCIR_ok _ _) m Gelu.wB Gelu.wE CR.Gen.hashOK _)]
  exact gateInF_spec gelu_eq geluS_real gelu_bounds geluC_err CR.Gen.ok Mathri.TMD.geluf_cell m

/-- The enclosure. -/
def certified : CertifiedGelufIn where
  fn := fn
  theorem_ := "Mathri.Special.Gelu.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_geluf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := gelufIn
  onRun f := GeluSpec32In f
  promise_iff f := by
    show GeluSpec32In f.run ↔ GeluSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Gelu.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Gelu.F32.IN.Gen.spec"

end Mathri.Special.Gelu.F32.IN.Gen
