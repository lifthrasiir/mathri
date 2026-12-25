/-
`mathri_siluf_in` (docs/siluf.md), the strict enclosure of `silu x` in every rounding mode under the
axiom of `mathri_siluf_cr`, `Mathri.TMD.siluf_cell`: its core and its exceptions
(`Mathri.Special.Silu.F32.CR.Gen`) in the interval shell `Mathri.Special.Silu.gateInFn`. The C runs it without the
rounding-mode guard (`anyModesIn`). No FMA: it serves both kinds of targets.
-/
module

public import Mathri.Special.Silu.F32.CR.Gen
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Silu.F32.IN.Gen

open Mathri.Special.Silu Mathri.Special.Silu
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_siluf_in`. -/
def fn : Mathri.IR.Fn1I :=
  gateInFn (siluCIR T512) Silu.wB Silu.wE CR.Exc.X CR.Exc.H "mathri_siluf_in"

/-- **`mathri_siluf_in` keeps its promise in every rounding mode**, under `Mathri.TMD.siluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : SiluSpec32In (fn.runM m) := by
  rw [show fn.runM m = _ from
    funext (gateInFn_runM (siluCIR_ok _) m Silu.wB Silu.wE CR.Gen.hashOK _)]
  exact gateInF_spec silu_eq siluS_real silu_bounds siluC_err CR.Gen.ok Mathri.TMD.siluf_cell m

/-- The enclosure. -/
def certified : CertifiedSilufIn where
  fn := fn
  theorem_ := "Mathri.Special.Silu.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_siluf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := silufIn
  onRun f := SiluSpec32In f
  promise_iff f := by
    show SiluSpec32In f.run ↔ SiluSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Silu.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Silu.F32.IN.Gen.spec"

end Mathri.Special.Silu.F32.IN.Gen
