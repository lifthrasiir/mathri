/-
`mathri_logf_in` with FMA, the strict enclosure of `log x` in every rounding mode: in round-to-nearest
the kernel `LK` of `mathri_logf_cr` with the neighbour test (`Mathri.Log.LK.lkInFn`), and as the slow
path, and in the other modes, `Mathri.Log.F32.IN.Inst.fn`, which alone needs the axiom
`Mathri.TMD.logf_cell`. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Log.F32.IN.Quick
public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log.F32.IN.Inst

@[expose] public section

namespace Mathri.Log.F32.IN.Gen

open Mathri.Log.LK Mathri.Log

/-- `mathri_logf_in` with FMA. -/
def fn : Mathri.IR.Fn1I := lkInFn CR.LK.Data.W Inst.fn "logf_in_full" "mathri_logf_in"

/-- The program keeps the promise in a mode in which its slow path does. -/
theorem spec_of {m : Mathri.IR.Mode} (h : LogSpec32In (Inst.fn.runM m)) : LogSpec32In (fn.runM m) :=
  lkInFn_spec m CR.LK.Data.ok (fun X => by rw [one_mul]) h _ _

/-- **`mathri_logf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : LogSpec32In (fn.runM m) := spec_of (Inst.spec m)

/-- The enclosure with FMA. -/
def certified : CertifiedLogfIn where
  fn := fn
  theorem_ := "Mathri.Log.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_logf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := logfIn
  onRun f := LogSpec32In f
  promise_iff f := by
    show LogSpec32In f.run ↔ LogSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log.F32.IN.Gen.spec"

end Mathri.Log.F32.IN.Gen
