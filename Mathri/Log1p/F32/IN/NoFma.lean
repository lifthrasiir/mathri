/-
The FMA-free variant of the neighbour test in `Mathri.Log1p.F32.IN.Gen`, with a product and a
sum per FMA. Kept for comparisons. The registry uses `Mathri.Log1p.F32.IN.Inst` directly.
-/
module

public import Mathri.Log1p.F32.IN.Gen

@[expose] public section

namespace Mathri.Log1p.F32.IN.NoFma

/-- `mathri_log1pf_in` without FMA. -/
def fn : Mathri.IR.Fn1I := Gen.fnOf true Inst.fn "log1pf_in_full"

/-- **It keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log1pSpec32In (fn.runM m) := Gen.specOf true Inst.spec _ m

/-- The enclosure without FMA. -/
def certified : CertifiedLog1pfIn where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.IN.NoFma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log1pf_in` without FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log1pfIn
  onRun f := Log1pSpec32In f
  promise_iff f := by
    show Log1pSpec32In f.run ↔ Log1pSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log1p.F32.IN.NoFma.certified"
  anyMode := spec
  theorem_ := "Mathri.Log1p.F32.IN.NoFma.spec"

end Mathri.Log1p.F32.IN.NoFma
