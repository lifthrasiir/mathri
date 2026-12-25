/-
`mathri_log2p1f_in` without FMA (docs/log2p1f.md): the program of `Mathri.Log2p1.F32.IN.Gen` with every FMA a product
and a sum, around the whole program without FMA of `Mathri.Log2p1.F32.IN.Inst`.
-/
module

public import Mathri.Log2p1.F32.IN.Gen

@[expose] public section

namespace Mathri.Log2p1.F32.IN.NoFma

/-- `mathri_log2p1f_in` without FMA. -/
def fn : Mathri.IR.Fn1I := Gen.fnOf true Inst.fnNoFma "log2p1f_in_full_nf"

/-- **It keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log2p1Spec32In (fn.runM m) := Gen.specOf true Inst.specNoFma _ m

/-- The enclosure without FMA. -/
def certified : CertifiedLog2p1fIn where
  fn := fn
  theorem_ := "Mathri.Log2p1.F32.IN.NoFma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log2p1f_in` without FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log2p1fIn
  onRun f := Log2p1Spec32In f
  promise_iff f := by
    show Log2p1Spec32In f.run ↔ Log2p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log2p1.F32.IN.NoFma.certified"
  anyMode := spec
  theorem_ := "Mathri.Log2p1.F32.IN.NoFma.spec"

end Mathri.Log2p1.F32.IN.NoFma
