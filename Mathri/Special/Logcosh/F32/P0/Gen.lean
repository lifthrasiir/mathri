/-
`mathri_logcoshf_p0`: faithful, with no axiom, with FMA (`certified`, `Mathri.Special.Logcosh.F32.P0.Tab`, in
every rounding mode) or without (`noFma`, in round-to-nearest).
-/
module

public import Mathri.Special.Logcosh.F32.P0.Spec
public import Mathri.Special.Logcosh.F32.P0.Tab

@[expose] public section

namespace Mathri.Special.Logcosh.F32.P0.Gen

/-- `mathri_logcoshf_p0`. -/
def certified : Certified32 where
  fn := Tab.tabFn
  p := 0
  theorem_ := "Mathri.Special.Logcosh.F32.P0.Gen.certified"
  sound := (funext Tab.tabFn.runM_nearest : Tab.tabFn.runM .nearest = Tab.tabFn.run) ▸ Tab.tabFn_spec .nearest

/-- `mathri_logcoshf_p0` without FMA. -/
def noFma : Certified32 where
  fn := ⟨"mathri_logcoshf_p0", ir false⟩
  p := 0
  theorem_ := "Mathri.Special.Logcosh.F32.P0.Gen.noFma"
  sound := p0_spec _ _

end Mathri.Special.Logcosh.F32.P0.Gen
