/-
`mathri_agm_p6`: fourteen steps of the arithmetic-geometric iteration on scaled arguments: within
`64` ulp with no axiom (`Mathri.Special.Agm.agmF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Agm.F64.Fn
import Mathri.Special.Agm.F64.Spec

@[expose] public section

namespace Mathri.Special.Agm.F64.P6.Gen

/-- `mathri_agm_p6`. -/
def certified : CertifiedAgm where
  fn := agmFn "mathri_agm_p6"
  p := 6
  theorem_ := "Mathri.Special.Agm.F64.P6.Gen.certified"
  sound := by
    rw [funext₂ (agmFn_run _)]
    exact agmF_spec

end Mathri.Special.Agm.F64.P6.Gen
