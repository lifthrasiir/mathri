/-
`mathri_agmf_p0`: ten steps of the arithmetic-geometric iteration in binary64, rounded once: faithful
with no axiom (`Mathri.Special.Agm.agmfF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Agm.F32.Fn
import Mathri.Special.Agm.F32.Spec

@[expose] public section

namespace Mathri.Special.Agm.F32.P0.Gen

/-- `mathri_agmf_p0`. -/
def certified : CertifiedAgmf where
  fn := agmfFn "mathri_agmf_p0"
  p := 0
  theorem_ := "Mathri.Special.Agm.F32.P0.Gen.certified"
  sound := by
    rw [funext₂ (agmfFn_run _)]
    exact agmfF_spec

end Mathri.Special.Agm.F32.P0.Gen
