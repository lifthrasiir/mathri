/-
`mathri_hypot3f_in` (`Mathri.Special.Hypot3.F32.IN.Quick`), with its proof.
-/
module

public import Mathri.Special.Hypot3.F32.IN.Quick

@[expose] public section

namespace Mathri.Special.Hypot3.F32.IN.Gen

def hypot3f_in : CertifiedIn32 :=
  ⟨quickFn, "Mathri.Special.Hypot3.F32.quickF_spec", by rw [quickFn_run]; exact quickF_spec⟩

end Mathri.Special.Hypot3.F32.IN.Gen
