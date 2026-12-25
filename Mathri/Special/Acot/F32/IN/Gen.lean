/-
`mathri_acotf_in`: the interval version of the binary32 `acot` (`Mathri.Special.Acot.F32.Fn`) on `atan2f_in`, on
the axiom of `atan2f_in` (`Mathri.TMD.atan2f_in_tmd`), decided for every pair of binary32. No FMA.
-/
module

public import Mathri.Special.Acot.F32.Fn
public import Mathri.Atan2.F32.IN.Gen

@[expose] public section

namespace Mathri.Special.Acot.F32.IN.Gen

/-- `mathri_acotf_in`. -/
def certified : CertifiedAcotfIn where
  fn := acotfInFn Mathri.Atan2.F32.IN.Gen.certified.fn "mathri_acotf_in"
  theorem_ := "Mathri.Special.Acot.F32.IN.Gen.certified"
  sound := by
    rw [funext (acotfInFn_run _ _)]
    exact acotfInF_spec Mathri.Atan2.F32.IN.Gen.certified.sound

end Mathri.Special.Acot.F32.IN.Gen
