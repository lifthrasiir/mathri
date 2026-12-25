/-
`mathri_acotf_cr`: the binary32 `acot` of `Mathri.Special.Acot.F32.Fn` on the FMA-free `atan2f_cr`: correctly
rounded, on the axiom of `atan2f` (`Mathri.TMD.atan2f_tmd`), decided for every pair of binary32 and
so for the pairs `(±1, |x|)`. No FMA: it serves both ladders. The directed rounding modes come from
`mathri_acotf_in` (`Mathri.Special.Acot.F32.IN.Gen`).
-/
module

public import Mathri.Special.Acot.F32.Fn
public import Mathri.Atan2.F32.Inst

@[expose] public section

namespace Mathri.Special.Acot.F32.CR.Gen

/-- `mathri_acotf_cr`. -/
def cr : CertifiedAcotfCR where
  fn := acotfFn Mathri.Atan2.F32.Inst.atan2f_cr.fn "mathri_acotf_cr"
  theorem_ := "Mathri.Special.Acot.F32.CR.Gen.cr"
  sound := by
    rw [funext (acotfFn_run _ _)]
    exact acotfF_cr Mathri.Atan2.F32.Inst.atan2f_cr.sound

end Mathri.Special.Acot.F32.CR.Gen
