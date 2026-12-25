/-
`mathri_tanf_p0_scalar`, the program of the scalar `tanf` at every `pN`: the row kernel of `mathri_tanf_cr`
with one FMA in the reduction for `2^-12 ≤ |x| < 2^7` (`Mathri.Tan.F32.P0.RowFn`), as in `_cr` itself
up to `2^10`, and `mathri_tanf_p0` elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Tan.F32.P0.RowFn
public import Mathri.Tan.F32.P0.Gen

@[expose] public section

namespace Mathri.Tan.F32.P0.GenScalar

open Mathri.IR Mathri.Tan.Row

/-- The program. -/
def fn : Fn1 :=
  ⟨"mathri_tanf_p0_scalar",
    tn1IR (tnSlow Gen.certified.fn "mathri_tanf_p0_mid" "tanf_p0_slow") "tanf_p0_mid"⟩

theorem tan_spec : TanSpecFull fn.run 0 := by
  have e : fn.run = tn1Fn (tnFn Gen.certified.fn.run) :=
    funext fun x => (tn1IR_eval _ _ x).trans (by rw [tnSlow_run])
  rw [e]
  exact tn1Fn_tan Gen.certified.sound

def certified : CertifiedTanFull := ⟨fn, 0, "Mathri.Tan.F32.P0.GenScalar.tan_spec", tan_spec⟩

end Mathri.Tan.F32.P0.GenScalar
