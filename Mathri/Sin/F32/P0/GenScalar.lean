/-
`mathri_sinf_p0_scalar`, the program of the scalar `sinf` at every `pN`: the rows of `mathri_sinf_cr` with
one FMA in the reduction and four coefficients for `2^-12 ≤ |x| < 2^7` (`Mathri.Sin.F32.P0.RowFn`),
those of `_cr` itself up to `2^10`, and `mathri_sinf_p0` elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Sin.F32.P0.Gen

@[expose] public section

namespace Mathri.Sin.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 :=
  ⟨"mathri_sinf_p0_scalar",
    sc1IR false (scSlow false Gen.certified.fn "mathri_sinf_p0_mid" "sinf_p0_slow") "sinf_p0_mid"⟩

theorem sin_spec : SinSpecFull fn.run 0 := by
  have e : fn.run = sc1Fn false (scFn false Gen.certified.fn.run) :=
    funext fun x => (sc1IR_eval _ _ _ x).trans (by rw [scSlow_run])
  rw [e]
  exact sc1Fn_sin (scFn_sin0 Gen.certified.sound)

def certified : CertifiedSinFull := ⟨fn, 0, "Mathri.Sin.F32.P0.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P0.GenScalar
