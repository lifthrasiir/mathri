/-
`mathri_cosf_p0_scalar`, the program of the scalar `cosf` at every `pN`: the rows of `mathri_cosf_cr` with
one FMA in the reduction and four coefficients for `2^-12 ≤ |x| < 2^7` (`Mathri.Sin.F32.P0.RowFn`),
those of `_cr` itself up to `2^10`, and `mathri_cosf_p0` elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Cos.F32.P0.Gen

@[expose] public section

namespace Mathri.Cos.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 :=
  ⟨"mathri_cosf_p0_scalar",
    sc1IR true (scSlow true Gen.certified.fn "mathri_cosf_p0_mid" "cosf_p0_slow") "cosf_p0_mid"⟩

theorem cos_spec : CosSpecFull fn.run 0 := by
  have e : fn.run = sc1Fn true (scFn true Gen.certified.fn.run) :=
    funext fun x => (sc1IR_eval _ _ _ x).trans (by rw [scSlow_run])
  rw [e]
  exact sc1Fn_cos (scFn_cos0 Gen.certified.sound)

def certified : CertifiedCosFull := ⟨fn, 0, "Mathri.Cos.F32.P0.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P0.GenScalar
