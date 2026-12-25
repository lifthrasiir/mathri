/-
`mathri_sinf_p12_scalar`, the program of the scalar `sinf` at `p12`: that of `mathri_sinf_p0_scalar` with the
quadratic of the row for `2^-12 ≤ |x| < 2^7` (`Mathri.Sin.F32.P12.RowFn`), and its slow path elsewhere.
Within `2^12` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P12.RowFn
public import Mathri.Sin.F32.P0.Gen
import Mathri.Promise

@[expose] public section

namespace Mathri.Sin.F32.P12.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 :=
  ⟨"mathri_sinf_p12_scalar",
    sc2IR false (scSlow false P0.Gen.certified.fn "mathri_sinf_p0_mid" "sinf_p0_slow") "sinf_p0_mid"⟩

theorem sin_spec : SinSpecFull fn.run 12 := by
  have e : fn.run = sc2Fn false (scFn false P0.Gen.certified.fn.run) :=
    funext fun x => (sc2IR_eval _ _ _ x).trans (by rw [scSlow_run])
  rw [e]
  have h := scFn_sin0 P0.Gen.certified.sound
  exact sc2Fn_sin ⟨fun x hx => F32.close_mono (h.1 x hx) (by decide), h.2⟩

def certified : CertifiedSinFull := ⟨fn, 12, "Mathri.Sin.F32.P12.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P12.GenScalar
