/-
`mathri_cosf_p12_scalar`, the program of the scalar `cosf` at `p12`: that of `mathri_cosf_p0_scalar` with the
quadratic of the row for `2^-12 ≤ |x| < 2^7` (`Mathri.Sin.F32.P12.RowFn`), and its slow path elsewhere.
Within `2^12` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P12.RowFn
public import Mathri.Cos.F32.P0.Gen
import Mathri.Promise

@[expose] public section

namespace Mathri.Cos.F32.P12.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 :=
  ⟨"mathri_cosf_p12_scalar",
    sc2IR true (scSlow true P0.Gen.certified.fn "mathri_cosf_p0_mid" "cosf_p0_slow") "cosf_p0_mid"⟩

theorem cos_spec : CosSpecFull fn.run 12 := by
  have e : fn.run = sc2Fn true (scFn true P0.Gen.certified.fn.run) :=
    funext fun x => (sc2IR_eval _ _ _ x).trans (by rw [scSlow_run])
  rw [e]
  have h := scFn_cos0 P0.Gen.certified.sound
  exact sc2Fn_cos ⟨fun x hx => F32.close_mono (h.1 x hx) (by decide), h.2⟩

def certified : CertifiedCosFull := ⟨fn, 12, "Mathri.Cos.F32.P12.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P12.GenScalar
