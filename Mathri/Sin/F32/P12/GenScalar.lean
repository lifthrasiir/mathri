/-
`mathri_sinf_p12_scalar`, the program of the scalar `sinf` at `p12`: the quadratic of the rows of
`mathri_sinf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kqd_ok`), and `mathri_sinf_p12`
beyond. Within `2^12` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P12.RowFn
public import Mathri.Sin.F32.P12.Gen

@[expose] public section

namespace Mathri.Sin.F32.P12.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p12_scalar", rwIR kqdIR false Gen.certified.fn "sinf_p12_full"⟩

theorem sin_spec : SinSpecFull fn.run 12 := by
  have e : fn.run = rwFn kqd false Gen.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kqdIR_eval p i r ρ) _ _ _ x
  rw [e]
  exact rwFn_sin (p := 12) kqd_ok Gen.certified.sound

def certified : CertifiedSinFull := ⟨fn, 12, "Mathri.Sin.F32.P12.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P12.GenScalar
