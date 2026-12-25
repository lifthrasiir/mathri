/-
`mathri_sinf_p3_scalar`, the program of the scalar `sinf` at `p3`: the cubic of the rows of
`mathri_sinf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and `mathri_sinf_p3`
beyond. Within `2^3` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Sin.F32.P3.Gen

@[expose] public section

namespace Mathri.Sin.F32.P3.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p3_scalar", rwIR kcubIR false Gen.certified.fn "sinf_p3_full"⟩

theorem sin_spec : SinSpecFull fn.run 3 := by
  have e : fn.run = rwFn kcub false Gen.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ x
  rw [e]
  exact rwFn_sin (p := 3) (kcub_ok.mono (by norm_num)) Gen.certified.sound

def certified : CertifiedSinFull := ⟨fn, 3, "Mathri.Sin.F32.P3.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P3.GenScalar
