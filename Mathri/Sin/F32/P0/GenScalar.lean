/-
`mathri_sinf_p0_scalar`, the program of the scalar `sinf` at `p0`: the cubic of the rows of
`mathri_sinf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and `mathri_sinf_p0_any`
beyond. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Sin.F32.P0.GenAny

@[expose] public section

namespace Mathri.Sin.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p0_scalar", rwIR kcubIR false GenAny.certified.fn "sinf_p0_far"⟩

theorem sin_spec : SinSpecFull fn.run 0 := by
  have e : fn.run = rwFn kcub false GenAny.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ x
  rw [e]
  exact rwFn_sin (p := 0) kcub_ok GenAny.certified.sound

def certified : CertifiedSinFull := ⟨fn, 0, "Mathri.Sin.F32.P0.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P0.GenScalar
