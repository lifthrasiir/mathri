/-
`mathri_sinf_p12_scalar`, the program of the scalar `sinf` at `p12`: the quadratic of the rows of
`mathri_sinf_cr` for `2^-12 ≤ |x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kqd_ok`), and
the program of `mathri_sinf_cr` without FMA and
without its hard cases (`Mathri.NoFma.sinfP0`) elsewhere. Within `2^12` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P12.RowFn
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.Sin.F32.P12.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p12_scalar", rwIR false kqdIR false false Mathri.NoFma.sinfP0.fn "sinf_p0_far"⟩

theorem sin_spec : SinSpecFull fn.run 12 := by
  have e : fn.run = rwFn (rwRed false) kqd false false Mathri.NoFma.sinfP0.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kqdIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_sin (rwRed_ok false) (p := 12) kqd_ok Mathri.NoFma.sinfP0.sound (by norm_num)

def certified : CertifiedSinFull := ⟨fn, 12, "Mathri.Sin.F32.P12.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P12.GenScalar
