/-
`mathri_sinf_p0_scalar`, the program of the scalar `sinf` at `p0`: the cubic of the rows of
`mathri_sinf_cr` for `2^-12 ≤ |x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and
the program of `mathri_sinf_cr` without FMA and
without its hard cases (`Mathri.NoFma.sinfP0`) elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.Sin.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p0_scalar", rwIR false kcubIR false false Mathri.NoFma.sinfP0.fn "sinf_p0_far"⟩

theorem sin_spec : SinSpecFull fn.run 0 := by
  have e : fn.run = rwFn (rwRed false) kcub false false Mathri.NoFma.sinfP0.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_sin (rwRed_ok false) (p := 0) kcub_ok Mathri.NoFma.sinfP0.sound (by norm_num)

def certified : CertifiedSinFull := ⟨fn, 0, "Mathri.Sin.F32.P0.GenScalar.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P0.GenScalar
