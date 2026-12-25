/-
`mathri_sinf_p0_row`, the program of the scalar `sinf` at `p0` and below without FMA: that of
`mathri_sinf_p0_scalar` (`Mathri.Sin.F32.P0.GenScalar`) with the reduction `r20N` and the cubic in products and
sums, `kcubN`, for `2^-12 ≤ |x| < 2^20`, and the program of `mathri_sinf_cr` without FMA and without its hard
cases (`Mathri.NoFma.sinfP0`) elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.Sin.F32.P0.GenRow

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_sinf_p0_row", rwIR true kcubNIR false false Mathri.NoFma.sinfP0.fn "sinf_p0_far"⟩

theorem sin_spec : SinSpecFull fn.run 0 := by
  have e : fn.run = rwFn (rwRed true) kcubN false false Mathri.NoFma.sinfP0.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubNIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_sin (rwRed_ok true) (p := 0) kcubN_ok Mathri.NoFma.sinfP0.sound (by norm_num)

def certified : CertifiedSinFull := ⟨fn, 0, "Mathri.Sin.F32.P0.GenRow.sin_spec", sin_spec⟩

end Mathri.Sin.F32.P0.GenRow
