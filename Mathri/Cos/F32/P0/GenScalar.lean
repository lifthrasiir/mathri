/-
`mathri_cosf_p0_scalar`, the program of the scalar `cosf` at `p0`: the cubic of the rows of
`mathri_cosf_cr` for `2^-12 ≤ |x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and
the program of `mathri_cosf_cr` without FMA and
without its hard cases (`Mathri.NoFma.cosfP0`) elsewhere. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Cos.F32.NoFma

@[expose] public section

namespace Mathri.Cos.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cosf_p0_scalar", rwIR false kcubIR true false Mathri.NoFma.cosfP0.fn "cosf_p0_far"⟩

theorem cos_spec : CosSpecFull fn.run 0 := by
  have e : fn.run = rwFn (rwRed false) kcub true false Mathri.NoFma.cosfP0.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_cos (rwRed_ok false) (p := 0) kcub_ok false Mathri.NoFma.cosfP0.sound (by norm_num)

def certified : CertifiedCosFull := ⟨fn, 0, "Mathri.Cos.F32.P0.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P0.GenScalar
