/-
`mathri_cosf_p0_scalar`, the program of the scalar `cosf` at `p0`: the cubic of the rows of
`mathri_cosf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and `mathri_cosf_p0_any`
beyond. Faithful, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Cos.F32.P0.GenAny

@[expose] public section

namespace Mathri.Cos.F32.P0.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cosf_p0_scalar", rwIR kcubIR true GenAny.certified.fn "cosf_p0_far"⟩

theorem cos_spec : CosSpecFull fn.run 0 := by
  have e : fn.run = rwFn kcub true GenAny.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ x
  rw [e]
  exact rwFn_cos (p := 0) kcub_ok GenAny.certified.sound

def certified : CertifiedCosFull := ⟨fn, 0, "Mathri.Cos.F32.P0.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P0.GenScalar
