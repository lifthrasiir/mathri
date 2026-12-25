/-
`mathri_cosf_p3_scalar`, the program of the scalar `cosf` at `p3`: the cubic of the rows of
`mathri_cosf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kcub_ok`), and
`mathri_cosf_p3` elsewhere. Within `2^3` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P0.RowFn
public import Mathri.Cos.F32.P3.Gen

@[expose] public section

namespace Mathri.Cos.F32.P3.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cosf_p3_scalar", rwIR false kcubIR true true Gen.certified.fn "cosf_p3_full"⟩

theorem cos_spec : CosSpecFull fn.run 3 := by
  have e : fn.run = rwFn (rwRed false) kcub true true Gen.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_cos (rwRed_ok false) (p := 3) (kcub_ok.mono (by norm_num)) true Gen.certified.sound (by norm_num)

def certified : CertifiedCosFull := ⟨fn, 3, "Mathri.Cos.F32.P3.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P3.GenScalar
