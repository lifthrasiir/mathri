/-
`mathri_cosf_p12_scalar`, the program of the scalar `cosf` at `p12`: the quadratic of the rows of
`mathri_cosf_cr` for `|x| < 2^20` (`Mathri.Sin.F32.RowShell`, `Mathri.Sin.Row.kqd_ok`), and
`mathri_cosf_p12` elsewhere. Within `2^12` ulp, without axioms.
-/
module

public import Mathri.Sin.F32.P12.RowFn
public import Mathri.Cos.F32.P12.Gen

@[expose] public section

namespace Mathri.Cos.F32.P12.GenScalar

open Mathri.IR Mathri.Sin.Row

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cosf_p12_scalar", rwIR false kqdIR true true Gen.certified.fn "cosf_p12_full"⟩

theorem cos_spec : CosSpecFull fn.run 12 := by
  have e : fn.run = rwFn (rwRed false) kqd true true Gen.certified.fn.run :=
    funext fun x => rwIR_eval (fun p i r ρ => kqdIR_eval p i r ρ) _ _ _ _ _ x
  rw [e]
  exact rwFn_cos (rwRed_ok false) (p := 12) kqd_ok true Gen.certified.sound (by norm_num)

def certified : CertifiedCosFull := ⟨fn, 12, "Mathri.Cos.F32.P12.GenScalar.cos_spec", cos_spec⟩

end Mathri.Cos.F32.P12.GenScalar
