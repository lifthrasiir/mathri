/-
The binary64 `log10p1_pN` as MathriIR programs: the program of `log1p_pN`
(`Mathri.Log1p.F64.PnFn`) with its kernel, the fast path of the binary64 `log_pN`
(`Mathri.Log2.F64.PnFn`, or `Mathri.Log2.F64.P26.NoFma.Fn` without FMA) on `X = RN(1 + x)`,
times `C = RN(1/ln 10)`:

    if 2^-20 ≤ |x| < 2^1022 and x > -1                 the test of log1p_pN
      X = 1 + x
      RN(fast(X)·C)                                    fast: the fast path of log_pN
    else
      slow(x)                                          log10p1_p0
-/
module

public import Mathri.Log1p.F64.PnFn

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats

/-- `C = RN(1/ln 10)` in binary64. -/
def wInvLn10D : Nat := 0x3fdbcb7b1526e50e

private theorem lrAIR_eval' (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrA P w s := by
  unfold lrAIR lrA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

private theorem lr64FastIR_eval' (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64FastIR P Q).evalP pool (.cons x ρ) = lr64Fast P Q x := by
  simp only [lr64FastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrAIR_eval']
  rfl

private theorem lrnAIR_eval' (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrnAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrnA P w s := by
  unfold lrnAIR lrnA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

private theorem lr64nFastIR_eval' (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64nFastIR P Q).evalP pool (.cons x ρ) = lr64nFast P Q x := by
  simp only [lr64nFastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrnAIR_eval']
  rfl

/-- `mathri_log10p1_pN` with FMA. -/
def l10p1_64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l1p64IR (.mul64 (lr64FastIR P Q) (.f64 wInvLn10D)) slow⟩

/-- `mathri_log10p1_pN` without FMA. -/
def l10p1n64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l1p64IR (.mul64 (lr64nFastIR P Q) (.f64 wInvLn10D)) slow⟩

theorem l10p1_64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l10p1_64Fn P Q slow name).run x =
      l1p64F (fun X => lr64Fast P Q X * d64 wInvLn10D) slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold l10p1_64Fn Fn1D.run Exp.eval l1p64IR l1p64F l1p64Test l1p64TestIR
  simp only [Exp.evalP, Env.get, lr64FastIR_eval', decide_eq_true_eq, h0]

theorem l10p1n64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l10p1n64Fn P Q slow name).run x =
      l1p64F (fun X => lr64nFast P Q X * d64 wInvLn10D) slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold l10p1n64Fn Fn1D.run Exp.eval l1p64IR l1p64F l1p64Test l1p64TestIR
  simp only [Exp.evalP, Env.get, lr64nFastIR_eval', decide_eq_true_eq, h0]

end Mathri.Log10p1
