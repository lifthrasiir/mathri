/-
The binary64 `log1p_pN` as MathriIR programs: the fast path of the binary64 `log_pN`
(`Mathri.Log2.F64.PnFn`, with FMA, or `Mathri.Log2.F64.P26.NoFma.Fn`, without) on `X = RN(1 + x)`,
where `X` stands for `1 + x` closely enough, and a faithful program elsewhere:

    if 2^-20 ≤ |x| < 2^1022 and x > -1                 one test on the words of x
      X = 1 + x
      the fast path of log_pN on X                       within |T|/X ≤ 2^-53 of log(1 + x)
    else
      the faithful function, on the same x

`X + T = 1 + x` with `|T| ≤ 2^-53·X`: dropping `T` costs at most `2^-52` absolutely, which is
`2^-31` relatively from `|x| ≥ 2^-20` on (`Mathri.Log1p.l1p64_spec`).
-/
module

public import Mathri.Log2.F64.PnFn
public import Mathri.Log2.F64.P26.NoFma.Fn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The test of the fast path, on the words of `x`: `2^-20 ≤ |x| < 2^1022` and `x > -1` (its
word below that of `-1`), as one word that is `1` when both hold. -/
def l1p64Test (x : Binary64) : BitVec 64 :=
  (if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x3eb0000000000000#64).toNat < (0x4120000000000000#64).toNat then 1#64 else 0#64) &&&
  (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    then 1#64 else 0#64)

/-- The whole function: `fast` on `1 + x` where the test holds, `slow` elsewhere. -/
def l1p64F (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if l1p64Test x = 1#64 then fast (d64 wOne64 + x) else slow x

/-! ## The programs -/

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

/-- The test, on `x` on top of the context. -/
def l1p64TestIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .eq (.and
      (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
          (.word 0x3eb0000000000000#64)) (.word 0x4120000000000000#64))
        (.word 1#64) (.word 0#64))
      (.ite (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.word 1#64)

/-- The program: `K` on `[1 + x, x]` where the test holds, `slow` elsewhere. -/
def l1p64IR (K : Exp [.f64, .f64] .f64) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Fast path for 2^-20 <= |x| < 2^1022, x > -1:")
    <| .note (.rem "log of X = RN(1 + x) stands for log1p(x).")
  <| .ite l1p64TestIR (.let_ "X" (.add64 (.f64 wOne64) (v# 0)) K) slow

/-- `mathri_log1p_pN` with FMA. -/
def l1p64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l1p64IR (lr64FastIR P Q) slow⟩

/-- `mathri_log1p_pN` without FMA. -/
def l1pn64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l1p64IR (lr64nFastIR P Q) slow⟩

theorem l1p64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l1p64Fn P Q slow name).run x = l1p64F (lr64Fast P Q) slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold l1p64Fn Fn1D.run Exp.eval l1p64IR l1p64F l1p64Test l1p64TestIR
  simp only [Exp.evalP, Env.get, lr64FastIR_eval', decide_eq_true_eq, h0]

theorem l1pn64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l1pn64Fn P Q slow name).run x = l1p64F (lr64nFast P Q) slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold l1pn64Fn Fn1D.run Exp.eval l1p64IR l1p64F l1p64Test l1p64TestIR
  simp only [Exp.evalP, Env.get, lr64nFastIR_eval', decide_eq_true_eq, h0]

end Mathri.Log1p
