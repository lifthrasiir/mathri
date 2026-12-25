/-
The binary64 `log10p1_p5` as MathriIR programs: where the test of `log1p_pN` holds
(`Mathri.Log1p.l1p64Test`), `1 + x` as the exact pair `X + T` (`Mathri.Log1p.log1pT`), the fast
path of the binary64 `log_p3` on `X` (`Mathri.Log2.F64.PnFn` with FMA,
`Mathri.Log2.F64.P3.NoFma.Fn` without), corrected by `T/X ≈ log(1 + T/X)`, times
`C = RN(1/ln 10)`:

    if 2^-20 ≤ |x| < 2^1022 and x > -1
      (X, T) = 1 + x, exactly
      RN(RN(fast(X) + RN(T/X))·C)
    else
      slow(x)                                          log10p1_p0
-/
module

public import Mathri.Log10p1.F64.PnFn
public import Mathri.Log1p.F64.OnePlus
public import Mathri.Log2.F64.P3.NoFma.Fn
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats

/-- The whole function: `fast` on `X`, plus `T/X`, times `C` where the test holds, `slow`
elsewhere. -/
noncomputable def l10p1m64F (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if l1p64Test x = 1#64 then
    (fast (log1pT x).1 + (log1pT x).2 / (log1pT x).1) * d64 wInvLn10D
  else slow x

/-- The program around the kernel `K` (on `X`, on top of the context), and `slow` elsewhere. -/
def l10p1m64IR (K : Exp [.f64, .f64, .f64, .f64, .u64, .f64] .f64) (slow : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "Fast path for 2^-20 <= |x| < 2^1022 and x > -1:") <|
  .note (.rem "log10(1 + x) = (log(X) + T/X) / ln 10, up to the error of log(1 + T/X) ~ T/X.") <|
  .ite l1p64TestIR
    -- ax: [x]
    (.let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    -- [T, X, ax, x]
    (.note (.rem "X + T = 1 + x exactly.") <|
     .unpack (names := ["X", "T"]) log1pTIR
    -- c: [T, X, ax, x]
    (.let_ "c" (.div64 (v# 0) (v# 1))
    -- lx: [X, c, T, X, ax, x]
    (.note (.rem "lx ~ log(X), by the fast path of log.") <|
     .let_ "lx" (.let_ "X" (v# 2) K)
    -- [lx, c, T, X, ax, x]
    (.mul64 (.add64 (v# 0) (v# 1)) (.f64 wInvLn10D))))))
    (.note (.rem "\nOtherwise log10p1_p0.") <| slow)

private theorem lrAIR_eval' (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrA P w s := by
  unfold lrAIR lrA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

private theorem lr64FastIR_eval' (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64FastIR P Q).evalP pool (.cons x ρ) = lr64Fast P Q x := by
  simp only [lr64FastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrAIR_eval']
  rfl

private theorem lr3nTailIR_eval' (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (t m kf q w2 w : Binary64) (ρ : Env Γ) :
    (lr3nTailIR P).evalP pool (.cons t (.cons m (.cons kf (.cons q (.cons w2 (.cons w ρ)))))) =
      lr3nTail P w kf t m := by
  unfold lr3nTailIR lr3nTail
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, NoFma.hiIR, Exp.evalP, Env.get] <;> rfl

private theorem lr3nFastIR_eval' (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr3nFastIR P Q).evalP pool (.cons x ρ) = lr3nFast P Q x := by
  simp only [lr3nFastIR, NoFma.hiIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lr3nTailIR_eval']
  rfl

private theorem l10p1m64IR_eval {K : Exp [.f64, .f64, .f64, .f64, .u64, .f64] .f64}
    {fast : Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) (X c T : Binary64) (ax : BitVec 64) (x : Binary64),
      K.evalP pool (.cons X (.cons c (.cons T (.cons X (.cons ax (.cons x .nil)))))) = fast X)
    {slow : Exp [.f64] .f64} {slowF : Binary64 → Binary64}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (x : Binary64) :
    (l10p1m64IR K slow).eval (.cons x .nil) = l10p1m64F fast slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold l10p1m64IR Exp.eval l10p1m64F l1p64Test l1p64TestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, Env.pushT]
  rw [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = absW x
    from rfl, log1pTIR_eval]
  erw [hK]
  rfl

/-- `mathri_log10p1_p5` with FMA. -/
def l10p1m64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l10p1m64IR (lr64FastIR P Q) slow⟩

/-- `mathri_log10p1_p5` without FMA. -/
def l10p1mn64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, l10p1m64IR (lr3nFastIR P Q) slow⟩

theorem l10p1m64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l10p1m64Fn P Q slow name).run x = l10p1m64F (lr64Fast P Q) slowF x :=
  l10p1m64IR_eval (fun pool X _ _ _ _ => lr64FastIR_eval' P Q pool X _) hs x

theorem l10p1mn64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (l10p1mn64Fn P Q slow name).run x = l10p1m64F (lr3nFast P Q) slowF x :=
  l10p1m64IR_eval (fun pool X _ _ _ _ => lr3nFastIR_eval' P Q pool X _) hs x

end Mathri.Log10p1
