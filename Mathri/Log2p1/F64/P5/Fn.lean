/-
The binary64 `log2p1_p5` as MathriIR programs: a `log2` kernel `K` (the fast path of
`mathri_log2_p3`, `Mathri.Log2.lr64Fast`, or without FMA `Mathri.Log2.lr3nFast`) on `X`, with the
part `T` of `1 + x = X + T` that `X` loses added back as `c·K`, and a faithful program elsewhere:

    if 2^-20 ≤ |x| < 2^1022 and x > -1                 the test of `log1p_p28`
      (X, T) = 1 + x exactly                           `Mathri.Log1p.log1pT`
      c = T/X
      fma(c, Kc, K(X))                                 RN(RN(c·Kc) + K(X)) without FMA
    else
      the faithful function, on the same x

`Kc = RN(1/log 2)`; `log2(1 + x) = log2 X + log2(1 + T/X)`, and the second term is `c·Kc` up to
`2^-101`. No double-double: what this costs over `log2_p3` is Fast2Sum, the division and one FMA.
-/
module

public import Mathri.Log1p.F64.PnFn
public import Mathri.Log1p.F64.OnePlus
public import Mathri.Log2.F64.P3.NoFma.Fn
public import Mathri.Log2p1.F64.P0.Fn

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The last step: `c·Kc + k`, with FMA or (`nf`) without. -/
def l2p5Fin (nf : Bool) (c k : Binary64) : Binary64 :=
  if nf then c * d64 wKh + k else ExecFloat.Binary.fma c (d64 wKh) k

/-- The fast path, on `x`, around the kernel `Kf`. -/
noncomputable def l2p5Fast (nf : Bool) (Kf : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let X := (Mathri.Log1p.log1pT x).1
  let T := (Mathri.Log1p.log1pT x).2
  l2p5Fin nf (T / X) (Kf X)

/-- The whole function: the fast path where `log1p_p28`'s test holds, `slow` elsewhere. -/
noncomputable def l2p5F (nf : Bool) (Kf slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if Mathri.Log1p.l1p64Test x = 1#64 then l2p5Fast nf Kf x else slow x

/-! ## The program -/

/-- The context of the kernel: `[X, c, T, X, ax, x]`. -/
abbrev l2p5Ctx : List Ty := [.f64, .f64, .f64, .f64, .u64, .f64]

/-- The last step, on `[k, X, c, …]`. -/
def l2p5FinIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match nf with
  | false => .fma64 (v# 2) (.f64 wKh) (v# 0)
  | true => .add64 (.mul64 (v# 2) (.f64 wKh)) (v# 0)

/-- The fast path, on `[x]`, around the kernel `K` on `X`. -/
def l2p5FastIR (nf : Bool) (K : Exp l2p5Ctx .f64) : Exp [.f64] .f64 :=
  -- [ax, x]
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [T, X, ax, x]
  (.note (.rem "\n1 + x = X + T exactly (X rounded, T the error).") <|
   .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
  -- [c, T, X, ax, x]
  (.let_ "c" (.div64 (v# 0) (v# 1))
  -- [X, c, T, X, ax, x]
  (.let_ "X" (v# 2)
  -- [k, X, c, T, X, ax, x]
  (.note (.rem "log2(1 + x) = log2(X) + log2(1 + c) ~ k + c/log 2, k = the log2 kernel on X.") <|
   .let_ "k" K (l2p5FinIR nf)))))

/-- `mathri_log2p1_p5`, around the kernel `K` and the program `slow` of the other inputs. -/
def l2p5Fn (nf : Bool) (K : Exp l2p5Ctx .f64) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name,
    .note (.rem "Fast path: x > -1 and 2^-20 <= |x| < 2^1022; else the faithful function.") <|
    .ite Mathri.Log1p.l1p64TestIR (l2p5FastIR nf K) slow⟩

private theorem l2p5FinIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty}
    (k X c : Binary64) (ρ : Env Γ) :
    (l2p5FinIR nf).evalP pool (.cons k (.cons X (.cons c ρ))) = l2p5Fin nf c k := by
  cases nf <;> rfl

theorem l2p5Fn_run (nf : Bool) {K : Exp l2p5Ctx .f64} {Kf : Binary64 → Binary64}
    (hK : ∀ pool (X : Binary64) (ρ : Env [.f64, .f64, .f64, .u64, .f64]), K.evalP pool (.cons X ρ) = Kf X)
    {slow : Exp [.f64] .f64} {slowF : Binary64 → Binary64}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary64) :
    (l2p5Fn nf K slow name).run x = l2p5F nf Kf slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  have h1 : ∀ pool, (l2p5FastIR nf K).evalP pool (.cons x .nil) = l2p5Fast nf Kf x := by
    intro pool
    show (Exp.unpack Mathri.Log1p.log1pTIR _ _).evalP pool (.cons (absW x) (.cons x .nil)) = _
    simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, Mathri.Log1p.log1pTIR_eval, hK,
      l2p5FinIR_eval]
    rfl
  unfold l2p5Fn Fn1D.run Exp.eval l2p5F Mathri.Log1p.l1p64Test Mathri.Log1p.l1p64TestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-! ## The kernels -/

private theorem lrAIR_eval (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrA P w s := by
  unfold lrAIR lrA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

/-- The fast path of `log2_pN` with FMA computes `lr64Fast`. -/
theorem lr64FastIR_evalP (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64FastIR P Q).evalP pool (.cons x ρ) = lr64Fast P Q x := by
  simp only [lr64FastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrAIR_eval]
  rfl

private theorem lr3nTailIR_eval (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (t m kf q w2 w : Binary64) (ρ : Env Γ) :
    (lr3nTailIR P).evalP pool (.cons t (.cons m (.cons kf (.cons q (.cons w2 (.cons w ρ)))))) =
      lr3nTail P w kf t m := by
  unfold lr3nTailIR lr3nTail
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Mathri.NoFma.hiIR, Exp.evalP,
    Env.get] <;> rfl

/-- The FMA-free fast path of `log2_p3` computes `lr3nFast`. -/
theorem lr3nFastIR_evalP (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr3nFastIR P Q).evalP pool (.cons x ρ) = lr3nFast P Q x := by
  simp only [lr3nFastIR, Mathri.NoFma.hiIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lr3nTailIR_eval]
  rfl

end Mathri.Log2p1
