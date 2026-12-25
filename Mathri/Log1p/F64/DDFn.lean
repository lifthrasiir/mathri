/-
The binary64 functions of `log(1 + x)` on the kernel of the fast paths of the correctly rounded
logarithms, as MathriIR programs. For `lo ≤ |x| < 2^53` and `-1 < x`, by the word:

    X = 1 + x,  T = x - (X - 1)             X + T = 1 + x exactly
    v, s, t, a                              base e: Mathri.Log.F64.CR.FastDD, else Mathri.Log1p.F64.DDLg
    h = s + t,  l                           Mathri.Log.lfHL

and an end on `h`, `l`; elsewhere, another program for the same function, called cold.

* `lpShellIR`: the domain and `X`, `T`;  `lpKerIR`: the kernel;  `lpHLIR`: `h` and `l`.
* `ddCrFn`: the rounding test (`Mathri.Log.lfEndF`), `Mathri.Log1p.log1pFastFn` for the other bases.
* `ddP0Fn`: `h + l`.
* `ddInFn`: the neighbour test (`Mathri.Log.lfNbr`).
-/
module

public import Mathri.Log1p.F64.DDLg
public import Mathri.Log1p.F64.DDEnd
public import Mathri.Log.F64.CR.FastDDFn
public import Mathri.F64.NbrIR

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The domain of the fast path, by the word: `lo ≤ |x| < 2^53` (`lo` a word) and `x > -1`. -/
def lpDom (lo : BitVec 64) (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
    (0x4340000000000000#64 - lo).toNat ∧
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat

instance (lo : BitVec 64) (x : Binary64) : Decidable (lpDom lo x) := by
  unfold lpDom; infer_instance

/-- The head `t` of `v/L`, base `e` if `e`. -/
def lpT (e : Bool) (P : LFWords) (X : Binary64) : Binary64 := if e then lfV P X else lfDT P X

/-- The rest `a`. -/
def lpA (e : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  if e then lfDA P X T else lfDAg P X T

/-- `h` and `l` for `x`. -/
noncomputable def lpHL (e : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  lfHL P (lfV P (lfOnePlus x).1) (lfS P (lfOnePlus x).1) (lpT e P (lfOnePlus x).1)
    (lpA e P (lfOnePlus x).1 (lfOnePlus x).2)

/-- The rounding test's program on `x`. -/
noncomputable def lpCr (e : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  lfEndF P (lfV P (lfOnePlus x).1) (lfS P (lfOnePlus x).1) (lpT e P (lfOnePlus x).1)
    (lpA e P (lfOnePlus x).1 (lfOnePlus x).2) id slow

/-- The neighbour test's program on `x`. -/
noncomputable def lpIn (e : Bool) (P : LFWords) (x : Binary64) (slow : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  nbrSelS (lfNbr P (lfV P (lfOnePlus x).1) (lfS P (lfOnePlus x).1) (lpT e P (lfOnePlus x).1)
    (lpA e P (lfOnePlus x).1 (lfOnePlus x).2)) slow

/-! ## The program -/

/-- The context of the kernel's results: `[a, t, s, v, d1, d, lo, s, kf, v, iw, kk, u, ix, X, T, …]`. -/
abbrev LpCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- `fast` on `[X, T, X, x]` in the domain, `slow` on `[x]` elsewhere. -/
def lpShellIR (lo : BitVec 64) {τ : Ty} (fast : Exp [.f64, .f64, .f64, .f64] τ) (slow : Exp [.f64] τ) :
    Exp [.f64] τ :=
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (0x4340000000000000#64 - lo))) true)
    (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) true)
      (.let_ (.add64 (.f64 wOne64) (v# 0))
      (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
      (.let_ (v# 1) fast)))
      slow)
    slow

/-- The kernel on `[X, T, …]`, its results bound around `body`. -/
def lpKerIR (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LpCtx Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.let_ (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- d1: [d, lo, s, kf, v, …]
    (.let_ (.fma64 (.neg64 (v# 4)) (v# 0) (v# 0))
    -- v, s: [d1, d, lo, s, kf, v, …]
    (.let_ (v# 5) (.let_ (v# 4)
    -- t: [s, v, d1, d, lo, …]
    (.let_ (if e then v# 1 else .mul64 (v# 1) (.f64 P.c0h))
    -- a: [t, s, v, d1, d, lo, …]
    (.let_ (if e then .add64 (v# 5) (v# 3) else
        .add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0)))
          (.fma64 (v# 2) (.f64 P.c0l) (.fma64 (v# 3) (.f64 P.c0h) (v# 5))))
      body))))))

/-- `h`, `v2` and `l` on `[a, t, s, v, …]`, bound around `body`: `[l, v2, h, a, t, s, v, …]`. -/
def lpHLIR (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .let_ (.add64 (v# 2) (v# 1))
  (.let_ (.mul64 (v# 4) (v# 4))
  (.let_ (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 5) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 5) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 5) (.f64 P.p1) (.f64 P.p0)))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
    body))

/-- The correctly rounded program, `g` its slow path, printed as the cold function `cold`. -/
def ddCrFn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR lo (lpKerIR e P (lfEndIR P (g.cold cold (v# 21)) (.add64 (v# 3) (v# 1))))
    (g.cold cold (v# 0))⟩

/-- The faithful program. -/
def ddP0Fn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR lo (lpKerIR e P (lpHLIR P (.add64 (v# 2) (v# 0)))) (g.cold cold (v# 0))⟩

/-- The interval program. -/
def ddInFn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, lpShellIR lo (lpKerIR e P (lpHLIR P
      -- w: [l, v2, h, …]
      (.let_ (.fma64 (.neg64 (v# 1)) (.f64 P.cE) (nbrHalfIR wNbrL (v# 2)))
      -- lo, hi: [w, l, v2, h, …]
      (.let_ (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
      (.let_ (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
        (nbrEndSIR (g.cold cold (v# 23)))))))) (g.cold cold (v# 0))⟩

/-! ## Evaluation -/

/-- `run` on a program given by its body: with the body a variable, nothing of it is unfolded. -/
theorem fn1d_run (name : String) (b : Exp [.f64] .f64) (x : Binary64) :
    (Fn1D.mk name b).run x = b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl

theorem fn1di_run (name : String) (b : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64)
    {r : Binary64 × Binary64}
    (h : b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ())) :
    (Fn1DI.mk name b).run x = r := by
  unfold Fn1DI.run Exp.eval
  dsimp only
  rw [h]

theorem lpShellIR_eval (lo : BitVec 64) {τ : Ty} (fast : Exp [.f64, .f64, .f64, .f64] τ)
    (slow : Exp [.f64] τ) (pool : Nat → Binary32) (x : Binary64) :
    (lpShellIR lo fast slow).evalP pool (.cons x .nil) = if lpDom lo x then
      fast.evalP pool (.cons (lfOnePlus x).1 (.cons (lfOnePlus x).2 (.cons (lfOnePlus x).1
        (.cons x .nil)))) else slow.evalP pool (.cons x .nil) := by
  unfold lpShellIR lpDom
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
    (0x4340000000000000#64 - lo).toNat
  · by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · simp only [h1, h2, and_self, ↓reduceIte, lfOnePlus, d64]
    · simp only [h1, h2, and_false, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte]

theorem lpKerIR_eval (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LpCtx Γ) τ)
    (pool : Nat → Binary32) (X T : Binary64) (ρ : Env Γ) :
    (lpKerIR e P body).evalP pool (.cons X (.cons T ρ)) = body.evalP pool
      (.cons (lpA e P X T) (.cons (lpT e P X) (.cons (lfS P X) (.cons (lfV P X) (.cons (lfD1 P X T)
        (.cons (lfD P X T) (.cons (lfLo P X) (.cons (lfS P X) (.cons (cvt64F (lfK X))
        (.cons (lfV P X) (.cons (lfI X) (.cons (lfK X)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)) (.cons X (.cons T ρ)))))))))))))))) := by
  unfold lpKerIR
  rw [lfFrontIR_eval]
  cases e <;> simp only [l64TabIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get] <;> rfl

theorem lpHLIR_eval (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) τ) (pool : Nat → Binary32) (v s t a : Binary64) (ρ : Env Γ) :
    (lpHLIR P body).evalP pool (.cons a (.cons t (.cons s (.cons v ρ)))) = body.evalP pool
      (.cons (lfHL P v s t a).2 (.cons (v * v) (.cons (lfHL P v s t a).1 (.cons a (.cons t
        (.cons s (.cons v ρ))))))) := by
  simp only [lpHLIR, Exp.evalP, Env.get]
  rfl

theorem ddCrFn_run (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String)
    (x : Binary64) :
    (ddCrFn e P lo g cold name).run x = if lpDom lo x then lpCr e P x (g.run x) else g.run x := by
  unfold ddCrFn
  rw [fn1d_run, lpShellIR_eval]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lpKerIR_eval]
    refine lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => ?_) fun e l v2 h => ?_
    · rw [Fn1D.cold_eval]
      simp only [Exp.evalP, Env.get]
    · simp only [Exp.evalP, Env.get, id_eq]
  · rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

theorem ddP0Fn_run (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String)
    (x : Binary64) : (ddP0Fn e P lo g cold name).run x =
      if lpDom lo x then (lpHL e P x).1 + (lpHL e P x).2 else g.run x := by
  unfold ddP0Fn
  rw [fn1d_run, lpShellIR_eval]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lpKerIR_eval, lpHLIR_eval]
    simp only [Exp.evalP, Env.get, lpHL]
  · rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

theorem ddInFn_run (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1DI) (cold name : String)
    (x : Binary64) :
    (ddInFn e P lo g cold name).run x = if lpDom lo x then lpIn e P x (g.run x) else g.run x := by
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ),
      y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun y ρ h => by rw [Fn1DI.cold_eval, h]
  unfold ddInFn
  refine fn1di_run _ _ _ ?_
  rw [lpShellIR_eval]
  by_cases h : lpDom lo x
  · rw [ite_eq_left h, ite_eq_left h, lpKerIR_eval, lpHLIR_eval]
    simp only [nbrHalfIR, Exp.evalP, Env.get]
    rw [nbrEndSIR_eval (z := g.run x) _ _ _ (hc _ _ (by simp only [Exp.evalP, Env.get]))]
    simp only [lpIn, lfNbr, lfNbrW, nbrHalf, d64]
  · rw [ite_eq_right h, ite_eq_right h]
    exact hc _ _ (by simp only [Exp.evalP, Env.get])

end Mathri.Log1p
