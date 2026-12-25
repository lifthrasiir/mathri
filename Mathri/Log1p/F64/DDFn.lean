/-
The binary64 functions of `log(1 + x)` on the kernel of the fast paths of the correctly rounded
logarithms, as MathriIR programs. For `lo ≤ |x| < 2^1019` and `-1 < x`, by the word:

    X + T = 1 + x exactly                   2Sum (`Mathri.F64.t2s`), whichever term is larger
    v, s, t, a                              base e: Mathri.Log.F64.CR.FastDD, else Mathri.Log1p.F64.DDLg
    h = s + t,  l                           Mathri.Log.lfHL

and an end on `h`, `l`; for a tiny `x`, `x` or `x·C0h`, with `x²·p0` nearer to the domain, where that is
the answer, and otherwise `Mathri.Log1p.F64.DDTinyFn` (`lpRestCr`, `lpRestP`, `lpRestIn`), with no call: in
SPMD code a cold call runs lane by lane, and nearly half of the binary64 numbers are tiny; elsewhere, another
program for the same function, called cold. The middle tiers take `T = x - (X - 1)` (`lpOnePlusQ`).

* `lpShellIR`: the domain and `X`, `T`;  `lpDDKerIR`: the kernel;  `lpHLIR`: `h` and `l`.
* `ddCrFn`: the rounding test (`Mathri.Log.lfEndF`).
* `ddP0Fn`: `h + l`.
* `ddInFn`: the neighbour test (`Mathri.Log.lfNbr`).
-/
module

public import Mathri.Log1p.F64.DDLg
public import Mathri.Log1p.F64.DDEnd
public import Mathri.Log1p.F64.DDTinyFn
public import Mathri.Log.F64.CR.FastDDFn
public import Mathri.F64.NbrIR
public import Mathri.F64.EndsSIR
public import Mathri.F64.TwoSum
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `X + T = 1 + x`. -/
def lpOnePlus (x : Binary64) : Binary64 × Binary64 := t2s (d64 wOne64) x

/-- `1 + x` rounded and its error, for a tier: exact up to `2^51`, then within an ulp of `1 + x`, which is
nothing against its logarithm. -/
def lpOnePlusQ (x : Binary64) : Binary64 × Binary64 :=
  (d64 wOne64 + x, x - (d64 wOne64 + x - d64 wOne64))

/-- The one or the other. -/
def lpOnePlusB (q : Bool) (x : Binary64) : Binary64 × Binary64 := if q then lpOnePlusQ x else lpOnePlus x

theorem lpOnePlusB_false (x : Binary64) : lpOnePlusB false x = lpOnePlus x := rfl
theorem lpOnePlusB_true (x : Binary64) : lpOnePlusB true x = lpOnePlusQ x := rfl

/-- The domain of the fast path, by the word: `lo ≤ |x| < 2^1019` (`lo` a word) and `x > -1`. -/
def lpDom (lo : BitVec 64) (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
    (0x7fa0000000000000#64 - lo).toNat ∧
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat

instance (lo : BitVec 64) (x : Binary64) : Decidable (lpDom lo x) := by
  unfold lpDom; infer_instance

/-- `|x|` below the value of the word `w`. -/
def lpTiny (w : BitVec 64) (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < w.toNat

instance (w : BitVec 64) (x : Binary64) : Decidable (lpTiny w x) := by unfold lpTiny; infer_instance

/-- Outside the domain, `cr`: `x` below `2^-54` in base `e`, in another the rounding test's program for a
tiny `x`, else `slow`. -/
def lpRestCr (e nf : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  if e then (if lpTiny 0x3c90000000000000#64 x then x else slow)
  else if lpTnDom x then lpTnCr nf P x slow else slow

/-- How a tier computes `x/L + x²·p0`: with an FMA, as a product and a sum, or `x/L` alone, below `2^-58`. -/
inductive TinyK | fma | sum | prod
  deriving DecidableEq

/-- The bound of the tiny inputs of a tier: `2^-30`, or `2^-58` for the product alone. -/
def lpTinyW : Bool → TinyK → BitVec 64
  | _, .prod => 0x3c50000000000000#64
  | _, _ => 0x3e10000000000000#64

/-- `x`, or `0` below `2^-62`, where `x²·p0` is nothing against `x`. Such an `x` gets here only in another
lane of SPMD code; the underflow of its square would cost an assist on x86. -/
def lpSq0 (x : Binary64) : Binary64 := if lpTiny 0x3c10000000000000#64 x then d64 wZero64 else x

/-- A tier on a tiny `x`: `x/L + x²·p0`. -/
def lpTinyF (e : Bool) (k : TinyK) (P : LFWords) (x : Binary64) : Binary64 :=
  match e, k with
  | true, .prod => x
  | true, _ => x + lpSq0 x * lpSq0 x * d64 P.p0
  | false, .fma => ExecFloat.Binary.fma x (d64 P.c0h) (lpSq0 x * lpSq0 x * d64 P.p0)
  | false, .sum => x * d64 P.c0h + lpSq0 x * lpSq0 x * d64 P.p0
  | false, .prod => x * d64 P.c0h

/-- `lpTinyF` below `lpTinyW`, else `slow`. -/
def lpRest1 (e : Bool) (k : TinyK) (P : LFWords) (x slow : Binary64) : Binary64 :=
  if lpTiny (lpTinyW e k) x then lpTinyF e k P x else slow

/-- Outside the domain, a tier: `x/L` below `2^-58`, `x/L + x²·p0` below `2^-30`, else `slow`. -/
def lpRestP (e : Bool) (k : TinyK) (P : LFWords) (x slow : Binary64) : Binary64 :=
  match k with
  | .prod => lpRest1 e .prod P x slow
  | k => lpRest1 e .prod P x (lpRest1 e k P x slow)

/-- Outside the domain, the interval: `x` and its neighbour toward `-∞` below `2^-54` in base `e`, in another
the neighbour test's program for a tiny `x`, else `slow`. -/
def lpRestIn (e nf : Bool) (P : LFWords) (x : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  if e then (if lpTiny 0x3c90000000000000#64 x then
    endsSF x ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) +
      0x8000000000000000#64) else slow)
  else if lpTnDom x then lpTnIn nf P x slow else slow

/-- The head `t` of `v/L`, base `e` if `e`. -/
def lpT (e : Bool) (P : LFWords) (X : Binary64) : Binary64 := if e then lfV P X else lfDT P X

/-- The rest `a`. -/
def lpA (e : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  if e then lfDA P X T else lfDAg P X T

/-- `h` and `l` for `x`. -/
noncomputable def lpHL (e : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  lfHL P (lfV P (lpOnePlus x).1) (lfS P (lpOnePlus x).1) (lpT e P (lpOnePlus x).1)
    (lpA e P (lpOnePlus x).1 (lpOnePlus x).2)

/-- The rounding test's program on `x`. -/
noncomputable def lpCr (e : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  lfEndF P (lfV P (lpOnePlus x).1) (lfS P (lpOnePlus x).1) (lpT e P (lpOnePlus x).1)
    (lpA e P (lpOnePlus x).1 (lpOnePlus x).2) id slow

/-- The neighbour test's program on `x`. -/
noncomputable def lpIn (e : Bool) (P : LFWords) (x : Binary64) (slow : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  nbrSelS (lfNbr P (lfV P (lpOnePlus x).1) (lfS P (lpOnePlus x).1) (lpT e P (lpOnePlus x).1)
    (lpA e P (lpOnePlus x).1 (lpOnePlus x).2)) slow

/-! ## The program -/

/-- The context of the kernel's results: `[a, t, s, v, d1, d, lo, s, kf, v, iw, kk, u, ix, X, T, …]`. -/
abbrev LpCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- The least `|x|` of a fast path, for its remark. -/
def lpLoS (lo : BitVec 64) : String :=
  if lo = 0x3e50000000000000#64 then "2^-26" else if lo = 0x3e80000000000000#64 then "2^-23" else "lo"

/-- `fast` on `[X, T, bb, X, x]` in the domain, `slow` on `[x]` elsewhere. -/
def lpShellIR (q : Bool) (lo : BitVec 64) {τ : Ty} (fast : Exp [.f64, .f64, .f64, .f64, .f64] τ) (slow : Exp [.f64] τ) :
    Exp [.f64] τ :=
  .note (.rem ("Fast path for " ++ lpLoS lo ++ " <= |x| < 2^1019, x > -1; else tiny x or the slow function.")) <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (0x7fa0000000000000#64 - lo))) true)
    (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) true)
      -- X: [x];  bb: [X, x];  T: [bb, X, x]
      (.note (.rem (if q then "X + T = 1 + x, exactly up to 2^51 and within an ulp of X above." else
          "X + T = 1 + x exactly, whichever of 1 and x is larger.")) <|
       .let_ "X" (.add64 (.f64 wOne64) (v# 0))
      (.let_ "bb" (.sub64 (v# 0) (.f64 wOne64))
      (.let_ "T" (if q then .sub64 (v# 2) (v# 0) else
          .add64 (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
      (.let_ "X" (v# 2) fast))))
      slow)
    slow

/-- The kernel on `[X, T, …]`, its results bound around `body`. -/
def lpDDKerIR (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LpCtx Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.note (.rem "\nd = T/X, the rest of the sum; d1 = d*(1 - v) of log(1 + v + d) = log(1 + v) + d1.") <|
     .let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- d1: [d, lo, s, kf, v, …]
    (.let_ "d1" (.fma64 (.neg64 (v# 4)) (v# 0) (v# 0))
    -- v, s: [d1, d, lo, s, kf, v, …]
    (.let_ "v" (v# 5) (.let_ "s" (v# 4)
    -- t: [s, v, d1, d, lo, …]
    (.note (.rem "t + a ~ v/ln b + lo + d1/ln b, t the head.") <|
     .let_ "t" (if e then v# 1 else .mul64 (v# 1) (.f64 P.c0h))
    -- a: [t, s, v, d1, d, lo, …]
    (.let_ "a" (if e then .add64 (v# 5) (v# 3) else
        .add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0)))
          (.fma64 (v# 2) (.f64 P.c0l) (.fma64 (v# 3) (.f64 P.c0h) (v# 5))))
      body))))))

/-- `h`, `v2` and `l` on `[a, t, s, v, …]`, bound around `body`: `[l, v2, h, a, t, s, v, …]`. -/
def lpHLIR (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t, a (low part) and a polynomial in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 5) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 5) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 5) (.f64 P.p1) (.f64 P.p0)))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
    body))

/-- `|x| < w`, on `[x]`. -/
def lpTinyIR (w : BitVec 64) : Exp [.f64] .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w)

/-- `lpRestCr`, `slow` a call on its argument. -/
def lpRestCrIR (e nf : Bool) (P : LFWords) (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64) : Exp [.f64] .f64 :=
  if e then .note (.rem "|x| < 2^-54: x itself.") <|
    .ite (lpTinyIR 0x3c90000000000000#64) (.flag .underflow (v# 0) (v# 0)) (slow (v# 0))
  else .ite (.expect lpTnDomIR true) (lpTnCrIR nf P (slow (v# 7))) (slow (v# 0))

/-- `lpSq0`. -/
def lpSq0IR : Exp [.f64] .f64 := .ite (lpTinyIR 0x3c10000000000000#64) (.f64 wZero64) (v# 0)

def lpTinyFIR (e : Bool) (k : TinyK) (P : LFWords) : Exp [.f64] .f64 :=
  match e, k with
  | true, .prod => v# 0
  | true, _ => .let_ "x0" lpSq0IR (.add64 (v# 1) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 P.p0)))
  | false, .fma => .let_ "x0" lpSq0IR (.fma64 (v# 1) (.f64 P.c0h) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 P.p0)))
  | false, .sum =>
    .let_ "x0" lpSq0IR (.add64 (.mul64 (v# 1) (.f64 P.c0h)) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 P.p0)))
  | false, .prod => .mul64 (v# 0) (.f64 P.c0h)

def lpRest1IR (e : Bool) (k : TinyK) (P : LFWords) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem (if k = .prod then "Tiny x: x/ln b." else
    "Small x: x/ln b - x^2/(2*ln b); x0 = 0 where the square would underflow.")) <|
  .ite (if k = .prod then .expect (lpTinyIR (lpTinyW e k)) true else lpTinyIR (lpTinyW e k))
    (lpTinyFIR e k P) slow

def lpRestPIR (e : Bool) (k : TinyK) (P : LFWords) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  match k with
  | .prod => lpRest1IR e .prod P slow
  | k => lpRest1IR e .prod P (lpRest1IR e k P slow)

/-- `lpRestIn`, `slow` a call on its argument. -/
def lpRestInIR (e nf : Bool) (P : LFWords)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  if e then .note (.rem "|x| < 2^-54: [next(x, -inf), x].") <|
    .ite (lpTinyIR 0x3c90000000000000#64)
    (.let_ "e" (.iadd (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x8000000000000000#64))
      endsSIR) (slow (v# 0))
  else .ite (.expect lpTnDomIR true) (lpTnInIR nf P (slow (v# 7))) (slow (v# 0))

/-- The correctly rounded program, `g` its slow path, printed as the cold function `cold`. -/
def ddCrFn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR false lo (lpDDKerIR e P (lfEndIR P (g.cold cold (v# 22)) (.add64 (v# 3) (v# 1))))
    (lpRestCrIR e false P (g.cold cold))⟩

/-- The faithful program. -/
def ddP0Fn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR false lo (lpDDKerIR e P (lpHLIR P (.add64 (v# 2) (v# 0))))
    (lpRestPIR e .fma P (g.cold cold (v# 0)))⟩

/-- The interval program. -/
def ddInFn (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, lpShellIR false lo (lpDDKerIR e P (lpHLIR P
      -- w: [l, v2, h, …]
      (.note (.rem "\nThe ends h + (l -+ w), w about half a unit of h less the error: when they are") <|
       .note (.rem "neighbours, they enclose the result.") <|
       .let_ "w" (.fma64 (.neg64 (v# 1)) (.f64 P.cE) (nbrHalfIR wNbrD (v# 2)))
      -- lo, hi: [w, l, v2, h, …]
      (.let_ "lo" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
      (.let_ "hi" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
        (nbrEndSIR (g.cold cold (v# 24)))))))) (lpRestInIR e false P (g.cold cold))⟩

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

theorem lpRestCrIR_eval (e nf : Bool) (P : LFWords) {slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64}
    {pool : Nat → Binary32} {x z : Binary64}
    (h : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ), y.evalP pool ρ = x → (slow y).evalP pool ρ = z) :
    (lpRestCrIR e nf P slow).evalP pool (.cons x .nil) = lpRestCr e nf P x z := by
  have h0 := h (Γ := [.f64]) (v# 0) (.cons x .nil) (by simp only [Exp.evalP, Env.get])
  cases e
  · simp only [lpRestCrIR, lpRestCr, Bool.false_eq_true, ↓reduceIte, Exp.evalP, lpTnDomIR_eval,
      decide_eq_true_eq, h0]
    rw [lpTnCrIR_eval nf P pool fun a b c d e f k => h _ _ (by simp only [Exp.evalP, Env.get])]
  · simp only [lpRestCrIR, lpRestCr, lpTinyIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, h0]; rfl

theorem lpRest1IR_eval (e : Bool) (k : TinyK) (P : LFWords) (slow : Exp [.f64] .f64)
    (pool : Nat → Binary32) (x : Binary64) : (lpRest1IR e k P slow).evalP pool (.cons x .nil) =
      lpRest1 e k P x (slow.evalP pool (.cons x .nil)) := by
  have h : (lpTinyFIR e k P).evalP pool (.cons x .nil) = lpTinyF e k P x := by
    cases e <;> cases k <;> simp only [lpTinyFIR, lpTinyF, lpSq0IR, lpTinyIR, Exp.evalP, Env.get,
      decide_eq_true_eq] <;> rfl
  cases k <;> simp only [lpRest1IR, lpRest1, lpTinyIR, reduceCtorEq, ↓reduceIte, Exp.evalP, Env.get,
    decide_eq_true_eq, h] <;> rfl

theorem lpRestPIR_eval (e : Bool) (k : TinyK) (P : LFWords) (slow : Exp [.f64] .f64)
    (pool : Nat → Binary32) (x : Binary64) : (lpRestPIR e k P slow).evalP pool (.cons x .nil) =
      lpRestP e k P x (slow.evalP pool (.cons x .nil)) := by
  cases k <;> simp only [lpRestPIR, lpRestP, lpRest1IR_eval]

theorem lpRestInIR_eval (e nf : Bool) (P : LFWords)
    {slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])} {x : Binary64} {z : Binary64 × Binary64}
    (h : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ), y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (slow y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = (z.1, z.2, ())) :
    (lpRestInIR e nf P slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lpRestIn e nf P x z).1, (lpRestIn e nf P x z).2, ()) := by
  have h0 := h (Γ := [.f64]) (v# 0) (.cons x .nil) (by simp only [Exp.evalP, Env.get])
  cases e
  · simp only [lpRestInIR, lpRestIn, Bool.false_eq_true, ↓reduceIte, Exp.evalP, lpTnDomIR_eval,
      decide_eq_true_eq, h0]
    rw [lpTnInIR_eval nf P fun a b c d e f k => h _ _ (by simp only [Exp.evalP, Env.get])]
    by_cases hd : lpTnDom x
    · rw [ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd, ite_eq_right hd]
  · simp only [lpRestInIR, lpRestIn, lpTinyIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, h0,
      endsSIR_eval]
    unfold lpTiny
    split_ifs <;> rfl

theorem lpShellIR_eval (q : Bool) (lo : BitVec 64) {τ : Ty} (fast : Exp [.f64, .f64, .f64, .f64, .f64] τ)
    (slow : Exp [.f64] τ) (pool : Nat → Binary32) (x : Binary64) :
    (lpShellIR q lo fast slow).evalP pool (.cons x .nil) = if lpDom lo x then
      fast.evalP pool (.cons (lpOnePlusB q x).1 (.cons (lpOnePlusB q x).2 (.cons ((lpOnePlusB q x).1 - d64 wOne64)
        (.cons (lpOnePlusB q x).1 (.cons x .nil))))) else slow.evalP pool (.cons x .nil) := by
  unfold lpShellIR lpDom
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
    (0x7fa0000000000000#64 - lo).toNat
  · by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · cases q <;> simp only [h1, h2, and_self, ↓reduceIte, Bool.false_eq_true, lpOnePlusB, lpOnePlus, lpOnePlusQ,
        t2s, d64, Exp.evalP, Env.get]
    · simp only [h1, h2, and_false, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte]

theorem lpDDKerIR_eval (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LpCtx Γ) τ)
    (pool : Nat → Binary32) (X T : Binary64) (ρ : Env Γ) :
    (lpDDKerIR e P body).evalP pool (.cons X (.cons T ρ)) = body.evalP pool
      (.cons (lpA e P X T) (.cons (lpT e P X) (.cons (lfS P X) (.cons (lfV P X) (.cons (lfD1 P X T)
        (.cons (lfD P X T) (.cons (lfLo P X) (.cons (lfS P X) (.cons (cvt64F (lfK X))
        (.cons (lfV P X) (.cons (lfI X) (.cons (lfK X)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)) (.cons X (.cons T ρ)))))))))))))))) := by
  unfold lpDDKerIR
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
    (ddCrFn e P lo g cold name).run x = if lpDom lo x then lpCr e P x (g.run x) else lpRestCr e false P x (g.run x) := by
  unfold ddCrFn
  rw [fn1d_run, lpShellIR_eval, lpOnePlusB_false]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lpDDKerIR_eval]
    refine lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => ?_) fun e l v2 h => ?_
    · rw [Fn1D.cold_eval]
      simp only [Exp.evalP, Env.get]
    · simp only [Exp.evalP, Env.get, id_eq]
  · exact lpRestCrIR_eval e false P fun y ρ h => by rw [Fn1D.cold_eval, h]

theorem ddP0Fn_run (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String)
    (x : Binary64) : (ddP0Fn e P lo g cold name).run x =
      if lpDom lo x then (lpHL e P x).1 + (lpHL e P x).2 else lpRestP e .fma P x (g.run x) := by
  unfold ddP0Fn
  rw [fn1d_run, lpShellIR_eval, lpOnePlusB_false]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lpDDKerIR_eval, lpHLIR_eval]
    simp only [Exp.evalP, Env.get, lpHL]
  · rw [lpRestPIR_eval, Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

theorem ddInFn_run (e : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1DI) (cold name : String)
    (x : Binary64) :
    (ddInFn e P lo g cold name).run x = if lpDom lo x then lpIn e P x (g.run x) else lpRestIn e false P x (g.run x) := by
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ),
      y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun y ρ h => by rw [Fn1DI.cold_eval, h]
  unfold ddInFn
  refine fn1di_run _ _ _ ?_
  rw [lpShellIR_eval, lpOnePlusB_false]
  by_cases h : lpDom lo x
  · rw [ite_eq_left h, ite_eq_left h, lpDDKerIR_eval, lpHLIR_eval]
    simp only [nbrHalfIR, Exp.evalP, Env.get]
    rw [nbrEndSIR_eval (z := g.run x) _ _ _ (hc _ _ (by simp only [Exp.evalP, Env.get]))]
    simp only [lpIn, lfNbr, lfNbrW, nbrHalf, d64]
  · rw [ite_eq_right h, ite_eq_right h]
    exact lpRestInIR_eval e false P hc

end Mathri.Log1p
