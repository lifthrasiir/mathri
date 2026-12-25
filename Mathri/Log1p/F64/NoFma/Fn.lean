/-
The binary64 functions of `log(1 + x)` of `Mathri.Log1p.F64.DDFn` without FMA, as MathriIR programs: the same
domain, tables and slow paths, the front of `Mathri.Log1p.F64.NoFma.Front`, the kernel of
`Mathri.Log1p.F64.NoFma.Lg` and the ends of `Mathri.Log1p.F64.NoFma.End`.

* `lnFrontIR`: the front and `d`;  `lnKerIR`: the kernel;  `lnHLIR`: `h` and `l`.
* `dnCrFn`: the rounding test;  `dnP0Fn`: `h + l`;  `dnInFn`: the neighbour test.
-/
module

public import Mathri.Log1p.F64.DDFn
public import Mathri.Log1p.F64.NoFma.Lg
public import Mathri.Log1p.F64.NoFma.End

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats
open Mathri.Log.LFN (lfHLN)

/-! ## The Lean model -/

/-- `h` and `l` for `x`. -/
def lnHL (e : Bool) (P : LFWords) (W : LNWords) (x : Binary64) : Binary64 × Binary64 :=
  lfHLN P (lpnV P (lpOnePlus x).1) (lpnS P (lpOnePlus x).1) (lpnT e P W (lpOnePlus x).1)
    (lfAN e P W (lpOnePlus x).1 (lpOnePlus x).2)

/-- The rounding test's program on `x`. -/
def lnCr (e : Bool) (P : LFWords) (W : LNWords) (x slow : Binary64) : Binary64 :=
  let r := lfOutN P (lpnV P (lpOnePlus x).1) (lpnS P (lpOnePlus x).1) (lpnT e P W (lpOnePlus x).1)
    (lfAN e P W (lpOnePlus x).1 (lpOnePlus x).2)
  if 0 < r.2.toNat then slow else r.1

/-- The neighbour test's program on `x`. -/
def lnIn (e : Bool) (P : LFWords) (W : LNWords) (x : Binary64) (slow : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  nbrSelS (lfNbrN P (lpnV P (lpOnePlus x).1) (lpnS P (lpOnePlus x).1) (lpnT e P W (lpOnePlus x).1)
    (lfAN e P W (lpOnePlus x).1 (lpOnePlus x).2)) slow

/-! ## The program -/

/-- The context after the front: `[d, lo, s, kf, v, zh, z, r, zw, iw, kk, u, ix, X, T, …]`. -/
abbrev LnFront (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .u64 :: .f64 :: .f64 :: Γ

/-- The front on `[X, T, …]`, and `d`. -/
def lnFrontIR (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LnFront Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  -- ix: [X, T, …];  u;  kk;  iw: [kk, u, ix, X, T, …]
  .note (.rem "\nX = 2^kk * z, z near 1, zh its head; r = R[iw] ~ 1/z, v = z*r - 1 exactly") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  (.let_ "kk" (.shr (v# 0) 52)
  (.let_ "iw" (.shr (v# 1) 45)
  -- zw: [iw, kk, u, ix, …]
  (.let_ "zw" (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64))
  -- r: [zw, iw, …];  z: [r, zw, …];  zh: [z, r, zw, …]
  (.let_ "r" (l64TabIR P.R (v# 1))
  (.let_ "z" (.ofBits64 (v# 1))
  (.let_ "zh" (.ofBits64 (.and (v# 2) (.word 0xffffffffffffe000#64)))
  -- v: [zh, z, r, zw, iw, kk, …]
  (.let_ "v" (.add64 (.add64 (.mul64 (v# 0) (v# 2)) (.f64 wMOne64)) (.mul64 (.sub64 (v# 1) (v# 0)) (v# 2)))
  -- kf: [v, zh, z, r, zw, iw, kk, …]
  (.note (.rem "s + lo = kk * log(2) - log(R[iw]), from the tables, in the result's base") <|
   .let_ "kf" (.cvt64 (v# 6))
  -- s: [kf, v, zh, z, r, zw, iw, kk, …]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 P.wCH)) (l64TabIR P.Lh (v# 6)))
  -- lo: [s, kf, v, zh, z, r, zw, iw, kk, …]
  (.let_ "lo" (.add64 (.mul64 (v# 1) (.f64 P.wCL)) (l64TabIR P.Ll (v# 7)))
  -- d: [lo, s, kf, v, zh, z, r, zw, iw, kk, u, ix, X, T, …]
  (.note (.rem "d = T/X, the rest of the sum") <|
   .let_ "d" (.mul64 (v# 13) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 9)) 52)) (v# 6)))
    body))))))))))))

/-- The context of the kernel's results: `[a, t, s, v, vh, d1]` on the front's. -/
abbrev LnCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: LnFront Γ

/-- The kernel on `[X, T, …]`, its results bound around `body`. -/
def lnKerIR (e : Bool) (P : LFWords) (W : LNWords) {Γ : List Ty} {τ : Ty} (body : Exp (LnCtx Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  lnFrontIR P
    -- d1: [d, lo, s, kf, v, …]
    (.note (.rem "\nd1 = d*(1 - v) of log(1 + v + d) = log(1 + v) + d1; vh: v without its low bits;") <|
     .note (.rem "t + a ~ v/ln b + lo + d1/ln b, t the head.") <|
     .let_ "d1" (.mul64 (v# 0) (.sub64 (.f64 wOne64) (v# 4)))
    -- vh: [d1, d, lo, s, kf, v, …]
    (.let_ "vh" (if e then v# 5 else .ofBits64 (.and (.bits64 (v# 5)) (.word 0xfffffffff8000000#64)))
    -- v, s: [vh, d1, d, lo, s, kf, v, …]
    (.let_ "v" (v# 6) (.let_ "s" (v# 5)
    -- t: [s, v, vh, d1, d, lo, …]
    (.let_ "t" (if e then v# 2 else .mul64 (v# 2) (.f64 W.chh))
    -- a: [t, s, v, vh, d1, d, lo, …]
    (.let_ "a" (if e then .add64 (v# 6) (v# 4) else
        .add64 (.mul64 (.sub64 (v# 2) (v# 3)) (.f64 W.chh))
          (.add64 (.mul64 (v# 2) (.f64 W.c2)) (.add64 (.mul64 (v# 4) (.f64 P.c0h)) (v# 6))))
      body))))))

/-- `h`, `v2` and `l` on `[a, t, s, v, …]`, bound around `body`: `[l, v2, h, a, t, s, v, …]`. -/
def lnHLIR (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t, a (low part) and a polynomial in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  (.let_ "l" (.add64 (.mul64 (v# 0)
      (.add64 (.mul64 (v# 0)
        (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 5) (.f64 P.p5)) (.f64 P.p4)))
          (.add64 (.mul64 (v# 5) (.f64 P.p3)) (.f64 P.p2))))
        (.add64 (.mul64 (v# 5) (.f64 P.p1)) (.f64 P.p0))))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
    body))

/-- The correctly rounded program, `g` its slow path, printed as the cold function `cold`. -/
def dnCrFn (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) :
    Fn1D :=
  ⟨name, lpShellIR false lo (lnKerIR e P W (lnHLIR P
      -- e: [l, v2, h, …]
      (.note (.rem "Ziv's test: if h + (l - e) and h + (l + e) round apart, the slow path") <|
       .let_ "e" (.add64 (.mul64 (v# 1) (.f64 P.cE)) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
        (.word 0x7fffffffffffffff#64))) (.f64 wP69)))
      -- [e, l, v2, h, …]
      (.ite (.expect (.ult (.word 0#64) (.xor (.bits64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0))))
          (.bits64 (.add64 (v# 3) (.add64 (v# 1) (v# 0)))))) false)
        (g.cold cold (v# 27)) (.add64 (v# 3) (v# 1))))))
    (lpRestCrIR e true P (g.cold cold))⟩

/-- The faithful program. -/
def dnP0Fn (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) :
    Fn1D :=
  ⟨name, lpShellIR false lo (lnKerIR e P W (lnHLIR P (.add64 (v# 2) (v# 0))))
    (lpRestPIR e .prod P (g.cold cold (v# 0)))⟩

/-- The interval program. -/
def dnInFn (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1DI) (cold name : String) :
    Fn1DI :=
  ⟨name, lpShellIR false lo (lnKerIR e P W (lnHLIR P
      -- w: [l, v2, h, …]
      (.note (.rem "\nThe ends h + (l -+ w), w about half a unit of h less the error: when they are") <|
       .note (.rem "neighbours, they enclose the result.") <|
       .let_ "w" (.sub64 (nbrHalfIR wNbrD (v# 2)) (.mul64 (v# 1) (.f64 P.cE)))
      -- lo, hi: [w, l, v2, h, …]
      (.let_ "lo" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
      (.let_ "hi" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
        (nbrEndSIR (g.cold cold (v# 29)))))))) (lpRestInIR e true P (g.cold cold))⟩

/-! ## Evaluation -/

/-- The word of `z`. -/
def lnZw (X : Binary64) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) - (lfK X <<< 52)) + 0x4000000000000000#64

theorem lnFrontIR_eval (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (LnFront Γ) τ)
    (pool : Nat → Binary32) (X T : Binary64) (ρ : Env Γ) :
    (lnFrontIR P body).evalP pool (.cons X (.cons T ρ)) = body.evalP pool
      (.cons (lfD P X T) (.cons (lpnLo P X) (.cons (lpnS P X) (.cons (cvt64F (lfK X))
        (.cons (lpnV P X) (.cons (lfZh X) (.cons (lfZ X) (.cons (l64Tab P.R (lfI X))
        (.cons (lnZw X) (.cons (lfI X) (.cons (lfK X)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)) (.cons X (.cons T ρ))))))))))))))) := by
  simp only [lnFrontIR, l64TabIR, Exp.evalP, Env.get]
  rfl

theorem lnKerIR_eval (e : Bool) (P : LFWords) (W : LNWords) {Γ : List Ty} {τ : Ty} (body : Exp (LnCtx Γ) τ)
    (pool : Nat → Binary32) (X T : Binary64) (ρ : Env Γ) :
    (lnKerIR e P W body).evalP pool (.cons X (.cons T ρ)) = body.evalP pool
      (.cons (lfAN e P W X T) (.cons (lpnT e P W X) (.cons (lpnS P X) (.cons (lpnV P X)
        (.cons (if e then lpnV P X else lfVh (lpnV P X)) (.cons (lfD1N P X T)
        (.cons (lfD P X T) (.cons (lpnLo P X) (.cons (lpnS P X) (.cons (cvt64F (lfK X))
        (.cons (lpnV P X) (.cons (lfZh X) (.cons (lfZ X) (.cons (l64Tab P.R (lfI X))
        (.cons (lnZw X) (.cons (lfI X) (.cons (lfK X)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X))
        (.cons X (.cons T ρ))))))))))))))))))))) := by
  unfold lnKerIR
  rw [lnFrontIR_eval]
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get] <;> rfl

theorem lnHLIR_eval (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) τ) (pool : Nat → Binary32) (v s t a : Binary64) (ρ : Env Γ) :
    (lnHLIR P body).evalP pool (.cons a (.cons t (.cons s (.cons v ρ)))) = body.evalP pool
      (.cons (lfHLN P v s t a).2 (.cons (v * v) (.cons (lfHLN P v s t a).1 (.cons a (.cons t
        (.cons s (.cons v ρ))))))) := by
  simp only [lnHLIR, Exp.evalP, Env.get]
  rfl

theorem dnCrFn_run (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1D)
    (cold name : String) (x : Binary64) :
    (dnCrFn e P W lo g cold name).run x =
      if lpDom lo x then lnCr e P W x (g.run x) else lpRestCr e true P x (g.run x) := by
  unfold dnCrFn
  rw [fn1d_run, lpShellIR_eval, lpOnePlusB_false]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lnKerIR_eval, lnHLIR_eval]
    simp only [Exp.evalP, Env.get, Fn1D.cold_eval, decide_eq_true_eq]
    simp only [lnCr, lfOutN, lfAbs, d64]
    rfl
  · exact lpRestCrIR_eval e true P fun y ρ h => by rw [Fn1D.cold_eval, h]

theorem dnP0Fn_run (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1D)
    (cold name : String) (x : Binary64) : (dnP0Fn e P W lo g cold name).run x =
      if lpDom lo x then (lnHL e P W x).1 + (lnHL e P W x).2 else
        lpRestP e .prod P x (g.run x) := by
  unfold dnP0Fn
  rw [fn1d_run, lpShellIR_eval, lpOnePlusB_false]
  refine if_congr Iff.rfl ?_ ?_
  · rw [lnKerIR_eval, lnHLIR_eval]
    simp only [Exp.evalP, Env.get, lnHL]
  · rw [lpRestPIR_eval, Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

theorem dnInFn_run (e : Bool) (P : LFWords) (W : LNWords) (lo : BitVec 64) (g : Fn1DI)
    (cold name : String) (x : Binary64) : (dnInFn e P W lo g cold name).run x =
      if lpDom lo x then lnIn e P W x (g.run x) else lpRestIn e true P x (g.run x) := by
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ),
      y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun y ρ h => by rw [Fn1DI.cold_eval, h]
  unfold dnInFn
  refine fn1di_run _ _ _ ?_
  rw [lpShellIR_eval, lpOnePlusB_false]
  by_cases h : lpDom lo x
  · rw [ite_eq_left h, ite_eq_left h, lnKerIR_eval, lnHLIR_eval]
    simp only [nbrHalfIR, Exp.evalP, Env.get]
    rw [nbrEndSIR_eval (z := g.run x) _ _ _ (hc _ _ (by simp only [Exp.evalP, Env.get]))]
    simp only [lnIn, lfNbrN, lfNbrWN, nbrHalf, d64]
  · rw [ite_eq_right h, ite_eq_right h]
    exact lpRestInIR_eval e true P hc

end Mathri.Log1p
