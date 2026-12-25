/-
The binary64 correctly rounded `log`, `log2` and `log10` with a fast path, as MathriIR programs. On a
positive normal `x = 2^k·z`, by the word (`Mathri.Log.F64.CR.FastRed`):

    v = z·R[j] - 1,  s = kk·CH + Lh[j]     exact, kk = k + 1024
    lo = fma(kk, CL, Ll[j])
    base e:     t = v,                a = lo
    base 2, 10: t = v·C0h,            a = fma(v, C0h, -t) + fma(v, C0l, lo)
    h + l and the test of Mathri.Log.F64.CR.FastEnd on v, s, t, a

Where the test fails, and on every other input, the program `g` runs, called as a cold function: the
correctly rounded function without a fast path. The programs need FMA.
-/
module

public import Mathri.Log.F64.CR.FastRed
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The fast path in base `e`. -/
noncomputable def lfLn (P : LFWords) (x slow : Binary64) : Binary64 :=
  lfEnd P (lfV P x) (lfS P x) (lfV P x) (lfLo P x) slow

/-- The fast path in another base. -/
noncomputable def lfLg (P : LFWords) (x slow : Binary64) : Binary64 :=
  let v := lfV P x
  let t := v * d64 P.c0h
  lfEnd P v (lfS P x) t
    (ExecFloat.Binary.fma v (d64 P.c0h) (-t) + ExecFloat.Binary.fma v (d64 P.c0l) (lfLo P x)) slow

/-- The fast path of the base: `e` or another. -/
noncomputable def lf64Main (e : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  if e then lfLn P x slow else lfLg P x slow

/-- The whole function: the fast path on positive normal `x`, `slow` elsewhere. -/
noncomputable def lf64F (e : Bool) (P : LFWords) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (fun x => lf64Main e P x (slow x)) slow

/-! ## The program -/

/-- `lfEndF` on `[a, t, s, v]` on top of the context: `slow`, and `fin` for `f` of `h + l`, see
`[e, l, v2, h, a, t, s, v]`. -/
def lfEndIR (P : LFWords) {Γ : List Ty} (slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- h: [a, t, s, v]
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- v2: [h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  -- l: [v2, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 5) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 5) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 5) (.f64 P.p1) (.f64 P.p0)))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
  -- e: [l, v2, h, a, t, s, v]
  (.let_ "e" (.fma64 (v# 1) (.f64 P.cE) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
      (.word 0x7fffffffffffffff#64))) (.f64 wP70)))
  -- [e, l, v2, h, a, t, s, v]
  (.note (.rem "Ziv's test: if h + (l - e) and h + (l + e) round apart, the slow path") <|
   .ite (.expect (.ult (.word 0#64) (.xor (.bits64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0))))
      (.bits64 (.add64 (v# 3) (.add64 (v# 1) (v# 0)))))) false)
    slow fin))))

theorem lfEndIR_eval (P : LFWords) {Γ : List Ty} {slow fin : Exp (.f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} {w : Binary64} {f : Binary64 → Binary64}
    (v s t a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32)
    (hs : ∀ e l v2 h, slow.evalP pool (.cons e (.cons l (.cons v2 (.cons h (.cons a (.cons t
      (.cons s (.cons v ρ)))))))) = w)
    (hf : ∀ e l v2 h, fin.evalP pool (.cons e (.cons l (.cons v2 (.cons h (.cons a (.cons t
      (.cons s (.cons v ρ)))))))) = f (h + l)) :
    (lfEndIR P slow fin).evalP pool (.cons a (.cons t (.cons s (.cons v ρ)))) =
      lfEndF P v s t a f w := by
  simp only [lfEndIR, Exp.evalP, Env.get, hs, hf, decide_eq_true_eq]
  rfl

/-- The front, on `x` on top of the context: `kf`, `v`, `s`, `lo` bound around `body`. -/
def lfFrontIR (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  -- ix: [x]
  .note (.rem "x = 2^kk * z, z near 1; iw = table index, v = z*R[iw] - 1, small") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- v: [iw, kk, u, ix, x]
  (.let_ "v" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
        (.word 0x4000000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMOne64))
  -- kf: [v, iw, kk, u, ix, x]
  (.note (.rem "s + lo = kk * log(2) - log(R[iw]), from the tables, in the result's base") <|
   .let_ "kf" (.cvt64 (v# 2))
  -- s: [kf, v, iw, kk, u, ix, x]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 2)))
  -- lo: [s, kf, v, iw, kk, u, ix, x]
  (.let_ "lo" (.fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 3)))
  -- [lo, s, kf, v, iw, kk, u, ix, x]
  body)))))))

theorem lfFrontIR_eval (P : LFWords) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (x : Binary64) (ρ : Env Γ) :
    (lfFrontIR P body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (lfLo P x) (.cons (lfS P x) (.cons (cvt64F (lfK x)) (.cons (lfV P x) (.cons (lfI x)
        (.cons (lfK x) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))) := by
  simp only [lfFrontIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The fast path in base `e`, on `x`. -/
def lfLnIR (P : LFWords) (g : Fn1D) (name : String) : Exp [.f64] .f64 :=
  lfFrontIR P
    -- s, t = v, a = lo on top: [lo, s, kf, v, …, x]
    (.let_ "v" (v# 3) (.let_ "s" (v# 2) (.let_ "t" (v# 1) (.let_ "a" (v# 3)
      (lfEndIR P (g.cold name (v# 16)) (.add64 (v# 3) (v# 1)))))))

/-- The fast path in another base, on `x`. -/
def lfLgIR (P : LFWords) (g : Fn1D) (name : String) : Exp [.f64] .f64 :=
  lfFrontIR P
    -- [lo, s, kf, v, …, x]
    (.note (.rem "\nbase other than e: t + a = v times the slope c0h + c0l of the log at 1") <|
     .let_ "v" (v# 3) (.let_ "s" (v# 2) (.let_ "t" (.mul64 (v# 1) (.f64 P.c0h))
      (.let_ "a" (.add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0)))
          (.fma64 (v# 2) (.f64 P.c0l) (v# 3)))
        (lfEndIR P (g.cold name (v# 16)) (.add64 (v# 3) (v# 1)))))))

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def lf64Fn (e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x; the slow function on all other inputs") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (if e then lfLnIR P g cold else lfLgIR P g cold) (g.cold cold (v# 0))⟩

private theorem lfLnIR_eval (P : LFWords) (g : Fn1D) (name : String) (x : Binary64) :
    (lfLnIR P g name).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lfLn P x (g.run x) := by
  unfold lfLnIR
  rw [lfFrontIR_eval]
  simp only [Exp.evalP, Env.get]
  refine lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => ?_) fun e l v2 h => ?_
  · rw [Fn1D.cold_eval]
    simp only [Exp.evalP, Env.get]
  · simp only [Exp.evalP, Env.get, id_eq]

private theorem lfLgIR_eval (P : LFWords) (g : Fn1D) (name : String) (x : Binary64) :
    (lfLgIR P g name).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lfLg P x (g.run x) := by
  unfold lfLgIR
  rw [lfFrontIR_eval]
  simp only [Exp.evalP, Env.get]
  refine lfEndIR_eval P _ _ _ _ _ _ (fun e l v2 h => ?_) fun e l v2 h => ?_
  · rw [Fn1D.cold_eval]
    simp only [Exp.evalP, Env.get]
  · simp only [Exp.evalP, Env.get, id_eq]

theorem lf64Fn_run (e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) (x : Binary64) :
    (lf64Fn e P g cold name).run x = lf64F e P g.run x := by
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  cases e
  · have h := lfLgIR_eval P g cold x
    unfold lf64Fn Fn1D.run Exp.eval lf64F lq64G lf64Main
    simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, h, hc, Env.get, decide_eq_true_eq]
    rfl
  · have h := lfLnIR_eval P g cold x
    unfold lf64Fn Fn1D.run Exp.eval lf64F lq64G lf64Main
    simp only [↓reduceIte, Exp.evalP, h, hc, Env.get, decide_eq_true_eq]
    rfl

end Mathri.Log
