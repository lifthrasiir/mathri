/-
The FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.F64.PnFn`, base `b`), with the same
words, tables and polynomial coefficients. The two products of `p3` whose rounding would cost too
much are made exact by splitting a factor (`Mathri.NoFma.nf_prod2`): `z·R[j]` as in the FMA-free
`p1`, and `w·C0` in base 2 (`k·C` in base `e`); the sum ends in two parts `b + e`, `b` of the size
of the result.

    if bits(x) - 2^52 < 0x7fe0000000000000         -- x positive and normal
      p's reduction: kk, j, z
      zh = hi(z, 27),  rh = hi(R[j], 26)
      w  = (zh·rh - 1) + (zh·(R[j] - rh) + (z - zh)·R[j])        w = z - 1 exactly where R = 1
      w2 = w·w,  q ≈ C1 + C2·w + … + C5·w⁴                       Estrin, without FMA
      kf = kk - 1024,  m = w2·q
      base 2 (C = 1):  ch = hi(C0, 27),  wh = hi(w, 26)
        b = (kf + T[j]) + ch·wh                                    ch·wh exact
        e = (ch·(w - wh) + (C0 - ch)·w) + m                        ≈ w·C0 - ch·wh + m
      base e (C0 = 1): ch = hi(C, 27)
        b = (kf·ch + T[j]) + w                                     kf·ch exact
        e = kf·(C - ch) + m
      b + e
    else
      the fallback (the FMA-free `p0`), on the same x
-/
module

public import Mathri.Log2.F64.PnFn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- The sum `b + e`, from `w`, `kf`, `T[j]` and `m = w2·q`. -/
def lr3nTail (P : LR64Words) (w kf t m : Binary64) : Binary64 :=
  if P.addA then
    let ch := hi (d64 P.wC) 27
    (kf * ch + t + w) + (kf * (d64 P.wC - ch) + m)
  else
    let ch := hi (d64 P.c0) 27
    (kf * d64 P.wC + t + ch * hi w 26) + ((ch * (w - hi w 26) + (d64 P.c0 - ch) * w) + m)

/-- The FMA-free fast path, on a positive normal `x`. -/
def lr3nFast (P : LR64Words) (Q : LRQ) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let r := l64Tab P.R iw
  let zh := hi z 27
  let w := (zh * hi r 26 - d64 wOne64) + (zh * (r - hi r 26) + (z - zh) * r)
  let w2 := w * w
  let q := Q.qf w w2
  let kf := cvt64F kk - d64 w1024
  lr3nTail P w kf (l64Tab P.T iw) (w2 * q)

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
abbrev lr3nF (P : LR64Words) (Q : LRQ) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (lr3nFast P Q) slow

/-! ## The program -/

/-- `b + e`, on `[t, m, kf, q, w2, w, …]`. -/
def lr3nTailIR (P : LR64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if P.addA then
    -- ch: [t, m, kf, q, w2, w]
    .note (.rem "Sum for base e (C0 = 1): split C so that kf*ch is exact; result b + e.") <|
    .let_ "ch" (hiIR (.f64 P.wC) 27)
    -- [ch, t, m, kf, q, w2, w]
    (.add64 (.add64 (.add64 (.mul64 (v# 3) (v# 0)) (v# 1)) (v# 6))
      (.add64 (.mul64 (v# 3) (.sub64 (.f64 P.wC) (v# 0))) (v# 2)))
  else
    .note (.rem "Sum for base 2: split C0 and w so that ch * hi(w) is exact; result b + e.") <|
    .let_ "ch" (hiIR (.f64 P.c0) 27)
    (.add64 (.add64 (.add64 (.mul64 (v# 3) (.f64 P.wC)) (v# 1)) (.mul64 (v# 0) (hiIR (v# 6) 26)))
      (.add64 (.add64 (.mul64 (v# 0) (.sub64 (v# 6) (hiIR (v# 6) 26)))
        (.mul64 (.sub64 (.f64 P.c0) (v# 0)) (v# 6))) (v# 2)))

/-- The fast path, on `x` on top of the context. -/
def lr3nFastIR (P : LR64Words) (Q : LRQ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ix: [x]
  .note (.rem "Reduction: x = 2^(kk - 1024) * z with z in [0.7, 1.4); j selects the tables.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x]
  (.let_ "r" (l64TabIR P.R (v# 1))
  -- zh: [r, z, iw, kk, u, ix, x]
  (.note (.rem "\nw = z*R[j] - 1 without FMA: zh * hi(R[j]) is exact, the other two") <|
   .note (.rem "products give the rest.") <|
   .let_ "zh" (hiIR (v# 1) 27)
  -- w: [zh, r, z, iw, kk, u, ix, x]
  (.let_ "w" (.add64 (.sub64 (.mul64 (v# 0) (hiIR (v# 1) 26)) (.f64 wOne64))
      (.add64 (.mul64 (v# 0) (.sub64 (v# 1) (hiIR (v# 1) 26)))
        (.mul64 (.sub64 (v# 2) (v# 0)) (v# 1))))
  -- w2: [w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "q: the polynomial for the terms from w^2 on.") <|
   .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "q" Q.qIR
  -- kf: [q, w2, w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "\nExponent, m = w^2 * q and the table value T[j] = -log_b(R[j]).") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 7)) (.f64 w1024))
  -- m: [kf, q, w2, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "m" (.mul64 (v# 2) (v# 1))
  -- t: [m, kf, q, w2, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "t" (l64TabIR P.T (v# 8))
  -- [t, m, kf, q, w2, w, zh, r, z, iw, kk, u, ix, x]
  (lr3nTailIR P)))))))))))))

private theorem lr3nTailIR_eval (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (t m kf q w2 w : Binary64) (ρ : Env Γ) :
    (lr3nTailIR P).evalP pool (.cons t (.cons m (.cons kf (.cons q (.cons w2 (.cons w ρ)))))) =
      lr3nTail P w kf t m := by
  unfold lr3nTailIR lr3nTail
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, hiIR, Exp.evalP, Env.get] <;> rfl

private theorem lr3nFastIR_eval (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr3nFastIR P Q).evalP pool (.cons x ρ) = lr3nFast P Q x := by
  simp only [lr3nFastIR, hiIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lr3nTailIR_eval]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lr3nIR (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "x positive and normal: the fast path; other inputs: the fallback function.") <|
  .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lr3nFastIR P Q) slow

/-- The function an instance names. -/
def lr3nFn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, lr3nIR P Q slow⟩

theorem lr3nFn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (lr3nFn P Q slow name).run x = lr3nF P Q slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold lr3nFn Fn1D.run Exp.eval lr3nIR lr3nF lq64G
  simp only [Exp.evalP, Env.get, lr3nFastIR_eval, decide_eq_true_eq, h0]

end Mathri.Log2
