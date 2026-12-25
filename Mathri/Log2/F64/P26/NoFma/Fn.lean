/-
The FMA-free binary64 `log2_p26` and `log_p26` (`Mathri.Log2.F64.PnFn`, base `b`), with the same
words, tables and polynomial coefficients: every FMA becomes a product rounded before its sum.

    if bits(x) - 2^52 < 0x7fe0000000000000         -- x positive and normal
      p's reduction: kk, j, z
      w  = z·R[j] - 1                                z - 1 exactly where R = 1
      w2 = w·w,  q ≈ C1 + C2·w                       the polynomial (`LRQ`), without FMA
      kf = kk - 1024
      s  = kf·C + T[j]
      a  = w·C0 + s                                  s + w when C0 = 1 (base e)
      w2·q + a
    else
      the fallback (the FMA-free `p0`), on the same x

The rounding of `z·R[j]` costs up to `u` off `1`, against `|log_b x| ≥ 1/386`: hundreds of ulps,
far within `2^26` (`Mathri.Log2.F64.P26.NoFma.Core`).
-/
module

public import Mathri.Log2.F64.PnFn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- `a = w·C0 + s`, or `s + w`. -/
def lrnA (P : LR64Words) (w s : Binary64) : Binary64 :=
  if P.addA then s + w else w * d64 P.c0 + s

/-- The FMA-free fast path, on a positive normal `x`. -/
def lr64nFast (P : LR64Words) (Q : LRQ) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := z * l64Tab P.R iw - d64 wOne64
  let w2 := w * w
  let q := Q.qf w w2
  let kf := cvt64F kk - d64 w1024
  let s := kf * d64 P.wC + l64Tab P.T iw
  w2 * q + lrnA P w s

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
abbrev lr64nF (P : LR64Words) (Q : LRQ) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (lr64nFast P Q) slow

/-! ## The program -/

/-- `a`, on `[s, kf, q, w2, w, …]`. -/
def lrnAIR (P : LR64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if P.addA then .add64 (v# 0) (v# 4) else .add64 (.mul64 (v# 4) (.f64 P.c0)) (v# 0)

/-- The fast path, on `x` on top of the context. -/
def lr64nFastIR (P : LR64Words) (Q : LRQ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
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
  -- w: [z, iw, kk, u, ix, x]
  (.note (.rem "w = z*R[j] - 1 with a rounded product: fine at this accuracy.") <|
   .let_ "w" (.sub64 (.mul64 (v# 0) (l64TabIR P.R (v# 1))) (.f64 wOne64))
  -- w2: [w, z, iw, kk, u, ix, x]
  (.note (.rem "q: the low-degree polynomial for the terms from w^2 on.") <|
   .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, z, iw, kk, u, ix, x]
  (.let_ "q" Q.qIR
  -- kf: [q, w2, w, z, iw, kk, u, ix, x]
  (.note (.rem "\ns = kf*C + T[j]: log_b of 2^kf and of 1/R[j].") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 5)) (.f64 w1024))
  -- s: [kf, q, w2, w, z, iw, kk, u, ix, x]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 P.wC)) (l64TabIR P.T (v# 5)))
  -- a: [s, kf, q, w2, w, z, iw, kk, u, ix, x]
  (.note (.rem "a = s + w*C0 (s + w if C0 = 1); result w^2 * q + a.") <|
   .let_ "a" (lrnAIR P)
  -- [a, s, kf, q, w2, w, z, iw, kk, u, ix, x]
  (.add64 (.mul64 (v# 4) (v# 3)) (v# 0))))))))))))

private theorem lrnAIR_eval (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrnAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrnA P w s := by
  unfold lrnAIR lrnA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

private theorem lr64nFastIR_eval (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64nFastIR P Q).evalP pool (.cons x ρ) = lr64nFast P Q x := by
  simp only [lr64nFastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrnAIR_eval]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lr64nIR (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "x positive and normal: the fast path; other inputs: the fallback function.") <|
  .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lr64nFastIR P Q) slow

/-- The function an instance names. -/
def lr64nFn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, lr64nIR P Q slow⟩

theorem lr64nFn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (lr64nFn P Q slow name).run x = lr64nF P Q slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold lr64nFn Fn1D.run Exp.eval lr64nIR lr64nF lq64G
  simp only [Exp.evalP, Env.get, lr64nFastIR_eval, decide_eq_true_eq, h0]

end Mathri.Log2
