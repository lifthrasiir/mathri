/-
The binary64 `log2_pN` and `log_pN` (`N ≥ 3`) as MathriIR programs, in base `b` with `L = log b`:
`p1`'s reduction (`Mathri.Log2.F64.P1.Fn`) with one table of `-log R / L` rounded to binary64, no
correction terms, and a short polynomial.

    if bits(x) - 2^52 < 0x7fe0000000000000         -- x positive and normal
      u  = bits(x) + (2^62 - OFF),  kk = u >> 52,  j = (u >> 45) mod 128
      z  = value of bits(x) - kk·2^52 + 2^62                   z ∈ [0.7, 1.4), x = 2^(kk-1024)·z
      w  = fma(z, R[j], -1),  w2 = w·w
      q  ≈ C1 + C2·w + …                                       the tier's polynomial (`LRQ`)
      kf = kk - 1024
      s  = fma(kf, C, T[j])                                    C = RN(log_b 2), T = RN(-log R / L)
      a  = fma(w, C0, s)                                       s + w when C0 = 1 (base e)
      fma(w2, q, a)
    else
      the faithful function, on the same x

`R = 1` and `T = 0` on the one interval around `1` only (`Mathri.Log2.F64.PnTable`), so that
`|w| ≤ 1/255` everywhere. The program needs FMA.
-/
module

public import Mathri.Log2.F64.P1.Fn
public import Mathri.Log2.Poly

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of the fast path but the polynomial `q`: `C`, `C0`, whether `a` is an addition
(`C0 = 1`), the tables `R` and `T`. -/
structure LR64Words where
  wC : Nat
  c0 : Nat
  addA : Bool
  R : List (BitVec 64)
  T : List (BitVec 64)

/-- The polynomial `q` of a tier: its program on `w2 = RN(w·w)` (on top) and `w`, its Lean model
`qf w w2`, and the coefficients `Qc` of the polynomial `Q` it computes, within `4u` for
`|w| ≤ 1/255`. -/
structure LRQ where
  qf : Binary64 → Binary64 → Binary64
  qIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64
  eval : ∀ (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) (w2 w : Binary64),
    (qIR (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = qf w w2
  Qc : List ℚ
  spec : ∀ w w2 : Binary64, Fin64 w → Fin64 w2 → |val w| ≤ 1 / 255 →
    |val w2 - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075 →
    Fin64 (qf w w2) ∧ |val (qf w w2) - hornR (Qc.map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 4 / 2 ^ 53 ∧
      |hornR (Qc.map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 1

/-! ## The Lean model -/

/-- `a = fma(w, C0, s)`, or `s + w`. -/
def lrA (P : LR64Words) (w s : Binary64) : Binary64 :=
  if P.addA then s + w else ExecFloat.Binary.fma w (d64 P.c0) s

/-- The fast path, on a positive normal `x`. -/
def lr64Fast (P : LR64Words) (Q : LRQ) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := ExecFloat.Binary.fma z (l64Tab P.R iw) (d64 wMOne64)
  let w2 := w * w
  let q := Q.qf w w2
  let kf := cvt64F kk - d64 w1024
  let s := ExecFloat.Binary.fma kf (d64 P.wC) (l64Tab P.T iw)
  ExecFloat.Binary.fma w2 q (lrA P w s)

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
abbrev lr64F (P : LR64Words) (Q : LRQ) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (lr64Fast P Q) slow

/-! ## The program -/

/-- `a`, on `[s, kf, q, w2, w, …]`. -/
def lrAIR (P : LR64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if P.addA then .add64 (v# 0) (v# 4) else .fma64 (v# 4) (.f64 P.c0) (v# 0)

/-- The fast path, on `x` on top of the context. -/
def lr64FastIR (P : LR64Words) (Q : LRQ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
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
  (.note (.rem "w = z*R[j] - 1, rounded once; |w| <= 1/255, and R = 1 around z = 1.") <|
   .let_ "w" (.fma64 (v# 0) (l64TabIR P.R (v# 1)) (.f64 wMOne64))
  -- w2: [w, z, iw, kk, u, ix, x]
  (.note (.rem "q: the low-degree polynomial for the terms from w^2 on.") <|
   .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- q: [w2, w, z, iw, kk, u, ix, x]
  (.let_ "q" Q.qIR
  -- kf: [q, w2, w, z, iw, kk, u, ix, x]
  (.note (.rem "\ns = kf*C + T[j]: log_b of 2^kf and of 1/R[j].") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 5)) (.f64 w1024))
  -- s: [kf, q, w2, w, z, iw, kk, u, ix, x]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wC) (l64TabIR P.T (v# 5)))
  -- a: [s, kf, q, w2, w, z, iw, kk, u, ix, x]
  (.note (.rem "a = s + w*C0 (s + w if C0 = 1); result w^2 * q + a.") <|
   .let_ "a" (lrAIR P)
  -- [a, s, kf, q, w2, w, z, iw, kk, u, ix, x]
  (.fma64 (v# 4) (v# 3) (v# 0))))))))))))

private theorem lrAIR_eval (P : LR64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (s kf q w2 w : Binary64) (ρ : Env Γ) :
    (lrAIR P).evalP pool (.cons s (.cons kf (.cons q (.cons w2 (.cons w ρ))))) = lrA P w s := by
  unfold lrAIR lrA
  cases P.addA <;> simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]

private theorem lr64FastIR_eval (P : LR64Words) (Q : LRQ) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (lr64FastIR P Q).evalP pool (.cons x ρ) = lr64Fast P Q x := by
  simp only [lr64FastIR, l64TabIR, Exp.evalP, Env.get, Q.eval, lrAIR_eval]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lr64IR (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "x positive and normal: the fast path; other inputs: the fallback function.") <|
  .ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) (lr64FastIR P Q) slow

/-- The function an instance names. -/
def lr64Fn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, lr64IR P Q slow⟩

theorem lr64Fn_run (P : LR64Words) (Q : LRQ) {slow : Exp [.f64] .f64}
    {slowF : Binary64 → Binary64} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary64) : (lr64Fn P Q slow name).run x = lr64F P Q slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold lr64Fn Fn1D.run Exp.eval lr64IR lr64F lq64G
  simp only [Exp.evalP, Env.get, lr64FastIR_eval, decide_eq_true_eq, h0]

end Mathri.Log2
