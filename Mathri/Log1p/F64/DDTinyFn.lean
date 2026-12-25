/-
The correctly rounded and the interval programs of `log(1 + x)/L` on a tiny `x`, `2^-1018 ≤ |x| < 2^-40`, in
front of the slow path. In SPMD code a cold call runs lane by lane, and nearly half of the binary64 numbers
are tiny. With `x = X·2^-K`, `1 ≤ |X| < 2`, by the word, and the kernel's words `C0h + C0l` near `1/L` and `p0`
near `-1/(2L)`,

    h = RN(X·C0h),   l = (X·C0h - h) + X·(C0l + x·p0),   h + l near 2^K·log(1 + x)/L

so that nothing overflows or underflows whatever `x`; then a rounding test (`Mathri.Log2p1.lp_ziv`) or the
neighbour test (`Mathri.F64.nbrAB`), and `2^-K` by the word, exact as the results are normal.

* `lpTnDom`: the domain;  `lpTnD`: `K` as a word;  `lpTnHL`: `h` and `l`, with FMA or without (`nf`).
* `lpTnCr`, `lpTnIn`: the programs, `lpTnCrIR` and `lpTnInIR` as MathriIR.
-/
module

public import Mathri.F64.FmaN
public import Mathri.F64.NbrIR
public import Mathri.F64.Word
public import Mathri.Log.F64.CR.FastDDFn
public import Mathri.Log1p.F64.DDEnd
public import Mathri.Log2p1.F64.CR.Ziv

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `2^-1018 ≤ |x| < 2^-40`, by the word. -/
def lpTnDom (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 0x0050000000000000#64).toNat <
    (0x3d20000000000000#64).toNat

instance (x : Binary64) : Decidable (lpTnDom x) := by unfold lpTnDom; infer_instance

/-- `K·2^52` for `|x|` in the binade of `2^-K`. -/
def lpTnD (x : Binary64) : BitVec 64 :=
  0x3ff0000000000000#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7ff0000000000000#64)

/-- `X = x·2^K`. -/
def lpTnX (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + lpTnD x).toNat

/-- `y·2^-K`. -/
def lpTnS (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - lpTnD x).toNat

/-- `h` and `l`. -/
def lpTnHL (nf : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  (lpTnX x * d64 P.c0h, fmaN nf (lpTnX x) (fmaN nf x (d64 P.p0) (d64 P.c0l))
    (fmsN nf (lpTnX x) (d64 P.c0h) (lpTnX x * d64 P.c0h)))

/-- The rounding test. -/
def lpTnCr (nf : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  let r := lpTnHL nf P x
  let lb := r.1 + (r.2 - r.1 * d64 Log2p1.wE62)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 + r.1 * d64 Log2p1.wE62)))).toNat then slow
  else lpTnS x lb

/-- The neighbour test on `h` and `l`. -/
def lpTnInR (h l x : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  if nbrOKS (h + (l - nbrHalf wNbrD h)) (h + (l + nbrHalf wNbrD h)) then
    (lpTnS x (h + (l - nbrHalf wNbrD h)), lpTnS x (h + (l + nbrHalf wNbrD h))) else slow

/-- The neighbour test. -/
def lpTnIn (nf : Bool) (P : LFWords) (x : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  lpTnInR (lpTnHL nf P x).1 (lpTnHL nf P x).2 x slow

/-! ## The program -/

/-- `lpTnDom`, on `[x]`. -/
def lpTnDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0050000000000000#64))
    (.word 0x3d20000000000000#64)

/-- `[l, h, X, K, x]` from `[x]`. -/
def lpTnHLIR (nf : Bool) (P : LFWords) {τ : Ty} (body : Exp [.f64, .f64, .f64, .u64, .f64] τ) : Exp [.f64] τ :=
  .note (.rem "2^-1018 <= |x| < 2^-40: X = x*2^k in [1, 2), kw = k*2^52;") <|
  .note (.rem "h + l ~ X*(1/ln b - x/(2*ln b)).") <|
  .let_ "kw" (.isub (.word 0x3ff0000000000000#64) (.and (.bits64 (v# 0)) (.word 0x7ff0000000000000#64)))
  (.let_ "X" (.ofBits64 (.iadd (.bits64 (v# 1)) (v# 0)))
  (.let_ "h" (.mul64 (v# 0) (.f64 P.c0h))
  (.let_ "l" (fmaNIR nf (v# 1) (fmaNIR nf (v# 3) (.f64 P.p0) (.f64 P.c0l)) (fmsNIR nf (v# 1) (.f64 P.c0h) (v# 0)))
    body)))

/-- `lpTnCr`, `slow` on `[ub, lb, E, l, h, X, K, x]`. -/
def lpTnCrIR (nf : Bool) (P : LFWords)
    (slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  lpTnHLIR nf P
    (.note (.rem "Ziv's test: if both ends round alike, that is the result, times 2^-k by the word.") <|
     .let_ "e" (.mul64 (v# 1) (.f64 Log2p1.wE62))
    (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.expect (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0)))) false) slow
      (.ofBits64 (.isub (.bits64 (v# 1)) (v# 6)))))))

/-- `nbrOKS lo hi`, on `[hi, lo, …]`. -/
def lpTnOKIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .eq (.or (.and (.iadd (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64)) (.word 0xfffffffffffffffd#64))
    (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64)

/-- `lpTnIn`, `slow` on `[hi, lo, w, l, h, X, K, x]`. -/
def lpTnInIR (nf : Bool) (P : LFWords)
    (slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  lpTnHLIR nf P
    (.note (.rem "The ends h + (l -+ w): when they are neighbours, they enclose the result, times 2^-k") <|
     .note (.rem "by the word.") <|
     .let_ "w" (nbrHalfIR wNbrD (v# 1))
    (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "hi" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.expect lpTnOKIR true)
      (.tcons (.ofBits64 (.isub (.bits64 (v# 1)) (v# 6)))
        (.tcons (.ofBits64 (.isub (.bits64 (v# 0)) (v# 6))) .tnil)) slow))))

/-! ## Evaluation -/

theorem lpTnDomIR_eval (pool : Nat → Binary32) (x : Binary64) :
    lpTnDomIR.evalP pool (.cons x .nil) = decide (lpTnDom x) := by
  simp only [lpTnDomIR, lpTnDom, Exp.evalP, Env.get]

theorem lpTnHLIR_eval (nf : Bool) (P : LFWords) {τ : Ty} (body : Exp [.f64, .f64, .f64, .u64, .f64] τ)
    (pool : Nat → Binary32) (x : Binary64) :
    (lpTnHLIR nf P body).evalP pool (.cons x .nil) = body.evalP pool
      (.cons (lpTnHL nf P x).2 (.cons (lpTnHL nf P x).1 (.cons (lpTnX x) (.cons (lpTnD x) (.cons x .nil))))) := by
  simp only [lpTnHLIR, Exp.evalP, Env.get, fmaNIR_eval, fmsNIR_eval]
  rfl

theorem lpTnCrIR_eval (nf : Bool) (P : LFWords)
    {slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] .f64} (pool : Nat → Binary32)
    {x z : Binary64} (h : ∀ a b c d e f k, slow.evalP pool (.cons a (.cons b (.cons c (.cons d (.cons e
      (.cons f (.cons k (.cons x .nil)))))))) = z) :
    (lpTnCrIR nf P slow).evalP pool (.cons x .nil) = lpTnCr nf P x z := by
  unfold lpTnCrIR lpTnCr
  rw [lpTnHLIR_eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h]
  rfl

theorem lpTnOKIR_eval {Γ : List Ty} (pool : Nat → Binary32) (hi lo : Binary64) (ρ : Env Γ) :
    lpTnOKIR.evalP pool (.cons hi (.cons lo ρ)) = decide (nbrOKS lo hi) := by
  simp only [lpTnOKIR, Exp.evalP, Env.get, nbrOKS]

theorem lpTnInIR_eval (nf : Bool) (P : LFWords)
    {slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] (.tup [.f64, .f64])}
    {x : Binary64} {z : Binary64 × Binary64}
    (h : ∀ a b c d e f k, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons c (.cons d
      (.cons e (.cons f (.cons k (.cons x .nil)))))))) = (z.1, z.2, ())) :
    (lpTnInIR nf P slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lpTnIn nf P x z).1, (lpTnIn nf P x z).2, ()) := by
  have hw : ∀ a : Binary64, ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&&
      0x7ff0000000000000#64) - wNbrD).toNat = nbrHalf wNbrD a := fun _ => rfl
  have hS : ∀ y : Binary64, ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) -
      lpTnD x).toNat = lpTnS x y := fun _ => rfl
  unfold lpTnInIR lpTnIn
  rw [lpTnHLIR_eval]
  generalize (lpTnHL nf P x).1 = a
  generalize (lpTnHL nf P x).2 = b
  simp only [nbrHalfIR, Exp.evalP, Env.get, lpTnOKIR_eval, decide_eq_true_eq, h, hw, hS]
  unfold lpTnInR
  generalize a + (b - nbrHalf wNbrD a) = lo
  generalize a + (b + nbrHalf wNbrD a) = hi
  by_cases hc : nbrOKS lo hi
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

end Mathri.Log1p
