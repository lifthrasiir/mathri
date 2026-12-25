/-
The correctly rounded and the interval programs of `x/π` on a tiny `x`, `2^-1018 ≤ |x| < 2^-32`, where
`atanpi x` and `asinpi x` are `x/π` to `2^-65`, relatively. They stand in front of the slow path: in SPMD
code a cold call runs lane by lane, and nearly half of the binary64 numbers are tiny. With `X = x·2^K`,
`1 ≤ |X| < 2`, by the word, and `K0 + K1 ≈ 1/π`,

    h = RN(X·K0),   l = (X·K0 - h) + X·K1

so that nothing overflows or underflows whatever `x`; then Ziv's test (`Mathri.Log2p1.lp_ziv`) or the
neighbour test (`Mathri.F64.nbrAB`), and `2^-K` by the word, exact as the results are normal.

* `tnDom`: the domain;  `tnD`: `K` as a word;  `tnHL`: `h` and `l`, with FMA or without (`nf`).
* `tnCr`, `tnIn`: the programs, `tnCrIR` and `tnInIR` as MathriIR.
* `tnAccF`, `tnSlowF`: `tnCr` in front of an accurate path on the word, `tnIn` in front of a slow path.
-/
module

public import Mathri.F64.FmaN
public import Mathri.F64.NbrIR
public import Mathri.Atan.F64.CR.Fn
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.F64.IN.Const
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The Lean model -/

/-- `2^-1018 ≤ |x| < 2^-32`, by the word. -/
def tnDom (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 0x0050000000000000#64).toNat <
    (0x3da0000000000000#64).toNat

instance (x : Binary64) : Decidable (tnDom x) := by unfold tnDom; infer_instance

/-- `K·2^52` for `|x|` in the binade of `2^-K`. -/
def tnD (x : Binary64) : BitVec 64 :=
  0x3ff0000000000000#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7ff0000000000000#64)

/-- `X = x·2^K`. -/
def tnX (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + tnD x).toNat

/-- `y·2^-K`. -/
def tnS (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - tnD x).toNat

/-- `h` and `l`. -/
def tnHL (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  (tnX x * d64 wIPh, fmaN nf (tnX x) (d64 wIPl) (fmsN nf (tnX x) (d64 wIPh) (tnX x * d64 wIPh)))

/-- `2^-62`, the margin of Ziv's test. -/
def tnE : Nat := 0x3c10000000000000

/-- Ziv's test. -/
def tnCr (nf : Bool) (x slow : Binary64) : Binary64 :=
  let r := tnHL nf x
  let lb := r.1 + (r.2 - r.1 * d64 tnE)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 + r.1 * d64 tnE)))).toNat then slow
  else tnS x lb

/-- `53·2^52 + δ·2^53` for `δ = 2^-9`: the width of the neighbour test. -/
def tnW : BitVec 64 := 0x0350100000000000#64

/-- The neighbour test on `h` and `l`. -/
def tnInR (h l x : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  if nbrOKS (h + (l - nbrHalf tnW h)) (h + (l + nbrHalf tnW h)) then
    (tnS x (h + (l - nbrHalf tnW h)), tnS x (h + (l + nbrHalf tnW h))) else slow

/-- The neighbour test. -/
def tnIn (nf : Bool) (x : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  tnInR (tnHL nf x).1 (tnHL nf x).2 x slow

/-- `tnCr` in front of `acc`, on the word. -/
def tnAccF (nf : Bool) (acc : BitVec 64 → Binary64) (w : BitVec 64) : Binary64 :=
  if tnDom (ExecFloat.Binary.ofNatBits w.toNat) then tnCr nf (ExecFloat.Binary.ofNatBits w.toNat) (acc w)
  else acc w

/-- `tnIn` in front of `slow`. -/
def tnSlowF (nf : Bool) (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if tnDom x then tnIn nf x (slow x) else slow x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `tnDom`, on `[x, …]`. -/
def tnDomIR : Exp (.f64 :: Γ) .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0050000000000000#64))
    (.word 0x3da0000000000000#64)

/-- `[l, h, X, K, x, …]` from `[x, …]`. -/
def tnHLIR (nf : Bool) {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: Γ) τ :=
  .let_ "K" (.note (.rem "2^-1018 <= |x| < 2^-32: x/pi. X = x*2^K in [1, 2), h + l = X/pi.")
      <| .isub (.word 0x3ff0000000000000#64) (.and (.bits64 (v# 0)) (.word 0x7ff0000000000000#64)))
  (.let_ "X" (.ofBits64 (.iadd (.bits64 (v# 1)) (v# 0)))
  (.let_ "h" (.mul64 (v# 0) (.f64 wIPh))
  (.let_ "l" (fmaNIR nf (v# 1) (.f64 wIPl) (fmsNIR nf (v# 1) (.f64 wIPh) (v# 0)))
    body)))

/-- `tnCr`, `slow` on `[ub, lb, E, l, h, X, K, x, …]`. -/
def tnCrIR (nf : Bool) (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: Γ) .f64 :=
  tnHLIR nf
    (.let_ "E" (.note (.rem "Ziv's test, margin 2^-62; then 2^-K by the word, exact.") (.mul64 (v# 1) (.f64 tnE)))
    (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.expect (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0)))) false) slow
      (.ofBits64 (.isub (.bits64 (v# 1)) (v# 6)))))))

/-- `nbrOKS lo hi`, on `[hi, lo, …]`. -/
def tnOKIR : Exp (.f64 :: .f64 :: Γ) .bool :=
  .eq (.or (.and (.iadd (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64)) (.word 0xfffffffffffffffd#64))
    (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64)

/-- `tnIn`, `slow` on `[hi, lo, w, l, h, X, K, x, …]`. -/
def tnInIR (nf : Bool)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  tnHLIR nf
    (.let_ "w" (.note (.rem "The ends h + (l -+ w) if they are neighbours; then 2^-K by the word, exact.")
        (nbrHalfIR tnW (v# 1)))
    (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "hi" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.expect tnOKIR true)
      (.tcons (.ofBits64 (.isub (.bits64 (v# 1)) (v# 6)))
        (.tcons (.ofBits64 (.isub (.bits64 (v# 0)) (v# 6))) .tnil)) slow))))

/-- `tnSlowF`. -/
def tnSlowIR (nf : Bool) (S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) (e : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .let_ "x" e (.ite (.expect tnDomIR true) (tnInIR nf (S (v# 7))) (S (v# 0)))

end

/-- `tnAccF`, on `[w, …]`. -/
def tnAccIR (nf : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .let_ "x" (.ofBits64 (v# 0))
  (.ite (.expect tnDomIR true) (tnCrIR nf (.let_ "ux" (v# 8) (acc _))) (.let_ "ux" (v# 1) (acc _)))

/-! ## Evaluation -/

section
variable {Γ : List Ty}

private theorem tnHLIR_eval (nf : Bool) {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) τ)
    (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (tnHLIR nf body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (tnHL nf x).2 (.cons (tnHL nf x).1 (.cons (tnX x) (.cons (tnD x) (.cons x ρ))))) := by
  simp only [tnHLIR, Exp.evalP, Env.get, fmaNIR_eval, fmsNIR_eval]
  rfl

private theorem tnCrIR_eval (nf : Bool)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64}
    (pool : Nat → Binary32) {x z : Binary64} {ρ : Env Γ}
    (h : ∀ a b c d e f k, slow.evalP pool (.cons a (.cons b (.cons c (.cons d (.cons e
      (.cons f (.cons k (.cons x ρ)))))))) = z) :
    (tnCrIR nf slow).evalP pool (.cons x ρ) = tnCr nf x z := by
  unfold tnCrIR tnCr
  rw [tnHLIR_eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h]
  rfl

private theorem tnOKIR_eval (pool : Nat → Binary32) (hi lo : Binary64) (ρ : Env Γ) :
    tnOKIR.evalP pool (.cons hi (.cons lo ρ)) = decide (nbrOKS lo hi) := by
  simp only [tnOKIR, Exp.evalP, Env.get, nbrOKS]

private theorem tnInIR_eval (nf : Bool)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64])}
    {x : Binary64} {z : Binary64 × Binary64} {ρ : Env Γ}
    (h : ∀ a b c d e f k, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons c (.cons d
      (.cons e (.cons f (.cons k (.cons x ρ)))))))) = (z.1, z.2, ())) :
    (tnInIR nf slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((tnIn nf x z).1, (tnIn nf x z).2, ()) := by
  have hw : ∀ a : Binary64, ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&&
      0x7ff0000000000000#64) - tnW).toNat = nbrHalf tnW a := fun _ => rfl
  have hS : ∀ y : Binary64, ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) -
      tnD x).toNat = tnS x y := fun _ => rfl
  unfold tnInIR tnIn
  rw [tnHLIR_eval]
  generalize (tnHL nf x).1 = a
  generalize (tnHL nf x).2 = b
  simp only [nbrHalfIR, Exp.evalP, Env.get, tnOKIR_eval, decide_eq_true_eq, h, hw, hS]
  unfold tnInR
  generalize a + (b - nbrHalf tnW a) = lo
  generalize a + (b + nbrHalf tnW a) = hi
  by_cases hc : nbrOKS lo hi
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

end

theorem tnAccIR_ir (nf : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (h : ArcAccIR acc accF) : ArcAccIR (tnAccIR nf acc) (tnAccF nf accF) := by
  intro Γ ρ w
  unfold tnAccIR tnAccF
  rw [a64let_eval]
  change (Exp.ite _ _ _ : Exp (.f64 :: .u64 :: Γ) .f64).evalP _ (.cons (ExecFloat.Binary.ofNatBits w.toNat) _) = _
  by_cases hd : tnDom (ExecFloat.Binary.ofNatBits w.toNat)
  · rw [ite_eq_left hd]
    refine (a64ite_T _ (by exact decide_eq_true hd)).trans ?_
    exact tnCrIR_eval nf _ fun a b c d e f k => h _ _ _
  · rw [ite_eq_right hd]
    refine (a64ite_F _ (by exact decide_eq_false hd)).trans ?_
    exact h _ _ _

theorem rest64_tn (nf : Bool) {S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])}
    {s : Binary64 → Binary64 × Binary64} (h : Rest64 S s) : Rest64 (tnSlowIR nf S) (tnSlowF nf s) := by
  intro Γ e ρ x hx
  unfold tnSlowIR tnSlowF
  rw [a64let_eval, hx]
  by_cases hd : tnDom x
  · rw [ite_eq_left hd]
    refine (a64ite_T _ (by exact decide_eq_true hd)).trans ?_
    exact tnInIR_eval nf fun a b c d e f k => h _ _ _ rfl
  · rw [ite_eq_right hd]
    refine (a64ite_F _ (by exact decide_eq_false hd)).trans ?_
    exact h _ _ _ rfl

end Mathri.Atanpi
