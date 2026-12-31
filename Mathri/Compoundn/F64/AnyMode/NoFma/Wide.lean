/-
`compoundn` without FMA in the caller's mode: the kernel of `Mathri.Compoundn.F64.AnyMode`, but where its
`th` is past `±1100` the result is sure to overflow or underflow, and is made at once, for `|n| > 2^53` too,
whose conversion to `y` is not exact: those results are the only ones decided. Outside the kernel's guard,
where `|x| < 2^-50` and `|n·x| < 2^-57` the result is next to `1`, and where `x ≥ 2^898` and `|n| ≥ 2` it
overflows or underflows. So inputs uniform in their logarithm do not fall back to the guarded program.
`nfIR false` is the faithful program, `nfIR true` the correctly rounded one (`nf_alt`, `nf_dir`).
-/
module

public import Mathri.Compoundn.F64.AnyMode.Fn
public import Mathri.Pow.F64.AnyMode.NoFma.Wide
public import Mathri.Compoundn.F64.AnyMode.Inst
import Mathri.Pow.F64.Far
import Mathri.Pow.F64.CR.DdData
import Mathri.F64.Mode
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.AnyMode.NoFma (nanIR finT outT endIR sureIR sureP wMag wSgn wOneW endV sureV SureW sg
  wHuge wMin sure_th sure_round sure_close next_round sureIR_evalM)
open Mathri.Compoundn.F64 (cnG)
open Mathri.Pow.F64.Fs (w1)

set_option exponentiation.threshold 2200

/-! ## The program -/

/-- `2^53` and `2^54`: `n + 2^53` past `2^54` is `|n| > 2^53`. -/
def w53 : BitVec 64 := 0x20000000000000#64
def w54 : BitVec 64 := 0x40000000000000#64

/-- If `|n| ≥ 34`, `x ≥ 2^32` already puts `(1+x)^n` beyond the binary64 range,
since `32·34 = 1088`. For smaller `|n|` keep the original cutoff `2^898`. -/
def cutIR : Exp [.u64, .f64] .u64 :=
  .ite (.ult (.word 66#64) (.iadd (v# 0) (.word 33#64)))
    (.word 0x41f0000000000000#64) (.word 0x7810000000000000#64)

/-- The kernel needs `2^-50 ≤ |x| < cutoff`, `x > -1`, `n ≠ 0`. -/
def cnGd : Exp [.u64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word wMag)) (.word 0x3cd0000000000000#64))
      (.isub cutIR (.word 0x3cd0000000000000#64))) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 1)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- The ending and the sure results, on `[l, h, tl, th, n, x]`. -/
def tailIR (cr : Bool) : Exp [.f64, .f64, .f64, .f64, .u64, .f64] .f64 :=
  .let_ "v" (endIR cr)
    (.note (.rem "|th| >= 1100: (1 + x)^n is past every binary64, or below every subnormal. An |n| > 2^53,
      which y =") <|
      .note (.rem "(double)n does not hold exactly, is decided only so.") <|
      .let_ "big" (.ite (.ult (.word w54) (.iadd (v# 5) (.word w53))) (.word 1#64) (.word 0#64))
      (.let_ "sure" (.ite (sureIR (v# 5)) (.word 1#64) (.word 0#64))
        (.ite (.expect (.ult (.word 0#64) (.or (v# 1) (v# 0))) false)
          (.ite (.ult (.word 0#64) (v# 0)) (sureP cr (v# 6)) nanIR)
          (v# 2))))

/-- The kernel of `compoundn`, under `cnGd`. -/
def kernIR (cr : Bool) : Exp [.u64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (cnRedIR false T0 E256 finT outT) (tailIR cr)

/-- `|x| < 2^-50`, `|n·x| < 2^-57`, `x ≠ 0`, `n ≠ 0`. A larger `x` is not multiplied: `n·x` could
overflow, and raise the flag. -/
def tinyC : Exp [.u64, .f64] .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.and (.bits64 (v# 1)) (.word wMag)) (.word 0x3cd0000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 (.mul64 (.ite (.ult (.and (.bits64 (v# 1)) (.word wMag))
        (.word 0x3cd0000000000000#64)) (v# 1) (.f64 0)) (.cvt64 (v# 0)))) (.word wMag))
      (.word 0x3c60000000000000#64)) (.word 0#64) (.word 1#64)))
    (.ite (.eq (.and (.bits64 (v# 1)) (.word wMag)) (.word 0#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- `cutoff ≤ x < ∞` and `|n| ≥ 2`. -/
def hugeC : Exp [.u64, .f64] .bool :=
  .eq (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) cutIR) (.isub (.word 0x7ff0000000000000#64) cutIR))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.word 2#64) (.iadd (v# 0) (.word 1#64))) (.word 0#64) (.word 1#64))) (.word 0#64)

/-- `1`, or `1 ± 2^-1022` in the mode, by the side of `n·x`. -/
def nextIR (cr : Bool) : Exp [.u64, .f64] .f64 :=
  match cr with
  | true => .add64 (.f64 0x3ff0000000000000)
      (.ite (.eq (.ite (.ult (.bits64 (v# 1)) (.word wSgn)) (.word 1#64) (.word 0#64))
          (.ite (.ult (v# 0) (.word wSgn)) (.word 1#64) (.word 0#64)))
        (.f64 0x0010000000000000) (.f64 0x8010000000000000))
  | false => .f64 0x3ff0000000000000

/-- An overflow or underflow, by the sign of `n`. -/
def farIR (cr : Bool) : Exp [.u64, .f64] .f64 :=
  match cr with
  | true => .let_ "big" (.ite (.ult (v# 0) (.word wSgn)) (.word 0x7fe0000000000000#64)
      (.word 0x0010000000000000#64)) (.mul64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0)))
  | false => .ite (.ult (v# 0) (.word wSgn)) (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 0)

/-- Outside the kernel's guard. -/
def outIR (cr : Bool) : Exp [.u64, .f64] .f64 :=
  .note (.rem "n*x tiny: (1 + x)^n is next to 1. A huge x: it overflows or underflows.") <|
  .ite tinyC (nextIR cr) (.ite hugeC (farIR cr) nanIR)

/-- The kernel under its guard, `outIR` elsewhere. -/
def nfIR (cr : Bool) : Exp [.u64, .f64] .f64 := .ite cnGd (kernIR cr) (outIR cr)

/-! ## The guard -/

/-- What `x` satisfies under `cnGd`. -/
structure XOK (x : Binary64) : Prop where
  mag : ((word64 x &&& wMag) - 0x3cd0000000000000#64).toNat < (0x3b40000000000000#64).toNat
  lt : (word64 x).toNat < (0xbff0000000000000#64).toNat

theorem gd_spec {m : Mode} {pool : Nat → Binary32} {x : Binary64} {n : BitVec 64}
    (h : cnGd.evalM m pool (.cons n (.cons x .nil)) = true) : XOK x ∧ n ≠ 0#64 := by
  let c := cutIR.evalM m pool (.cons n (.cons x .nil))
  have hc : (c - 0x3cd0000000000000#64).toNat ≤ (0x3b40000000000000#64).toNat := by
    simp only [c, cutIR, Exp.evalM, Env.get, decide_eq_true_eq]
    split <;> decide
  let a := ((word64 x &&& wMag) - 0x3cd0000000000000#64).toNat
  simp only [cnGd, Exp.evalM, Env.get, decide_eq_true_eq] at h
  change ((if a < (c - 0x3cd0000000000000#64).toNat then 0#64 else 1#64) |||
      (if (word64 x).toNat < (0xbff0000000000000#64).toNat then 0#64 else 1#64) |||
      (if n = 0#64 then 1#64 else 0#64)) = 0#64 at h
  by_cases ha : a < (c - 0x3cd0000000000000#64).toNat <;>
    by_cases b : (word64 x).toNat < (0xbff0000000000000#64).toNat <;> by_cases hn : n = 0#64 <;>
    simp only [ha, b, hn, ite_true, ite_false, BitVec.or_zero, BitVec.zero_or, BitVec.or_self] at h
  all_goals first | exact ⟨⟨lt_of_lt_of_le ha hc, b⟩, hn⟩ | exact absurd h (by decide)

/-- The guard of the fast path, on `x` and an exponent up to `2^53`. -/
theorem dom_of {x : Binary64} {k : BitVec 64} (G : XOK x)
    (hk : (k + w53).toNat < (0x40000000000001#64).toNat) (k0 : k ≠ 0#64) : cnDom x k = true := by
  have a := G.mag
  have b := G.lt
  unfold cnDom cnG
  unfold w53 at hk
  unfold wMag at a
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [a, b, hk, k0, ite_true, ite_false, BitVec.or_self]

/-- What the kernel is given. -/
theorem x_in (md : Mode) {x : Binary64} (G : XOK x) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧
      InLm (Real.logb 2 (1 + val x)) (rC md false T0 x) (s0M md T0 (xM md x)) (llC md false T0 x) := by
  obtain ⟨fx, x1, x0, -, -, -, -, -, H⟩ := compoundn_red md false (dom_of (k := 1#64) G (by decide) (by decide))
  exact ⟨fx, x1, x0, H⟩

/-! ## The kernel -/

private theorem tail_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (l h tl th : Binary64)
    (n : BitVec 64) (x : Binary64) :
    (tailIR cr).evalM m pool (.cons l (.cons h (.cons tl (.cons th (.cons (t := .u64) n
        (.cons (t := .f64) x .nil)))))) =
      if w54.toNat < (n + w53).toNat ∨ SureW th then
        if SureW th then sureV cr m th else nanD
      else endV cr m h l tl := by
  have E : ∀ {Γ : List Ty} (h l tl : Binary64) (ρ : Env Γ),
      (endIR cr).evalM m pool (.cons (t := .f64) l (.cons (t := .f64) h (.cons (t := .f64) tl ρ))) =
        endV cr m h l tl := by
    intro Γ h l tl ρ
    cases cr
    · exact Mathri.F64.fixDDIR_evalM m pool h l _
    · exact zivVIR_evalM m false pool h l tl _
  have S : ∀ {Γ : List Ty} (t : Exp Γ .f64) (ρ : Env Γ),
      (sureP cr t).evalM m pool ρ = sureV cr m (t.evalM m pool ρ) := by
    intro Γ t ρ
    have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t.evalM m pool ρ))).toNat =
        ExecFloat.Binary.toNatBits (t.evalM m pool ρ) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    cases cr
    · simp only [Mathri.Pow.F64.AnyMode.NoFma.sureP, sureV, Exp.evalM, Bool.false_eq_true, ite_false]
      simp only [wSgn, w, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
      unfold d64
      split_ifs <;> rfl
    · simp only [Mathri.Pow.F64.AnyMode.NoFma.sureP, sureV, Mathri.Pow.F64.AnyMode.NoFma.bigIR, Exp.evalM,
        Env.get, ite_true]
      simp only [wSgn, w, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
      split_ifs <;> rfl
  have cold : ∀ (p q : Prop) [Decidable p] [Decidable q], ((0#64).toNat <
      ((if p then 1#64 else 0#64) ||| (if q then 1#64 else 0#64)).toNat) ↔ (p ∨ q) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have pos : ∀ (q : Prop) [Decidable q], (0#64).toNat < (if q then 1#64 else 0#64).toNat ↔ q := by
    intro q _
    by_cases hq : q <;> simp [hq]
  simp only [tailIR, Exp.evalM, Env.get]
  simp only [E, S, sureIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq, cold, pos]
  by_cases c : w54.toNat < (n + w53).toNat ∨ SureW th
  swap
  · rw [ite_eq_right c, ite_eq_right c]
  rw [ite_eq_left c, ite_eq_left c]
  rfl

/-- The kernel's `th`. -/
noncomputable def thC (m : Mode) (x : Binary64) (n : BitVec 64) : Binary64 :=
  kTh m (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))

private theorem kern_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    (kernIR cr).evalM m pool (.cons n (.cons x .nil)) =
      if kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
          (llC m false T0 x)) then
        if w54.toNat < (n + w53).toNat then nanD else
          endV cr m
            (kH E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x))
            (kL E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x))
            (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x))
      else if SureW (thC m x n) then sureV cr m (thC m x n)
      else if w54.toNat < (n + w53).toNat then nanD
      else endV cr m nanD (d64 0) (d64 0) := by
  have s0' : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have R := cnRedIR_evalM false T0 E256 m pool finT outT (fun h l tl => (d64 0, tl, h, l, ()))
    (fun th _ => (th, d64 0, nanD, d64 0, ())) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x n
  simp only [kernIR, Exp.evalM]
  rw [R]
  by_cases hr : kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
      (llC m false T0 x))
  · rw [ite_eq_left (show kRange (kTh m (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))) _ from hr),
      ite_eq_left hr]
    refine (tail_evalM cr m pool _ _ _ (d64 0) n x).trans ?_
    simp only [s0', or_false, ite_false]
  rw [ite_eq_right (show ¬ kRange (kTh m (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))) _ from hr),
    ite_eq_right hr]
  refine (tail_evalM cr m pool (d64 0) nanD (d64 0) (thC m x n) n x).trans ?_
  by_cases hs : SureW (thC m x n)
  · rw [ite_eq_left (.inr hs), ite_eq_left hs, ite_eq_left hs]
  rw [ite_eq_right hs]
  simp only [hs, or_false, ite_false]

private theorem endNaN (cr : Bool) (m : Mode) :
    ExecFloat.Binary.isNaN (endV cr m nanD (d64 0) (d64 0)) = true := by
  cases cr <;> cases m <;> decide +kernel

/-- **In the kernel's range**, `|n| ≤ 2^53`: `h + l` stands for `(1 + x)^n`. -/
theorem kern_ok (m : Mode) {x : Binary64} {n : BitVec 64} (G : XOK x) (n0 : n ≠ 0#64)
    (b : ¬ w54.toNat < (n + w53).toNat)
    (hr : kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
      (llC m false T0 x))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = (1 + val x) ^ n.toInt ∧ KerOK false X
      (kH E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x))
      (kL E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x))
      (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x)) := by
  obtain ⟨-, x1, -, -⟩ := x_in m G
  have p : 0 < 1 + val x := by linarith only [x1]
  have d : cnDom x n = true := by
    refine dom_of G ?_ n0
    unfold w54 at b
    rw [show (0x40000000000000#64).toNat = 2 ^ 54 from rfl] at b
    rw [show (0x40000000000001#64).toNat = 2 ^ 54 + 1 from rfl]; omega
  obtain ⟨-, -, -, -, fy, vy, y1, y2, H'⟩ := compoundn_red m false d
  have e : (2 : ℝ) ^ (val (cvt64M m n) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
    rw [vy, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p,
      Real.rpow_intCast]
  exact ⟨_, e, ker_spec m false H' fy y1 y2
    (X := val (cvt64M m n) * Real.logb 2 (1 + val x)) (by rw [sub_self, abs_zero]; positivity) hr⟩

/-- **A sure overflow or underflow**: `(1 + x)^n` is `2^X` past the range, on the side of `th`. -/
theorem sure_ok (m : Mode) {x : Binary64} {n : BitVec 64} (G : XOK x) (n0 : n ≠ 0#64)
    (hs : SureW (thC m x n)) :
    ∃ X : ℝ, (ExecFloat.Binary.toNatBits (thC m x n) < 2 ^ 63 → 1076 ≤ X) ∧
      (¬ ExecFloat.Binary.toNatBits (thC m x n) < 2 ^ 63 → X ≤ -1076) ∧ (1 + val x) ^ n.toInt = (2 : ℝ) ^ X := by
  obtain ⟨-, x1, -, H⟩ := x_in m G
  have p : 0 < 1 + val x := by linarith only [x1]
  have eX : ∀ t : ℝ, (2 : ℝ) ^ (t * Real.logb 2 (1 + val x)) = (1 + val x) ^ t := fun t => by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p]
  have eZ : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
    rw [eX, Real.rpow_intCast]
  obtain ⟨fy, vy⟩ := cvt64M_spec m n
  have nz : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have h1 := n.toInt_lt
    have h2 := n.le_toInt
    have : |n.toInt| ≤ 2 ^ 63 := abs_le.2 ⟨by omega, by omega⟩
    rw [← Int.cast_abs]; exact_mod_cast this
  have n1 : 1 ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => n0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have ye : |val (cvt64M m n) - n.toInt| ≤ |(n.toInt : ℝ)| / 2 ^ 50 := by
    rw [vy]
    have e := roundAtM_err m (n.toInt : ℝ)
    rw [u, η] at e
    refine e.trans ?_
    have t : (2 : ℝ) * (1 / 2 ^ 1075) ≤ 1 / 2 ^ 60 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    linarith only [t, n1]
  have y2 : |val (cvt64M m n)| ≤ 2 ^ 64 := by
    have t := abs_sub_abs_le_abs_sub (val (cvt64M m n)) (n.toInt : ℝ)
    linarith only [t, ye, nz]
  obtain ⟨up, lo⟩ := sure_th m H fy y2 hs
  set L := Real.logb 2 (1 + val x) with hL
  have P : |val (cvt64M m n) * L - n.toInt * L| ≤ |val (cvt64M m n) * L| / 2 ^ 40 := by
    rw [← sub_mul, abs_mul, abs_mul, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have t := abs_sub_abs_le_abs_sub (n.toInt : ℝ) (val (cvt64M m n))
    rw [abs_sub_comm (n.toInt : ℝ)] at t
    linarith only [t, ye, n1]
  obtain ⟨q1, q2⟩ := abs_le.1 P
  refine ⟨n.toInt * L, ?_, ?_, ?_⟩
  · intro h
    have a := up h
    rw [abs_of_nonneg (le_trans (by norm_num) a)] at q2
    linarith only [a, q2]
  · intro h
    have a := lo h
    rw [abs_of_nonpos (a.trans (by norm_num))] at q1
    linarith only [a, q1]
  · rw [hL, eZ]

/-- Under `cnGd`: a sure result, or the ending of the kernel's `h + l`. -/
private theorem kern_cases (cr : Bool) (m : Mode) (pool : Nat → Binary32) {x : Binary64} {n : BitVec 64}
    (G : XOK x) (n0 : n ≠ 0#64)
    (h : ExecFloat.Binary.isNaN ((kernIR cr).evalM m pool (.cons n (.cons x .nil))) = false) :
    (∃ (th : Binary64) (X : ℝ), (ExecFloat.Binary.toNatBits th < 2 ^ 63 → 1076 ≤ X) ∧
        (¬ ExecFloat.Binary.toNatBits th < 2 ^ 63 → X ≤ -1076) ∧ (1 + val x) ^ n.toInt = (2 : ℝ) ^ X ∧
        (kernIR cr).evalM m pool (.cons n (.cons x .nil)) = sureV cr m th) ∨
      ∃ (X : ℝ) (h l tl : Binary64), (2 : ℝ) ^ X = (1 + val x) ^ n.toInt ∧ KerOK false X h l tl ∧
        (kernIR cr).evalM m pool (.cons n (.cons x .nil)) = endV cr m h l tl := by
  have nn : ExecFloat.Binary.isNaN (nanD) = true := by decide +kernel
  rw [kern_evalM] at h ⊢
  by_cases hr : kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
      (llC m false T0 x))
  · rw [ite_eq_left hr] at h ⊢
    by_cases b : w54.toNat < (n + w53).toNat
    · rw [ite_eq_left b, nn] at h; exact absurd h (by simp)
    rw [ite_eq_right b]
    obtain ⟨X, e, K⟩ := kern_ok m G n0 b hr
    exact .inr ⟨_, _, _, _, e, K, rfl⟩
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (thC m x n)
  swap
  · rw [ite_eq_right hs] at h
    split_ifs at h
    · rw [nn] at h; exact absurd h (by simp)
    · rw [endNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hs]
  obtain ⟨X, u, l, e⟩ := sure_ok m G n0 hs
  exact .inl ⟨thC m x n, X, u, l, e, rfl⟩

/-! ## Outside the guard -/

/-- A sure overflow (`up`) or underflow. -/
def farV (cr : Bool) (m : Mode) (up : Bool) : Binary64 :=
  if cr then ExecFloat.Binary.mul (d64 (if up then wHuge false else wMin false))
    (d64 (if up then wHuge false else wMin false)) m
  else d64 (if up then 0x7ff0000000000000 else 0)

private theorem farIR_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    (farIR cr).evalM m pool (.cons n (.cons x .nil)) = farV cr m (decide (n.toNat < 2 ^ 63)) := by
  cases cr <;> simp only [farIR, farV, Exp.evalM, Env.get, wSgn, Bool.false_eq_true, ite_false, ite_true,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] <;> split_ifs <;> rfl

/-- The side of `n·x`: above `1` when `true`. -/
def upC (x : Binary64) (n : BitVec 64) : Bool := decide ((word64 x).toNat < 2 ^ 63 ↔ n.toNat < 2 ^ 63)

private theorem nextIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    (nextIR true).evalM m pool (.cons n (.cons x .nil)) =
      ExecFloat.Binary.add (d64 0x3ff0000000000000) (d64 (wMin (!upC x n))) m := by
  have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [nextIR, upC, Exp.evalM, Env.get, decide_eq_true_eq, e, wSgn,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases c : ((word64 x).toNat < 2 ^ 63 ↔ n.toNat < 2 ^ 63)
  · simp only [c, ite_true]; rfl
  · simp only [c, ite_false]; rfl

/-- What `tinyC` gives. -/
theorem tiny_spec (m : Mode) (pool : Nat → Binary32) {x : Binary64} {n : BitVec 64}
    (h : tinyC.evalM m pool (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧ -1 < val x ∧
      (upC x n = true → 1 < (1 + val x) ^ n.toInt ∧ (1 + val x) ^ n.toInt < 1 + 1 / 2 ^ 55) ∧
      (upC x n = false → 1 - 1 / 2 ^ 55 < (1 + val x) ^ n.toInt ∧ (1 + val x) ^ n.toInt < 1) ∧
      (∃ X : ℝ, |X| < 1 / 2 ^ 56 ∧ (1 + val x) ^ n.toInt = (2 : ℝ) ^ X) := by
  simp only [tinyC, Exp.evalM, Env.get, decide_eq_true_eq] at h
  set q : Binary64 := if (word64 x &&& wMag).toNat < (0x3cd0000000000000#64).toNat then x else d64 0 with hq
  set p : Binary64 := ExecFloat.Binary.mul q (cvt64M m n) m with hp
  have h' : (word64 x &&& wMag).toNat < (0x3cd0000000000000#64).toNat ∧
      (word64 p &&& wMag).toNat < (0x3c60000000000000#64).toNat ∧ word64 x &&& wMag ≠ 0#64 ∧ n ≠ 0#64 := by
    change ((((if (word64 x &&& wMag).toNat < (0x3cd0000000000000#64).toNat then 0#64 else 1#64) |||
        (if (word64 p &&& wMag).toNat < (0x3c60000000000000#64).toNat then 0#64 else 1#64)) |||
        (if word64 x &&& wMag = 0#64 then 1#64 else 0#64)) ||| (if n = 0#64 then 1#64 else 0#64)) = 0#64 at h
    by_cases a : (word64 x &&& wMag).toNat < (0x3cd0000000000000#64).toNat <;>
      by_cases b : (word64 p &&& wMag).toNat < (0x3c60000000000000#64).toNat <;>
      by_cases c : word64 x &&& wMag = 0#64 <;> by_cases d : n = 0#64 <;>
      simp only [a, b, c, d, ite_true, ite_false, BitVec.or_zero, BitVec.zero_or, BitVec.or_self] at h
    all_goals first | exact ⟨a, b, c, d⟩ | exact absurd h (by decide)
  obtain ⟨a, b, c, n0⟩ := h'
  have qx : q = x := by rw [hq, ite_eq_left a]
  rw [qx] at hp
  have wx : (word64 x &&& wMag).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [word64, wMag, word64_abs_toNat]
  have wp : (word64 p &&& wMag).toNat = ExecFloat.Binary.toNatBits p % 2 ^ 63 := by
    rw [word64, wMag, word64_abs_toNat]
  rw [wx, show (0x3cd0000000000000#64).toNat = 0x3cd0000000000000 from rfl] at a
  rw [wp, show (0x3c60000000000000#64).toNat = 0x3c60000000000000 from rfl] at b
  have c' : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun e => c (by
    apply BitVec.eq_of_toNat_eq; rw [wx, e]; rfl)
  have fx : Fin64 x := fin_of_magword (by omega)
  have fp : Fin64 p := fin_of_magword (by omega)
  have x50 : |val x| < 1 / 2 ^ 50 := by
    have w := word_cmp fx (c := 0x3cd0000000000000) (by norm_num)
    have e : wordAbs 0x3cd0000000000000 = 1 / 2 ^ 50 := by unfold wordAbs; norm_num
    rw [e] at w
    exact w.1 a
  have p57 : |val p| < 1 / 2 ^ 57 := by
    have w := word_cmp fp (c := 0x3c60000000000000) (by norm_num)
    have e : wordAbs 0x3c60000000000000 = 1 / 2 ^ 57 := by unfold wordAbs; norm_num
    rw [e] at w
    exact w.1 b
  have x0 : val x ≠ 0 := val_ne_zero_of_word fx c'
  have nz : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have h1 := n.toInt_lt
    have h2 := n.le_toInt
    have : |n.toInt| ≤ 2 ^ 63 := abs_le.2 ⟨by omega, by omega⟩
    rw [← Int.cast_abs]; exact_mod_cast this
  have n1 : 1 ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => n0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  obtain ⟨fy, vy⟩ := cvt64M_spec m n
  have ye : |val (cvt64M m n) - n.toInt| ≤ |(n.toInt : ℝ)| / 2 ^ 50 := by
    rw [vy]
    have e := roundAtM_err m (n.toInt : ℝ)
    rw [u, η] at e
    refine e.trans ?_
    have t : (2 : ℝ) * (1 / 2 ^ 1075) ≤ 1 / 2 ^ 60 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    linarith only [t, n1]
  set y := val (cvt64M m n) with hy
  have y2 : |y| ≤ 2 ^ 64 := by
    have t := abs_sub_abs_le_abs_sub y (n.toInt : ℝ)
    linarith only [t, ye, nz]
  have xy : |val x * y| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul x50.le y2 (abs_nonneg _) (by positivity)).trans ?_
    exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 50 * 2 ^ 64 ≤ 2 ^ 14) (by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨-, vp⟩ := mulM_spec m fx fy xy
  rw [← hp] at vp
  have pe : |val p - val x * y| ≤ 1 / 2 ^ 52 * |val x * y| + 1 / 2 ^ 1000 := by
    rw [vp]
    refine (roundAtM_err m (val x * y)).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [u]; norm_num
    · rw [η]; norm_num
  have xn : |val x * n.toInt| < 1 / 2 ^ 57 * (1 + 1 / 2 ^ 40) := by
    have t1 := abs_sub_abs_le_abs_sub (val x * y) (val p)
    rw [abs_sub_comm (val x * y)] at t1
    have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have xyb : |val x * y| ≤ 1 / 2 ^ 57 * (1 + 1 / 2 ^ 45) := by
      have := abs_nonneg (val x * y)
      linarith only [t1, pe, t', p57, this]
    have rel : |val x * n.toInt| ≤ |val x * y| * (1 + 1 / 2 ^ 45) := by
      rw [abs_mul, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have t2 := abs_sub_abs_le_abs_sub (n.toInt : ℝ) y
      rw [abs_sub_comm (n.toInt : ℝ)] at t2
      linarith only [t2, ye, n1]
    exact rel.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right xyb (by positivity)) (by norm_num))
  have x1 : -1 < val x := by
    have := (abs_lt.1 x50).1
    linarith only [this, show (1 : ℝ) / 2 ^ 50 ≤ 1 by norm_num]
  have p1 : 0 < 1 + val x := by linarith only [x1]
  set ℓ := Real.log (1 + val x) with hℓ
  have lx : |ℓ| ≤ |val x| * (1 + 1 / 2 ^ 45) := by
    have up := Real.log_le_sub_one_of_pos p1
    have lo := Real.one_sub_inv_le_log_of_pos p1
    have e : 1 - (1 + val x)⁻¹ = val x / (1 + val x) := by field_simp; ring
    rw [e, ← hℓ] at lo
    rw [← hℓ] at up
    have q : |val x / (1 + val x)| ≤ |val x| * (1 + 1 / 2 ^ 45) := by
      rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
      have := (abs_lt.1 x50).1
      have one : (1 : ℝ) ≤ (1 + 1 / 2 ^ 45) * (1 + val x) := by
        have : (1 : ℝ) ≤ (1 + 1 / 2 ^ 45) * (1 - 1 / 2 ^ 50) := by norm_num
        exact this.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.1 x50).1]) (by positivity))
      calc |val x| = |val x| * 1 := (mul_one _).symm
        _ ≤ |val x| * ((1 + 1 / 2 ^ 45) * (1 + val x)) := mul_le_mul_of_nonneg_left one (abs_nonneg _)
        _ = _ := by ring
    rw [abs_le]
    have a0 := abs_nonneg (val x)
    refine ⟨?_, ?_⟩
    · have := (abs_le.1 q).1
      linarith only [this, lo]
    · have := le_abs_self (val x)
      linarith only [this, up, a0]
  set t := (n.toInt : ℝ) * ℓ with ht
  have bt : |t| < 1 / 2 ^ 57 * (1 + 1 / 2 ^ 39) := by
    have : |t| ≤ |val x * n.toInt| * (1 + 1 / 2 ^ 45) := by
      rw [ht, abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left lx (abs_nonneg _)).trans (le_of_eq (by ring))
    refine this.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_right xn (by positivity)) (by norm_num))
  have eV : (1 + val x) ^ n.toInt = Real.exp t := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos p1, mul_comm]
  have t1 : |t| ≤ 1 := bt.le.trans (by norm_num)
  have near := Real.abs_exp_sub_one_le t1
  have strict : |Real.exp t - 1| < 1 / 2 ^ 55 :=
    near.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left bt two_pos) (by norm_num))
  obtain ⟨s1, s2⟩ := abs_lt.1 strict
  -- the side
  have sx := val_word_sign x fx
  have wx' : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have xs : ((word64 x).toNat < 2 ^ 63 → 0 < val x) ∧ (¬ (word64 x).toNat < 2 ^ 63 → val x < 0) := by
    rw [wx']
    exact ⟨fun h => lt_of_le_of_ne (sx.1 h) x0.symm, fun h => lt_of_le_of_ne (sx.2.1 (not_lt.1 h)) x0⟩
  have ns : (n.toNat < 2 ^ 63 → (0 : ℝ) < n.toInt) ∧ (¬ n.toNat < 2 ^ 63 → (n.toInt : ℝ) < 0) := by
    have nz' : n.toNat ≠ 0 := fun e => n0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hlt := n.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    constructor
    · intro h
      rw [ite_eq_left (by omega)]
      exact_mod_cast Nat.pos_of_ne_zero nz'
    · intro h
      rw [ite_eq_right (by omega)]
      have : (n.toNat : ℤ) - ((2 ^ 64 : ℕ) : ℤ) < 0 := by omega
      exact_mod_cast this
  have ls : (0 < val x → 0 < ℓ) ∧ (val x < 0 → ℓ < 0) :=
    ⟨fun h => Real.log_pos (by linarith only [h]), fun h => Real.log_neg p1 (by linarith only [h])⟩
  have l2 := Mathri.Real.log2_gt
  have L2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fx, x0, n0, x1, fun u => ?_, fun u => ?_, t / Real.log 2, ?_, ?_⟩
  · have c := of_decide_eq_true u
    have t0 : 0 < t := by
      by_cases k : (word64 x).toNat < 2 ^ 63
      · exact mul_pos (ns.1 (c.1 k)) (ls.1 (xs.1 k))
      · exact mul_pos_of_neg_of_neg (ns.2 fun h => k (c.2 h)) (ls.2 (xs.2 k))
    rw [eV]
    exact ⟨Real.one_lt_exp_iff.2 t0, by linarith only [s2]⟩
  · have c := of_decide_eq_false u
    have t0 : t < 0 := by
      by_cases k : (word64 x).toNat < 2 ^ 63
      · exact mul_neg_of_neg_of_pos (ns.2 fun h => c ⟨fun _ => h, fun _ => k⟩) (ls.1 (xs.1 k))
      · have m' : n.toNat < 2 ^ 63 := by
          by_contra h
          exact c ⟨fun h' => absurd h' k, fun h' => absurd h' h⟩
        exact mul_neg_of_pos_of_neg (ns.1 m') (ls.2 (xs.2 k))
    rw [eV]
    exact ⟨by linarith only [s1], Real.exp_lt_one_iff.2 t0⟩
  · rw [abs_div, abs_of_pos L2, div_lt_iff₀ L2]
    refine bt.trans_le (le_trans (by norm_num : (1 : ℝ) / 2 ^ 57 * (1 + 1 / 2 ^ 39) ≤ 1 / 2 ^ 56 * (1 / 2 +
      1 / 2 ^ 30)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith only [l2]
  · rw [eV, Real.rpow_def_of_pos two_pos]
    congr 1
    field_simp

/-- What `hugeC` gives. -/
theorem huge_spec (m : Mode) (pool : Nat → Binary32) {x : Binary64} {n : BitVec 64}
    (h : hugeC.evalM m pool (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧ -1 < val x ∧
      ∃ X : ℝ, (1 + val x) ^ n.toInt = (2 : ℝ) ^ X ∧ (n.toNat < 2 ^ 63 → 1076 ≤ X) ∧
        (¬ n.toNat < 2 ^ 63 → X ≤ -1076) := by
  let c := cutIR.evalM m pool (.cons n (.cons x .nil))
  have h' : (word64 x - c).toNat < (0x7ff0000000000000#64 - c).toNat ∧
      (2#64).toNat < (n + 1#64).toNat := by
    simp only [hugeC, Exp.evalM, Env.get, decide_eq_true_eq] at h
    change ((if (word64 x - c).toNat < (0x7ff0000000000000#64 - c).toNat then 0#64 else 1#64) |||
        (if (2#64).toNat < (n + 1#64).toNat then 0#64 else 1#64)) = 0#64 at h
    by_cases a : (word64 x - c).toNat < (0x7ff0000000000000#64 - c).toNat <;>
      by_cases b : (2#64).toNat < (n + 1#64).toNat <;>
      simp only [a, b, ite_true, ite_false, BitVec.or_zero, BitVec.zero_or, BitVec.or_self] at h
    all_goals first | exact ⟨a, b⟩ | exact absurd h (by decide)
  obtain ⟨a, b⟩ := h'
  have cuts : (c.toNat = 0x41f0000000000000 ∧ (66#64).toNat < (n + 33#64).toNat) ∨
      c.toNat = 0x7810000000000000 := by
    simp only [c, cutIR, Exp.evalM, Env.get, decide_eq_true_eq]
    split
    · exact .inl ⟨rfl, by assumption⟩
    · exact .inr rfl
  have wx : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have lt := toNatBits_lt64 x
  rw [BitVec.toNat_sub, wx, BitVec.toNat_sub, show (0x7ff0000000000000#64).toNat =
    0x7ff0000000000000 from rfl] at a
  have r : c.toNat ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by omega
  have mag : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have fx : Fin64 x := fin_of_magword (by omega)
  have big : wordAbs c.toNat ≤ val x := by
    have w := word_cmp fx (c := c.toNat) (by omega)
    rw [mag] at w
    rw [← abs_of_nonneg ((val_word_sign x fx).1 (by omega))]
    rcases Nat.lt_or_eq_of_le r.1 with h | h
    · exact (w.2.2 h).le
    · exact (w.2.1 h.symm).ge
  have hlt := n.isLt
  rw [BitVec.toNat_add, show (2#64).toNat = 2 from rfl, show (1#64).toNat = 1 from rfl] at b
  have hn : n ≠ 0#64 := by rintro rfl; norm_num at b
  have bounds : ∃ k j : ℕ, (2 : ℝ) ^ k ≤ val x ∧ 1076 ≤ (j : ℝ) * k ∧
      (n.toNat < 2 ^ 63 → (j : ℤ) ≤ n.toInt) ∧ (¬ n.toNat < 2 ^ 63 → n.toInt ≤ -(j : ℤ)) := by
    rw [BitVec.toInt_eq_toNat_cond]
    rcases cuts with ⟨h, ht⟩ | h
    · rw [h, show wordAbs 0x41f0000000000000 = 2 ^ 32 by unfold wordAbs; norm_num] at big
      rw [BitVec.toNat_add, show (66#64).toNat = 66 from rfl, show (33#64).toNat = 33 from rfl] at ht
      exact ⟨32, 34, big, by norm_num, by omega, by omega⟩
    · rw [h, show wordAbs 0x7810000000000000 = 2 ^ 898 by unfold wordAbs; norm_num] at big
      exact ⟨898, 2, big, by norm_num, by omega, by omega⟩
  obtain ⟨k, j, lower, prod, pos, neg⟩ := bounds
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) lower
  have p1 : 0 < 1 + val x := by linarith only [x0]
  have L : (k : ℝ) ≤ Real.logb 2 (1 + val x) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two p1, Real.rpow_natCast]
    linarith only [lower]
  refine ⟨fx, x0.ne', hn, by linarith only [x0], n.toInt * Real.logb 2 (1 + val x), ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [← Real.rpow_intCast, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) p1]
  · have hj : (j : ℝ) ≤ n.toInt := by exact_mod_cast pos h
    exact prod.trans (mul_le_mul hj L (by positivity) (le_trans (by positivity) hj))
  · have hj : (j : ℝ) ≤ -(n.toInt : ℝ) := by
      have : (j : ℤ) ≤ -n.toInt := by have := neg h; omega
      exact_mod_cast this
    have := prod.trans (mul_le_mul hj L (by positivity) (le_trans (by positivity) hj))
    rw [neg_mul] at this
    linarith only [this]

/-! ## What the programs return -/

private theorem nf_eval (cr : Bool) (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    (nfIR cr).evalM m pool (.cons n (.cons x .nil)) =
      if cnGd.evalM m pool (.cons n (.cons x .nil)) = true then
        (kernIR cr).evalM m pool (.cons n (.cons x .nil))
      else if tinyC.evalM m pool (.cons n (.cons x .nil)) = true then
        (nextIR cr).evalM m pool (.cons n (.cons x .nil))
      else if hugeC.evalM m pool (.cons n (.cons x .nil)) = true then
        (farIR cr).evalM m pool (.cons n (.cons x .nil))
      else (nanIR (Γ := [.u64, .f64])).evalM m pool (.cons n (.cons x .nil)) := rfl

private theorem nan_eval (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((nanIR (Γ := [.u64, .f64])).evalM m pool (.cons n (.cons x .nil))) = true := by
  change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true
  decide +kernel

/-- **What the faithful program returns** when it is not NaN. -/
theorem nf_alt {p : ℤ} (hp : 0 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64)
    (n : BitVec 64) (name : String)
    (h : ExecFloat.Binary.isNaN ((⟨name, nfIR false⟩ : Fn2ND).runM m x n) = false) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
      Close64 ((⟨name, nfIR false⟩ : Fn2ND).runM m x n) ((1 + val x) ^ n.toInt) p := by
  change ExecFloat.Binary.isNaN ((nfIR false).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons n (.cons x .nil))) = false at h
  change Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧ Close64 ((nfIR false).evalM m
    (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))) ((1 + val x) ^ n.toInt) p
  rw [nf_eval] at h ⊢
  by_cases c1 : cnGd.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c1] at h ⊢
    obtain ⟨G, n0⟩ := gd_spec c1
    obtain ⟨fx, x1, x0, -⟩ := x_in m G
    refine ⟨fx, x1, x0, n0, ?_⟩
    rcases kern_cases false m _ G n0 h with ⟨th, X, u, l, e, r⟩ | ⟨X, h', l', tl, e, K, r⟩
    · rw [r, e]
      exact sure_close false (up := decide (ExecFloat.Binary.toNatBits th < 2 ^ 63)) hp
        (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
    · obtain ⟨f, d⟩ := fix_of_ker false hm K e
      rw [r]
      exact Mathri.Pow.F64.AnyMode.Inst.close_of_ulp hp f d
  rw [ite_eq_right c1] at h ⊢
  by_cases c2 : tinyC.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c2]
    obtain ⟨fx, x0, n0, x1, -, -, X, b, e⟩ := tiny_spec m _ c2
    refine ⟨fx, x1, x0, n0, ?_⟩
    rw [e]
    exact Mathri.Pow.F64.one_close hp b
  rw [ite_eq_right c2] at h ⊢
  by_cases c3 : hugeC.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c3, farIR_evalM]
    obtain ⟨fx, x0, n0, x1, X, e, u, l⟩ := huge_spec m _ c3
    refine ⟨fx, x1, x0, n0, ?_⟩
    rw [e]
    exact sure_close false (up := decide (n.toNat < 2 ^ 63)) hp
      (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
  rw [ite_eq_right c3, nan_eval] at h
  exact absurd h (by simp)

/-- **What the rounded program returns**: NaN, or `(1 + x)^n` rounded in the mode. -/
theorem nf_dir (m : Mode) (x : Binary64) (n : BitVec 64) (name : String) :
    ExecFloat.Binary.isNaN ((⟨name, nfIR true⟩ : Fn2ND).runM m x n) = true ∨
      (Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧
        IsRound m ((1 + val x) ^ n.toInt) ((⟨name, nfIR true⟩ : Fn2ND).runM m x n)) := by
  change ExecFloat.Binary.isNaN ((nfIR true).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons x .nil))) = true ∨ (Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧
    IsRound m ((1 + val x) ^ n.toInt) ((nfIR true).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons x .nil))))
  cases h : ExecFloat.Binary.isNaN ((nfIR true).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons n (.cons x .nil)))
  swap
  · exact .inl rfl
  refine .inr ?_
  rw [nf_eval] at h ⊢
  by_cases c1 : cnGd.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c1] at h ⊢
    obtain ⟨G, n0⟩ := gd_spec c1
    obtain ⟨fx, x1, x0, -⟩ := x_in m G
    refine ⟨fx, ⟨x1, x0⟩, ?_⟩
    rcases kern_cases true m _ G n0 h with ⟨th, X, u, l, e, r⟩ | ⟨X, h', l', tl, e, K, r⟩
    · rw [r, e]
      exact sure_round m false (up := decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))
        (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
    · rw [r] at h ⊢
      rcases cr_of_ker false m K e with z | z
      · change endV true m h' l' tl = _ at z
        rw [z] at h
        exact absurd h (by decide +kernel)
      · exact z
  rw [ite_eq_right c1] at h ⊢
  by_cases c2 : tinyC.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c2, nextIR_evalM]
    obtain ⟨fx, x0, -, x1, u, d, -⟩ := tiny_spec m _ c2
    exact ⟨fx, ⟨x1, x0⟩, next_round m (upC x n) u d⟩
  rw [ite_eq_right c2] at h ⊢
  by_cases c3 : hugeC.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left c3, farIR_evalM]
    obtain ⟨fx, x0, -, x1, X, e, u, l⟩ := huge_spec m _ c3
    refine ⟨fx, ⟨x1, x0⟩, ?_⟩
    rw [e]
    exact sure_round m false (up := decide (n.toNat < 2 ^ 63))
      (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
  rw [ite_eq_right c3, nan_eval] at h
  exact absurd h (by simp)

end Mathri.Compoundn.F64.AnyMode.NoFma
