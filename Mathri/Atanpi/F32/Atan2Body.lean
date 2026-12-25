/-
The general case of the binary32 `atan2pi` programs, on finite nonzero `y`, `x`: the general case
of `atan2f` (`Mathri.Atan2.a2fBodyA`) whose tiny branch (`x > 0`, `|y| ≤ |x|`, `q0 = RN64(a/b)`
below `2^-26`) calls the tail as well, with `r = q0`. Every branch then calls the tail
`tl r a b xpos inv` on `r` within `atB G = 12·2^-53·G` of the magnitude `G` of `atan2(y, x)`
(`a2pGen_cases`): in the tiny branch `atan q` is `q` less at most `q³`.
-/
module

public import Mathri.Atan2.F32.Kernel
import Mathri.Atan2.F32.Tiny
import Mathri.Atan.F32.AsinKer
import Mathri.Atan.F32.AsinRed
import Mathri.Real.Atan
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Atanpi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ofW wordOf)
open Mathri.Atan (AtWords AtInst atKF atKIR atKIR_eval wOne wPI2 wPI atB abs_spec sign_nonneg
  sign_nonpos)
open Mathri.Atan2 (a2fBodyA a2fG a2fF a2fG_eq a2fBodyA_cases quot_spec abs_mono32 TailCtx w2m26
  w2m60)

/-! ## The model -/

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero), with the tail `tl r a b xpos inv`. -/
def a2pGenA {α : Type} (W : AtWords) (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α)
    (ux ax ay : BitVec 32) : α :=
  let inv := decide (ax.toNat < ay.toNat)
  let mn := if inv then ax else ay
  let mx := if inv then ay else ax
  let a := ofW mn
  let b := ofW mx
  let xpos := decide (ux.toNat < (0x80000000#32).toNat)
  a2fBodyA W (fun q0 => tl q0 a b xpos inv) tl a b xpos inv

/-! ## The program -/

/-- The general case, in a context `[ux, ax, ay, …]`, with the tail `tl r a b xpos inv`. -/
def a2pGenIRA {τ : Ty} (W : AtWords) (tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') τ) {Γ : List Ty} :
    Exp (.u32 :: .u32 :: .u32 :: Γ) τ :=
  -- [inv, ux, ax, ay]
  .note (.rem "General case: order |x|, |y| so that a <= b; inv: |y| > |x|; q0 = a/b.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [a, mx, mn, inv, ux, ax, ay]
  (.let_ "a" (.ext (.ofBits (v# 1)))
  -- [b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "b" (.ext (.ofBits (v# 1)))
  -- [q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "q0" (.div64 (v# 1) (v# 0))
  -- [xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 6) (.word 0x80000000#32))
  (.ite (.lt64 (.ite (v# 0) (.ite (v# 6) (.f64 wOne) (v# 1)) (.f64 wOne)) (.f64 w2m26))
    -- the tiny branch: [inv, …], [xpos, inv, …], [b, xpos, inv, …], [a, b, …], [q0, a, b, …]
    (.note (.rem "x > 0, |y| <= |x| and q0 < 2^-26: atan(q0) is q0 to the accuracy needed.") <|
    .let_ "inv" (v# 6) (.let_ "xpos" (v# 1) (.let_ "b" (v# 4) (.let_ "a" (v# 6) (.let_ "r" (v# 5) tl)))))
    -- [q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note
        (.rem "\nGeneral branch: k = atan(a/b) by the kernel, with a/b below 2^-60 taken as 0.") <|
    .let_ "q" (.ite (.lt64 (v# 1) (.f64 w2m60)) (.f64 0) (v# 1))
    -- [k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.let_ "k" (atKIR W)
    -- [r, k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note (.rem "r ~ |atan2(y, x)|: k, pi/2 - k, pi/2 + k or pi - k by xpos and inv.") <|
    .let_ "r" (.ite (v# 2)
        (.ite (v# 8) (.sub64 (.f64 wPI2) (v# 0)) (v# 0))
        (.ite (v# 8) (.add64 (.f64 wPI2) (v# 0)) (.sub64 (.f64 wPI) (v# 0))))
    (.let_ "inv" (v# 9) (.let_ "xpos" (v# 4) (.let_ "b" (v# 7) (.let_ "a" (v# 9)
        (.let_ "r" (v# 4) tl)))))))))))))))

theorem a2pGenIRA_eval (pool : Nat → Binary32) {τ : Ty} (W : AtWords)
    {tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') τ}
    {tF : Binary64 → Binary64 → Binary64 → Bool → Bool → τ.denote}
    (htl : ∀ {Γ' : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ'),
      tl.evalP pool (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) = tF r a b xp iv)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (a2pGenIRA W tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = a2pGenA W tF ux ax ay := by
  simp only [a2pGenIRA, Exp.evalP, Env.get, htl, atKIR_eval]
  rfl

/-! ## The general case on finite nonzero `x`, `y` -/

/-- **The setup**: `a` the smaller of `|x|`, `|y|`, `b` the larger, `xpos` whether `x > 0`,
`inv` whether `|y| > |x|`. -/
theorem a2pGen_setup {α : Type} (W : AtWords) (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x ≠ 0)
    (hy0 : F32.val y ≠ 0) :
    ∃ (a b : Binary64) (xpos inv : Bool), (xpos = true ↔ 0 < F32.val x) ∧
      val a = (if inv then |F32.val x| else |F32.val y|) ∧
      val b = (if inv then |F32.val y| else |F32.val x|) ∧
      Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧ F32.OnGrid (val b) ∧ 0 < val a ∧ val a ≤ val b ∧
      val b < 2 ^ (128 : ℤ) ∧ a2fG xpos inv (val a / val b) = a2fF (F32.val y) (F32.val x) ∧
      a2pGenA W tl (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        a2fBodyA W (fun q0 => tl q0 a b xpos inv) tl a b xpos inv := by
  unfold a2pGenA
  set ax := wordOf x &&& 0x7fffffff#32 with hax
  set ay := wordOf y &&& 0x7fffffff#32 with hay
  set inv := decide (ax.toNat < ay.toNat) with hinv
  set xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat) with hxp
  obtain ⟨fX, vX, gX⟩ := abs_spec hx
  obtain ⟨fY, vY, gY⟩ := abs_spec hy
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hX1 := F32.abs_val_lt x hx
  have hY1 := F32.abs_val_lt y hy
  have hxpos : xpos = true ↔ 0 < F32.val x := by
    rw [hxp, decide_eq_true_iff]; constructor
    · intro h; exact lt_of_le_of_ne (sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra hc; have := sign_nonpos hc; linarith only [this, h]
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  set A := ofW (if inv then ax else ay) with hA
  set B := ofW (if inv then ay else ax) with hB
  have hfacts : Fin64 A ∧ Fin64 B ∧ F32.OnGrid (val A) ∧ F32.OnGrid (val B) ∧
      val A = (if inv then |F32.val x| else |F32.val y|) ∧
      val B = (if inv then |F32.val y| else |F32.val x|) ∧ val A ≤ val B := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, gY, gX, vY, vX, by rw [vY, vX]; exact abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [hA, hB, hi, ite_true]
      exact ⟨fX, fY, gX, gY, vX, vY, by rw [vX, vY]; exact abs_mono32 hx hy hle⟩
  obtain ⟨fA, fB, gA, gB, vA, vB, hAB⟩ := hfacts
  have hA0 : 0 < val A := by rw [vA]; split_ifs <;> assumption
  have hB1 : val B < 2 ^ (128 : ℤ) := by rw [vB]; split_ifs <;> assumption
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← vA, ← vB] at hG
  exact ⟨A, B, xpos, inv, hxpos, vA, vB, fA, fB, gA, gB, hA0, hAB, hB1, hG, rfl⟩

/-- **Every branch calls the tail on `r` within `atB G` of `G`**, on `0 < a ≤ b`. -/
theorem a2pBody_cases {α : Type} {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) {a b : Binary64}
    (haf : Fin64 a) (hbf : Fin64 b) (hag : F32.OnGrid (val a))
    (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) (xpos inv : Bool) :
    ∃ r : Binary64, Fin64 r ∧
      |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b)) ∧
      a2fBodyA W (fun q0 => tl q0 a b xpos inv) tl a b xpos inv = tl r a b xpos inv := by
  rcases a2fBodyA_cases hI (fun q0 => tl q0 a b xpos inv) tl haf hbf hag ha0 hb1 hab xpos inv with
    ⟨hx, hi, hQ26, hQlo, hqf, hqv, -, he⟩ | ⟨r, rf, re, -, -, he⟩
  · subst hx hi
    refine ⟨a / b, hqf, ?_, he⟩
    have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
    obtain ⟨-, -, hqe, -, -, -⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab
    set Q := val a / val b
    have hQ0 : 0 < Q := div_pos ha0 hb0
    have hφ1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0.le
    have hφ0 := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    have hQ2 : Q ^ 2 ≤ 1 / 2 ^ 52 := by nlinarith only [hQ26, hQ0]
    have hd : Q / (1 + Q ^ 2) ≥ Q - Q * Q ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity),
        show (Q - Q * Q ^ 2) * (1 + Q ^ 2) = Q - Q * Q ^ 2 * Q ^ 2 by ring]
      nlinarith only [mul_nonneg (mul_nonneg hQ0.le (sq_nonneg Q)) (sq_nonneg Q)]
    have hη : η ≤ Q / 2 ^ 700 := by
      have e : (2 : ℝ) ^ (-300 : ℤ) = 1 / 2 ^ 300 := by norm_num
      have : (1 : ℝ) / 2 ^ 300 / 2 ^ 700 ≤ Q / 2 ^ 700 := by
        rw [← e]; exact div_le_div_of_nonneg_right hQlo (by positivity)
      refine le_trans ?_ this
      norm_num
    have hu : u = 1 / 2 ^ 53 := by norm_num
    rw [hu] at hqe
    have hqe' := abs_le.1 hqe
    have hQQ : Q * Q ^ 2 ≤ Q / 2 ^ 52 := by nlinarith only [hQ2, hQ0]
    simp only [a2fG, ite_true, Bool.false_eq_true, ite_false]
    unfold atB
    rw [abs_le]
    constructor <;> nlinarith only [hqe'.1, hqe'.2, hφ1, hφ0, hd, hη, hQQ, hQ0]
  · exact ⟨r, rf, re, he⟩

end Mathri.Atanpi
