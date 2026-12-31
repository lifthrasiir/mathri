/-
**The core from its residual**: where `resT` keeps its contract (`Con`), `bisT` and `mainT` are within 4 ulp of the root (`bisT_ok`, `mainT_ok`).
-/
module

public import Mathri.Special.GammaIncInv.F64.Res
public import Mathri.Special.GammaIncInv.F64.Bis
import Mathri.Special.GammaIncInv.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Sqrt
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

set_option exponentiation.threshold 3000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc FloatLib.Numerics Mathri.Special.GammaInc.F64 Mathri.Erf Mathri.Exp2

/-- The side of a point: `Q` above `max(a, 1)`. -/
def sideT (a x : Binary64) : Bool := decide ((if (decide (a < (d64 4607182418800017408))) = true then (d64 4607182418800017408) else a) < x)

/-- The contract of the residual at `x`, for the root `X`. -/
def ConAt (f : Bool) (K : Ker64) (T : Tabs) (a ph pl qh ql : Binary64) (X : ℝ) (x : Binary64) : Prop :=
  RGood (sideT a x) (val a) (val x) (pqR (sideT a x) (val a) X) (resT f K T a x ph pl qh ql).1 (resT f K T a x ph pl qh ql).2.1 ∨
    RFar (sideT a x) (val a) (val x) (pqR (sideT a x) (val a) X) (resT f K T a x ph pl qh ql).1 (resT f K T a x ph pl qh ql).2.1

variable {f : Bool} {K : Ker64} {T : Tabs} {a ph pl qh ql : Binary64} {X : ℝ}

theorem ConAt.sgn {x : Binary64} (h : ConAt f K T a ph pl qh ql X x) (a0 : 0 < val a) (x0 : 0 < val x) (X0 : 0 < X) :
    RSgn (sideT a x) (val x) X (resT f K T a x ph pl qh ql).1 := by
  rcases h with h | h
  · exact h.sgn a0 x0 X0 rfl
  · exact h.sgn a0 x0 X0 rfl

theorem zero_val : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this

theorem word_num {w : BitVec 64} (h : w.toNat ≤ cap) : Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = wordVal w.toNat := by
  unfold cap at h
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = w.toNat := bits_lt64 _ (by omega)
  have fi : Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) := fin_of_word (by omega)
  exact ⟨fi, by rw [val_eq_wordVal fi (by rw [b]; omega), b]⟩

theorem belT_cmp (a0 : 0 < val a) (X0 : 0 < X) {lo : ℕ} (l1 : 1 ≤ lo)
    (H : ∀ w : BitVec 64, lo ≤ w.toNat → w.toNat ≤ cap → ConAt f K T a ph pl qh ql X (ExecFloat.Binary.ofNatBits w.toNat)) :
    Cmp X lo fun w => belT f K T w a ph pl qh ql := by
  intro w h1 h2
  obtain ⟨fx, vx⟩ := word_num h2
  have x0 : 0 < val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) := by rw [vx]; exact wordVal_pos (by omega)
  have C := H w h1 h2
  obtain ⟨s1, s2⟩ := C.sgn a0 x0 X0
  have fR : Fin64 (resT f K T a (ExecFloat.Binary.ofNatBits w.toNat) ph pl qh ql).1 := by rcases C with h | h <;> exact h.fR
  obtain ⟨z1, z2⟩ := zero_val
  have e : belT f K T w a ph pl qh ql = if sideT a (ExecFloat.Binary.ofNatBits w.toNat) = true then decide (d64 0 < (resT f K T a (ExecFloat.Binary.ofNatBits w.toNat) ph pl qh ql).1)
    else decide ((resT f K T a (ExecFloat.Binary.ofNatBits w.toNat) ph pl qh ql).1 < d64 0) := rfl
  simp only [e]
  rw [vx] at s1 s2
  generalize (resT f K T a (ExecFloat.Binary.ofNatBits w.toNat) ph pl qh ql).1 = R at *
  have d1 : (d64 0 < R) = (0 < val R) := by rw [lt_iff z1 fR, z2]
  have d2 : (R < d64 0) = (val R < 0) := by rw [lt_iff fR z1, z2]
  simp only [d1, d2]
  generalize sideT a (ExecFloat.Binary.ofNatBits w.toNat) = c at *
  cases c
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at s1 s2 ⊢
    exact ⟨fun h => s1 h.le, s2⟩
  · simp only [ite_true, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at s1 s2 ⊢
    exact ⟨fun h => s2 h.le, s1⟩

theorem close_word {n : ℕ} (h : Inv X n 1) : Close64 (ExecFloat.Binary.ofNatBits n) X 2 := by
  have h2 := h.2.1
  have := word_num (w := BitVec.ofNat 64 n) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cap at h2; omega)]; exact h2)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cap at h2; omega)] at this
  refine .inl ⟨this.1, ?_⟩
  rw [this.2, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; exact inv_close h

/-- 0 for a root below `2^-1072`. -/
theorem close_zero (X0 : 0 < X) (h : X ≤ wordVal 2 * (1 + 29 / 10 / 2 ^ 53)) : Close64 (d64 0) X 2 := by
  obtain ⟨z1, z2⟩ := zero_val
  refine .inl ⟨z1, ?_⟩
  obtain ⟨c, c1, c2, -⟩ := ulp_spec X
  have g := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) c1
  have e : wordVal 2 = 2 * 2 ^ (-1074 : ℤ) := by unfold wordVal; norm_num
  rw [e] at h
  rw [z2, zero_sub, abs_neg, abs_of_pos X0, c2, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have p : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-1074 : ℤ) = q at *
  linarith only [h, g, p]

attribute [local irreducible] bsF resT

theorem bisT_ok (a0 : 0 < val a) (X0 : 0 < X) (X1 : X ≤ wordVal cap)
    (H : ∀ w : BitVec 64, 2 ≤ w.toNat → w.toNat ≤ cap → ConAt f K T a ph pl qh ql X (ExecFloat.Binary.ofNatBits w.toNat)) : Close64 (bisT f K T a ph pl qh ql) X 2 := by
  have C := belT_cmp a0 X0 (by norm_num) H
  have c2 := C 2#64 (by decide) (by decide)
  unfold bisT
  by_cases h : belT f K T 2#64 a ph pl qh ql = true
  · rw [ite_eq_left h]; exact close_zero X0 (c2.1 h)
  · rw [ite_eq_right h]
    have h0 := c2.2 (by simpa using h)
    have I := (bsF_ok X1 C 6 (n := 2#64) (k := 0x8000000000000000#64) (i := 63) (by decide) le_rfl (by norm_num) (by decide)
      ⟨by decide, by decide, h0, (X1.trans (wordVal_le (by unfold cap; norm_num))).trans (le_mul_of_one_le_right (wordVal_nonneg _) (by norm_num))⟩).2
    exact close_word I

private theorem v1 : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem v12 : Fin64 (d64 4553139223271571456) ∧ val (d64 4553139223271571456) = 1 / 2 ^ 12 := by
  have := of_decodes (w := 4553139223271571456) (q := 1 / 2 ^ 12) (by decide +kernel); push_cast at this; exact this

theorem not_small_one : ¬ d64 4607182418800017408 < d64 4553139223271571456 := by
  rw [lt_iff v1.1 v12.1, v1.2, v12.2]; norm_num

/-- Where the exponent is large the test fails. -/
theorem RFar.big {c : Bool} {v : ℝ} {x R g : Binary64} (H : RFar c (val a) (val x) v R g) (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 2 ^ 200) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 200) :
    ¬ (stepT a x R g).2.1 < d64 4553139223271571456 := by
  have big : ∀ {t : ℝ}, |t| ≤ 2 ^ 900 → |t| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have eta : (η : ℝ) ≤ 1 := by
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rnd : ∀ z : ℝ, |Model.roundAt fmt z| ≤ 2 * |z| + 1 := fun z => by
    have h1 := roundAt_err z
    rw [show (u : ℝ) = 1 / 2 ^ 53 from u_val] at h1
    have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    linarith only [h1, this, eta, abs_nonneg z]
  have one : ∀ {z : ℝ}, 1 ≤ z → 1 ≤ Model.roundAt fmt z := fun h => by
    have := Model.roundAt_mono fmt h
    rwa [roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))] at this
  have p200 : (2 : ℝ) ^ 200 * 2 ^ 20 ≤ 2 ^ 230 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p1 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have p5 : (2 : ℝ) ^ 230 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fR, fg, g0, g1, R1, R2, -⟩ := H
  have gp : 0 < |val g| := abs_pos.2 g0
  have q0 : 1 ≤ |val R / val g| := by rw [abs_div, one_le_div gp]; exact R1
  have q3 : |val R / val g| ≤ 2 ^ 480 := by rw [abs_div, div_le_iff₀ gp]; exact R2
  have p4 : (2 : ℝ) ^ 480 * 4 ≤ 2 ^ 482 := by rw [show 482 = 480 + 2 by norm_num, pow_add]; norm_num
  have p6 : (1 : ℝ) ≤ 2 ^ 480 := one_le_pow₀ (by norm_num)
  have fu : Fin64 (R / g) := div_fin fR fg g0 (big (q3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have vu := div_val fg fu
  have u1 : 1 ≤ |val (R / g)| := by
    rw [vu]
    rcases abs_cases (val R / val g) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at q0; exact (one q0).trans (le_abs_self _)
    · rw [h] at q0
      have := one q0
      rw [show Model.roundAt fmt (-(val R / val g)) = -Model.roundAt fmt (val R / val g) from Model.roundAt_neg fmt _] at this
      exact this.trans (neg_le_abs _)
  have u2 : |val (R / g)| ≤ 2 ^ 482 := by rw [vu]; exact (rnd _).trans (by linarith only [q3, p4, p6])
  have h1 : |val a - val x| ≤ 2 ^ 201 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos a0, abs_of_pos x0, pow_succ]; linarith only [a1, x1]
  have e1 : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := by rw [pow_succ']
  have f1 : Fin64 (a - x) := sub_fin fa fx (big (h1.trans (by linarith only [e1, p200, p5, p1])))
  have b1 : |val (a - x)| ≤ 2 * 2 ^ 201 + 1 := by rw [sub_val f1]; exact (rnd _).trans (by linarith only [h1])
  have h2 : |val (a - x) - val g| ≤ 2 * 2 ^ 201 + 2 := by
    refine (abs_sub _ _).trans ?_
    linarith only [b1, g1]
  have f2 : Fin64 (a - x - g) := sub_fin f1 fg (big (h2.trans (by linarith only [e1, p200, p5, p1])))
  have b2 : |val (a - x - g)| ≤ 2 ^ 230 := by rw [sub_val f2]; exact (rnd _).trans (by linarith only [h2, e1, p200, p1])
  obtain ⟨fh, vh⟩ := absD_val f2
  obtain ⟨fg', vg'⟩ := absD_val fg
  obtain ⟨fu', vu'⟩ := absD_val fu
  have f3 : Fin64 (x + d64 4607182418800017408) := add_fin fx v1.1 (big (by
    rw [v1.2, abs_of_pos (by linarith only [x0])]; linarith only [x1, p200, p5, p1]))
  have b3 : 1 ≤ val (x + d64 4607182418800017408) := by rw [add_val f3, v1.2]; exact one (by linarith only [x0])
  have b3' : val (x + d64 4607182418800017408) ≤ 2 ^ 230 := by
    have := (le_abs_self _).trans (rnd (val x + 1))
    rw [abs_of_pos (by linarith only [x0])] at this
    rw [add_val f3, v1.2]; linarith only [this, x1, p200, p1]
  have f4 := sqrt_fin f3 (by linarith only [b3])
  have v4 := sqrt_val f3 (by linarith only [b3])
  have q1 : 1 ≤ √(val (x + d64 4607182418800017408)) := Real.one_le_sqrt.2 b3
  have q2 : √(val (x + d64 4607182418800017408)) ≤ 2 ^ 230 := by
    rw [Real.sqrt_le_left (by positivity), sq]
    exact b3'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have b4 : 1 ≤ val (ExecFloat.Binary.sqrt (x + d64 4607182418800017408)) := by rw [v4]; exact one q1
  have b4' : val (ExecFloat.Binary.sqrt (x + d64 4607182418800017408)) ≤ 2 ^ 232 := by
    have := (le_abs_self _).trans (rnd (√(val (x + d64 4607182418800017408))))
    rw [abs_of_pos (by linarith only [q1])] at this
    rw [v4, show (2 : ℝ) ^ 232 = 2 ^ 230 * 4 by rw [show 232 = 230 + 2 by norm_num, pow_add]; norm_num]
    linarith only [this, q1, q2]
  obtain ⟨f5, v5⟩ := max_val fg' fh
  obtain ⟨f6, v6⟩ := max_val f5 f4
  rw [stepT_eq]
  dsimp only
  generalize (if decide ((if decide (absD g < absD (a - x - g)) = true then absD (a - x - g) else absD g) < ExecFloat.Binary.sqrt (x + d64 4607182418800017408)) = true then
    ExecFloat.Binary.sqrt (x + d64 4607182418800017408) else if decide (absD g < absD (a - x - g)) = true then absD (a - x - g) else absD g) = m at *
  have p2 : (2 : ℝ) ^ 230 ≤ 2 ^ 232 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have m1 : 1 ≤ val m := by rw [v6]; exact b4.trans (le_max_right _ _)
  have m2 : val m ≤ 2 ^ 232 := by
    rw [v6, v5, vg', vh]
    exact max_le (max_le (g1.trans (one_le_pow₀ (by norm_num))) (b2.trans p2)) b4'
  have w1 : 1 ≤ |val (R / g)| * val m := one_le_mul_of_one_le_of_one_le u1 m1
  have f7 : Fin64 (absD (R / g) * m) := mul_fin fu' f6 (big (by
    rw [vu', abs_of_pos (by linarith only [w1])]
    refine (mul_le_mul u2 m2 (by linarith only [m1]) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [lt_iff f7 v12.1, mul_val f7, vu', v12.2]
  have := one w1
  norm_num
  linarith only [this]

/-- The words of the points where a step is tried. -/
private theorem okw {x : Binary64} (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x170000000000000#64).toNat < (0x4420000000000000#64).toNat) :
    0x170000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4590000000000000 := by
  have hx := toNatBits_lt64 x
  generalize ExecFloat.Binary.toNatBits x = n at *
  have h' : (2 ^ 64 - 0x170000000000000 + n % 2 ^ 64) % 2 ^ 64 < 0x4420000000000000 := by
    have e : (BitVec.ofNat 64 n - 0x170000000000000#64).toNat = (2 ^ 64 - 0x170000000000000 + n % 2 ^ 64) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [e] at h; exact h
  omega

/-- **The start and the step, or the bisection.** Nothing is asked of the start. -/
theorem mainT_ok (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 2 ^ 90) (X0 : 0 < X) (X1 : X ≤ wordVal cap) (hS : ∀ {x : Binary64}, Fin64 x → 0 < val x → |slp (sideT a x) (val a) (val x)| ≤ val a + val x + 1)
    (H : ∀ w : BitVec 64, 2 ≤ w.toNat → w.toNat ≤ cap → ConAt f K T a ph pl qh ql X (ExecFloat.Binary.ofNatBits w.toNat)) : Close64 (mainT f K T a ph pl qh ql) X 2 := by
  have B := bisT_ok a0 X0 X1 H
  have H' : ∀ x : Binary64, 2 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x ≤ cap → ConAt f K T a ph pl qh ql X x := fun x h1 h2 => by
    have := H (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits] at this
    exact this h1 h2
  delta mainT GammaInc.F64.bnd
  dsimp only
  generalize stT f K T a _ ph pl qh = x0
  generalize bisT f K T a ph pl qh ql = b at *
  by_cases tiny : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x0)).toNat < (0x170000000000000#64).toNat
  · simp only [tiny, decide_true, ite_true]
    have b2 : ExecFloat.Binary.toNatBits (d64 2) = 2 := bits_lt64 2 (by norm_num)
    have C := H' (d64 2) b2.ge (by rw [b2]; unfold cap; norm_num)
    have k0 : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 2)) - 0x170000000000000#64).toNat < (0x4420000000000000#64).toNat := by rw [b2]; decide
    simp only [k0, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨z1, z2⟩ := zero_val
    have fR : Fin64 (resT f K T a (d64 2) ph pl qh ql).1 := by rcases C with h | h <;> exact h.fR
    have f2 : Fin64 (d64 2) := fin_of_word (by norm_num)
    have v2 : val (d64 2) = wordVal 2 := by rw [val_eq_wordVal f2 (by rw [b2]; norm_num), b2]
    have p2 : 0 < val (d64 2) := by rw [v2]; exact wordVal_pos (by norm_num)
    have S := C.sgn a0 p2 X0
    by_cases h : (resT f K T a (d64 2) ph pl qh ql).1 < d64 0
    · simp only [h, decide_true, ite_true]
      have sd : sideT a (d64 2) = false := by
        unfold sideT
        rw [decide_eq_false_iff_not]
        have u2 : val (d64 2) ≤ 1 := by
          rw [v2]; unfold wordVal; rw [ite_eq_left (by norm_num)]
          have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1074 : ℤ) ≤ -1)
          norm_num at this ⊢
        by_cases ha : a < d64 4607182418800017408
        · rw [ite_eq_left (decide_eq_true ha), lt_iff v1.1 f2, v1.2]; exact not_lt.2 u2
        · rw [ite_eq_right (by rwa [decide_eq_true_iff]), lt_iff fa f2]
          rw [lt_iff fa v1.1, v1.2, not_lt] at ha
          exact not_lt.2 (u2.trans ha)
      rw [sd] at S
      have := S.1 (by have := (lt_iff fR z1).1 h; rw [z2] at this; exact this.le)
      simp only [Bool.false_eq_true, ite_false, v2] at this
      rw [ite_eq_left (by rw [decide_eq_true_iff, lt_iff z1 v12.1, z2, v12.2]; positivity)]
      exact close_zero X0 this
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, show ¬ (0#32 = 1#32) by decide]
      rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_small_one)]
      exact B
  · simp only [tiny, decide_false, Bool.false_eq_true, ite_false, show ¬ (0#32 = 1#32) by decide]
    by_cases ok : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x0) - 0x170000000000000#64).toNat < (0x4420000000000000#64).toNat
    · simp only [ok, decide_true, ite_true, decide_eq_true_eq]
      obtain ⟨w1, w2⟩ := okw ok
      obtain ⟨fx, px⟩ := pos_of_word (x := x0) (by omega) (by omega)
      have l1 : 1 / 2 ^ 1000 ≤ val x0 := by
        have := (wT (w := 0x170000000000000) (q := 1 / 2 ^ 1000) (by decide +kernel) (by norm_num) ⟨fx, px⟩).2.1 w1
        push_cast at this; exact this
      have l2 : val x0 ≤ 2 ^ 90 := by
        have := (wT (w := 0x4590000000000000) (q := 2 ^ 90) (by decide +kernel) (by norm_num) ⟨fx, px⟩).2.2 w2.le
        push_cast at this; exact this
      have C := H' x0 (by omega) (by unfold cap; omega)
      by_cases hk : (stepT a x0 (resT f K T a x0 ph pl qh ql).1 (resT f K T a x0 ph pl qh ql).2.1).2.1 < d64 4553139223271571456
      · rw [ite_eq_left hk]
        rcases C with C | C
        · refine C.step a0 fa fx l1 (l2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) ?_ X0 rfl hk
          have := hS fx px
          have p1 : (1 : ℝ) ≤ 2 ^ 90 := one_le_pow₀ (by norm_num)
          refine (scS_le (n := 3 * 2 ^ 90) px (by linarith only [this, a1, l2, p1]) (by rw [abs_of_pos a0]; linarith only [a1, p1]) (by linarith only [l2, p1]) (by linarith only [p1])).trans ?_
          norm_num
        · exact absurd hk (C.big fa fx a0 (a1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) px (l2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
      · rw [ite_eq_right hk]; exact B
    · simp only [ok, decide_false, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_small_one)]
      exact B

end Mathri.Special.GammaIncInv.F64
