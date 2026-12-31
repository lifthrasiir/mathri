/-
The residual for `2^-40 ≤ a ≤ 1`, `x ≤ 1`: `P = e^(-W)·(1 + a·H)`, `W = -a·ln x`. All errors but the logarithm's go with `a`, as the slope does (`p_good`).
-/
module

public import Mathri.Special.GammaIncInv.F64.SmSer
public import Mathri.Special.GammaIncInv.F64.SmSlope
public import Mathri.Special.GammaInc.ExpAll
import Mathri.Special.GammaIncInv.ExpSm
import all Mathri.Special.GammaInc.F64.Cert.Rows
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallPQ
import Mathri.Special.GammaInc.Low
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

/-- `m = a·H` in two words. -/
def mS (f : Bool) (a x : Binary64) : Binary64 × Binary64 := pMul f (smS f Small.hprog a x).1 (smS f Small.hprog a x).2 a (d64 0)

/-- `P·x^(-a)`. -/
noncomputable def MS (a x : ℝ) : ℝ := Real.exp (-(a * Real.log x)) * igamma a x

/-- What is known of the factor. -/
theorem MS_facts {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) :
    |1 + a * Small.sc.H (4 * a - 2) x - MS a x| ≤ 1 / 2 ^ 57 * a ∧ 59 / 100 ≤ MS a x ∧ MS a x ≤ 115 / 100 ∧ MS a x ≤ 1 / Real.Gamma (a + 1) ∧ 1 ≤ 1 / Real.Gamma (a + 1) ∧
      |slp false a x| * MS a x = 1 / Real.Gamma (a + 1) * (a * Real.exp (-x)) := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := SC.H_facts Small.sc_ok Small.sc_ok3 (t := 4 * a - 2) (by ring) a0 a1 x0 x1
  have Xp := Real.rpow_pos_of_pos x0 a
  have e : Real.exp (-(a * Real.log x)) * x ^ a = 1 := by rw [Real.rpow_def_of_pos x0, ← Real.exp_add, mul_comm a, neg_add_cancel, Real.exp_zero]
  have ep := Real.exp_pos (-(a * Real.log x))
  have k1 : |1 + a * Small.sc.H (4 * a - 2) x - MS a x| ≤ 1 / 2 ^ 57 * a := by
    have k := mul_le_mul_of_nonneg_left h1 ep.le
    rw [← abs_of_pos ep, ← abs_mul, abs_of_pos ep, mul_sub, ← mul_assoc, e, one_mul] at k
    exact k.trans (le_of_eq (by linear_combination 1 / 2 ^ 57 * a * e))
  have G := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith only [a0])
  have s := slp_sm false a0 x0
  simp only [wS, Bool.false_eq_true, ite_false, pqR] at s
  have k := abs_le.1 k1
  norm_num at k
  refine ⟨k1, by linarith only [k.2, h3, a1], by linarith only [k.1, h5, a1], ?_, ?_, s⟩
  · have := mul_le_mul_of_nonneg_left (P_le_pow a0 x0) ep.le
    refine this.trans (le_of_eq ?_)
    rw [← mul_div_assoc, e]
  · rw [le_div_iff₀ G, one_mul]; exact Gamma_le_one' a0.le a1

/-- The factor `1 + m`. -/
theorem mS_ok (f : Bool) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x0 : 0 < val x) (x1 : val x ≤ 1) :
    Fin64 (mS f a x).1 ∧ Fin64 (mS f a x).2 ∧ |val (mS f a x).1| ≤ 1002 / 1000 * val a ∧ |val (mS f a x).2| ≤ 9 / 8 / 2 ^ 49 * val a ∧ |val (mS f a x).1| ≤ 3 / 4 ∧
      ∃ h : ℝ, 0 ≤ h ∧ h ≤ 3 ∧ |1 + (val (mS f a x).1 + val (mS f a x).2) - MS (val a) (val x)| ≤ (h + 635 / 10000) / 2 ^ 53 * val a ∧
        1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ 273 / 100 ∧ (val a ≤ 1 / 2 → 1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ 6 / 5) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f1, f2, s1, s2, h, h0, h3, e, b1, b2⟩ := serH f fa fx ap a1 x0 x1
  obtain ⟨g1, g2, m1, m2, m3⟩ := mPair_near f fa zero_val.1 zero_val.2 a0 a1 f1 f2 s1 s2 e
  obtain ⟨k1, k2, k3, -, -, -⟩ := MS_facts ap a1 x0 x1
  change |val (mS f a x).1 + val (mS f a x).2 - _| ≤ _ at m1
  change |val (mS f a x).2| ≤ _ at m2
  change |val (mS f a x).1| ≤ _ at m3
  have t : |1 + (val (mS f a x).1 + val (mS f a x).2) - MS (val a) (val x)| ≤ (h + 635 / 10000) / 2 ^ 53 * val a := by
    have := abs_add_le (val (mS f a x).1 + val (mS f a x).2 - val a * Small.sc.H (4 * val a - 2) (val x)) (1 + val a * Small.sc.H (4 * val a - 2) (val x) - MS (val a) (val x))
    rw [show val (mS f a x).1 + val (mS f a x).2 - val a * Small.sc.H (4 * val a - 2) (val x) + (1 + val a * Small.sc.H (4 * val a - 2) (val x) - MS (val a) (val x)) =
      1 + (val (mS f a x).1 + val (mS f a x).2) - MS (val a) (val x) by ring] at this
    refine this.trans ((add_le_add m1 k1).trans ?_)
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_of_eq (by ring)) ap.le
  refine ⟨g1, g2, m3, m2, ?_, h, h0, h3, t, b1, b2⟩
  have hs : (h + 635 / 10000) / 2 ^ 53 * val a ≤ 1 / 1000 := (mul_le_mul (div_le_div_of_nonneg_right (by linarith only [h3] : _ ≤ (4 : ℝ)) (by positivity)) a1 ap.le (by positivity)).trans (by norm_num)
  have hl : |val (mS f a x).2| ≤ 1 / 1000 := m2.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num))
  rw [abs_le] at t hl ⊢
  exact ⟨by linarith only [t.1, hl.2, hs, k2], by linarith only [t.2, hl.1, hs, k3]⟩

private theorem run_eq (f : Bool) (T : Tabs) (r : BitVec 32) (s y : Binary64) :
    SL.run (SL.flat (if f then fo1F else fo1N)) ([s, y] ++ (rowF T r).co.map SL.word) =
      SL.run (fo1V f) (s :: y :: fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32)) := by rw [rowF_co]; rfl

private theorem ser1S_eq (f : Bool) (T : Tabs) (a sa x : Binary64) :
    pMul f (smS f (rowF T 5#32) a x).1 (smS f (rowF T 5#32) a x).2 a (d64 0) = ((ser1T f T a one one sa x 5#32 true).1, (ser1T f T a one one sa x 5#32 true).2.1) := by
  unfold smS
  dsimp only
  rw [run_eq]
  unfold ser1T
  simp only [bnd_one, ite_true, pMulP_eq, (by decide : decide (5#32 = 0#32) = false), Bool.false_eq_true, ite_false]
  rfl

theorem se4S_eq (f : Bool) (a sa x : Binary64) :
    se4T f GammaInc.F64.Data.T a one one sa x 5#32 true = ((onePair (mS f a x).1 (mS f a x).2).1, (onePair (mS f a x).1 (mS f a x).2).2, (mS f a x).1, (mS f a x).2, ()) := by
  have e : mS f a x = ((ser1T f GammaInc.F64.Data.T a one one sa x 5#32 true).1, (ser1T f GammaInc.F64.Data.T a one one sa x 5#32 true).2.1) := by
    unfold mS
    rw [← Cert.Rows.f5]
    exact ser1S_eq f _ a sa x
  rw [e]
  rfl

/-- The errors against the slope: `c` stands for the logarithm's. -/
private theorem tot_sm {a x M G s N eE c κ : ℝ} (M0 : 0 < M) (MG : M ≤ G) (G1 : 1 ≤ G) (hs : s * M = G * (a * Real.exp (-x))) (hN : N * Real.exp x ≤ κ / 2 ^ 53 * a) (N0 : 0 ≤ N)
    (h : (eE + c) * Real.exp x ≤ (286 / 100 - κ) / 2 ^ 53 * a) (e0 : 0 ≤ eE + c) : N / M + eE + c ≤ 286 / 100 / 2 ^ 53 * s := by
  have X := Real.exp_pos x
  have XX : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right (le_of_mul_le_mul_right ?_ X) M0
  have e1 : (N / M + eE + c) * M * Real.exp x = N * Real.exp x + (eE + c) * Real.exp x * M := by field_simp; ring
  have e2 : 286 / 100 / 2 ^ 53 * s * M * Real.exp x = 286 / 100 / 2 ^ 53 * a * G := by rw [mul_assoc (286 / 100 / 2 ^ 53), hs]; linear_combination 286 / 100 / 2 ^ 53 * G * a * XX
  rw [e1, e2]
  have k1 := mul_le_mul_of_nonneg_left MG (mul_nonneg e0 X.le)
  have k2 := mul_le_mul_of_nonneg_right h (by linarith only [G1] : 0 ≤ G)
  have k3 := mul_le_mul_of_nonneg_left G1 (mul_nonneg N0 X.le)
  have k4 := mul_le_mul_of_nonneg_right hN (by linarith only [G1] : 0 ≤ G)
  linarith only [k1, k2, k3, k4]

private theorem exp_le' {x c : ℝ} (n : ℕ) (n0 : n ≠ 0) (h : x * n ≤ 1) (c0 : 0 ≤ c) (hc : 27182818286 / 10000000000 ≤ c ^ n) : Real.exp x ≤ c := by
  refine le_of_pow_le_pow_left₀ n0 c0 ?_
  rw [← Real.exp_nat_mul]
  exact ((Real.exp_le_exp.2 (by linarith only [h] : (n : ℝ) * x ≤ 1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 27182818286 / 10000000000))).trans hc

/-- The exponent's and the logarithm's errors, `L = -ln x`. -/
private theorem c_sm {a x L : ℝ} (a0 : 1 / 2 ^ 40 ≤ a) (x0 : 0 < x) (x1 : x ≤ 1) (hL : L = -Real.log x) (L1 : L ≤ 756) {e : ℝ} (e1 : e ≤ 1 / 2 ^ 57 * a) (e2 : e ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * (a * L)) :
    ∃ κ : ℝ, (κ = 273 / 100 ∨ κ = 6 / 5 ∧ a ≤ 1 / 2) ∧ ((e + 1 / 2 ^ 67) * Real.exp x ≤ (286 / 100 - κ) / 2 ^ 53 * a ∨
      a * L ≤ 1 / 32 ∧ (e + (11 / 10 / 2 ^ 62 * (a * L) ^ 2 + 1 / 2 ^ 95 * (a * L) + 1 / 2 ^ 97)) * Real.exp x ≤ (286 / 100 - κ) / 2 ^ 53 * a) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have L0 : 0 ≤ L := by rw [hL]; have := Real.log_nonpos x0.le x1; linarith only [this]
  have X := Real.exp_pos x
  have X1 : Real.exp x ≤ 27183 / 10000 := exp_le' 1 one_ne_zero (by push_cast; linarith only [x1]) (by norm_num) (by norm_num)
  have B : ∀ {u v Y : ℝ}, u ≤ v → 0 ≤ v → Real.exp x ≤ Y → u * Real.exp x ≤ v * Y := fun h h0 h1 => (mul_le_mul_of_nonneg_right h X.le).trans (mul_le_mul_of_nonneg_left h1 h0)
  -- `x` against `L`
  have lx : ∀ n : ℕ, (1 : ℝ) / 2 ^ n ≤ x → L ≤ n * (6932 / 10000) := fun n h => by
    have := Real.log_le_log (by positivity) h
    rw [one_div, Real.log_inv, Real.log_pow] at this
    have k := mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num : (0.6931471808 : ℝ) ≤ 6932 / 10000)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [hL]; linarith only [this, k]
  rcases le_or_gt a (1 / 2) with h | h
  · refine ⟨6 / 5, .inr ⟨rfl, h⟩, ?_⟩
    rcases le_or_gt (a * L) (1 / 32) with w | w
    · right
      refine ⟨w, ?_⟩
      have w0 := mul_nonneg ap.le L0
      have k1 : (a * L) ^ 2 ≤ 24 * a := by
        have := mul_le_mul_of_nonneg_left w w0
        have m := mul_le_mul_of_nonneg_left L1 ap.le
        rw [sq]; linarith only [this, m, ap]
      have k2 := mul_le_mul_of_nonneg_left L1 ap.le
      refine (B (v := 18 / 100 / 2 ^ 53 * a) ?_ (by positivity) X1).trans ?_
      · norm_num at *; linarith only [e1, k1, k2, a0, ap]
      · norm_num; linarith only [ap]
    · left
      rcases le_total x (1 / 2 ^ 6) with g | g
      · have Y : Real.exp x ≤ 1016 / 1000 := exp_le' 64 (by norm_num) (by push_cast; norm_num at g; linarith only [g]) (by norm_num) (by norm_num)
        have k := mul_le_mul_of_nonneg_left L1 ap.le
        refine (B (v := (1 / 16 + 1477 / 1000) / 2 ^ 53 * a) ?_ (by positivity) Y).trans ?_
        · norm_num at *; linarith only [e1, k, w, ap]
        · norm_num; linarith only [ap]
      · have l := lx 6 g
        push_cast at l
        have k := mul_le_mul_of_nonneg_left l ap.le
        refine (B (v := (1 / 16 + 1 / 100) / 2 ^ 53 * a) ?_ (by positivity) X1).trans ?_
        · norm_num at *; linarith only [e1, k, w, ap]
        · norm_num; linarith only [ap]
  · refine ⟨273 / 100, .inl rfl, .inl ?_⟩
    rcases le_total x (1 / 2 ^ 3) with g | g
    · have Y : Real.exp x ≤ 11332 / 10000 := exp_le' 8 (by norm_num) (by push_cast; norm_num at g; linarith only [g]) (by norm_num) (by norm_num)
      refine (B (v := (1 / 16 + 1 / 2 ^ 13) / 2 ^ 53 * a) ?_ (by positivity) Y).trans ?_
      · norm_num at *; linarith only [e1, h]
      · norm_num; linarith only [ap]
    · have l := lx 3 g
      push_cast at l
      have k := mul_le_mul_of_nonneg_left l ap.le
      refine (B (v := (1 / 100) / 2 ^ 53 * a) ?_ (by positivity) X1).trans ?_
      · norm_num at *; linarith only [e2, k, h]
      · norm_num; linarith only [ap]

/-- **The slope for `x ≤ 1`**, and its size. -/
theorem p_slope (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ia sa x : Binary64} {rr : BitVec 32} (fa : Fin64 a) (a0' : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (fx : Fin64 x) (xp : 0 < val x) (x1 : val x ≤ 1) :
    val a * Real.exp (-val x) ≤ |slp false (val a) (val x)| ∧ 36 / 100 ≤ Real.exp (-val x) ∧ |slp false (val a) (val x)| ≤ 7 * val a ∧
    Fin64 (slopeT f K a ia sa x ((onePair (mS f a x).1 (mS f a x).2).1 + (onePair (mS f a x).1 (mS f a x).2).2) rr true false) ∧
    |val (slopeT f K a ia sa x ((onePair (mS f a x).1 (mS f a x).2).1 + (onePair (mS f a x).1 (mS f a x).2).2) rr true false) - slp false (val a) (val x)| ≤ 1 / 2 ^ 46 * |slp false (val a) (val x)| := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0'
  obtain ⟨g1, g2, m1, m2, m3, h, h0, h3, e, -, -⟩ := mS_ok f fa fx a0' a1 xp x1
  obtain ⟨p1, p2, p3, p4⟩ := onePair_near g1 g2 m3 (m2.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num)))
  obtain ⟨-, M0, M1, MG, G1, S⟩ := MS_facts ap a1 xp x1
  generalize onePair (mS f a x).1 (mS f a x).2 = r at *
  have N1 : |val r.1 + val r.2 - MS (val a) (val x)| ≤ 5 / 2 ^ 53 := by
    have := abs_add_le (val r.1 + val r.2 - (1 + (val (mS f a x).1 + val (mS f a x).2))) (1 + (val (mS f a x).1 + val (mS f a x).2) - MS (val a) (val x))
    rw [sub_add_sub_cancel] at this
    have k : (h + 635 / 10000) / 2 ^ 53 * val a ≤ 4 / 2 ^ 53 := (mul_le_mul (div_le_div_of_nonneg_right (by linarith only [h3] : _ ≤ (4 : ℝ)) (by positivity)) a1 ap.le (by positivity)).trans (by norm_num)
    refine this.trans ((add_le_add p3 (e.trans k)).trans (by norm_num))
  have q1 : |val r.2| ≤ 1 / 1000 := p4.trans (by norm_num)
  have q2 : |val r.1| ≤ 2 := by
    have := abs_le.1 (N1.trans (by norm_num : (5 : ℝ) / 2 ^ 53 ≤ 1 / 1000))
    rw [abs_le] at q1 ⊢; exact ⟨by linarith only [this.1, q1.2, M0], by linarith only [this.2, q1.1, M1]⟩
  have q3 : 1 / 2 ≤ val r.1 := by
    have := abs_le.1 (N1.trans (by norm_num : (5 : ℝ) / 2 ^ 53 ≤ 1 / 1000))
    rw [abs_le] at q1; linarith only [this.1, q1.2, M0]
  -- the slope's size
  have Gp := Real.Gamma_pos_of_pos (show 0 < val a + 1 by linarith only [ap])
  have R := SC.c_range Small.sc_ok (t := 4 * val a - 2) (by linarith only [ap]) (by linarith only [a1])
  have N := SC.norm Small.sc_ok (t := 4 * val a - 2) (by linarith only [ap]) (by linarith only [a1])
  rw [show (2 + (4 * val a - 2)) / 4 = val a by ring] at N
  have G4 : 1 / Real.Gamma (val a + 1) ≤ 4 := by
    rw [div_le_iff₀ Gp]
    have n := (abs_le.1 N).1
    have m := mul_le_mul_of_nonneg_right R.2 Gp.le
    norm_num at n; linarith only [n, m, a1]
  have X := Real.exp_pos (-val x)
  have X1 : Real.exp (-val x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [xp])
  have X2 : 36 / 100 ≤ Real.exp (-val x) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by linarith only [x1] : -1 ≤ -val x))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]; linarith only [Real.exp_one_lt_d9]
  have S1 : val a * Real.exp (-val x) ≤ |slp false (val a) (val x)| := by
    have Mp : 0 < MS (val a) (val x) := by linarith only [M0]
    refine le_of_mul_le_mul_right ?_ Mp
    rw [S, mul_comm]; exact mul_le_mul_of_nonneg_right MG (mul_pos ap X).le
  have S2 : |slp false (val a) (val x)| ≤ 7 * val a := by
    have k1 : 1 / Real.Gamma (val a + 1) * (val a * Real.exp (-val x)) ≤ 4 * (val a * 1) := mul_le_mul G4 (mul_le_mul_of_nonneg_left X1 ap.le) (mul_pos ap X).le (by norm_num)
    rw [← S] at k1
    have := mul_le_mul_of_nonneg_left M0 (abs_nonneg (slp false (val a) (val x)))
    linarith only [k1, this, ap]
  -- the slope
  obtain ⟨f1, -, e1⟩ := op_add p1 p2 ((abs_add_le _ _).trans ((add_le_add q2 q1).trans (by norm_num)))
  have F : |val (r.1 + r.2) - Real.exp (wS false (val a) (val x)) * pqR false (val a) (val x)| ≤ 1 / 2 ^ 48 * (Real.exp (wS false (val a) (val x)) * pqR false (val a) (val x)) := by
    simp only [wS, pqR, Bool.false_eq_true, ite_false]
    change |_ - MS (val a) (val x)| ≤ _ * MS (val a) (val x)
    have := abs_add_le (val (r.1 + r.2) - (val r.1 + val r.2)) (val r.1 + val r.2 - MS (val a) (val x))
    rw [sub_add_sub_cancel] at this
    have k := (abs_add_le _ _).trans (add_le_add q2 q1)
    have n2 := N1
    norm_num at *; linarith only [this, e1, k, n2, M0]
  obtain ⟨gf, ge⟩ := slopeT_small f hK (ia := ia) (sa := sa) (r := rr) false fa a0' a1 fx xp (fun _ => x1) f1 F
    (by simp only [wS, pqR, Bool.false_eq_true, ite_false]; change _ ≤ MS (val a) (val x); exact le_trans (by norm_num) M0)
    (by simp only [wS, pqR, Bool.false_eq_true, ite_false]; change MS (val a) (val x) ≤ _; linarith only [M1])
  exact ⟨S1, X2, S2, gf, ge⟩

/-- **The residual for `x ≤ 1`, `a ≥ 2^-40`.** -/
theorem p_good (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ia sa x E El vh vl : Binary64} {rr : BitVec 32} (fa : Fin64 a) (a0 : 1 / 2 ^ 40 ≤ val a) (a1 : val a ≤ 1) (fx : Fin64 x) (x0 : 1 / 2 ^ 1090 ≤ val x) (x1 : val x ≤ 1)
    (HE : ENear E El (-(val a * Real.log (val x)))) (HA : |val E + val El - -(val a * Real.log (val x))| ≤ 1 / 2 ^ 57 * val a)
    (fh : Fin64 vh) (fl : Fin64 vl) (v0 : 1 / 2 ^ 1074 ≤ val vh) (v1 : val vh ≤ 4) (l1 : |val vl| ≤ 101 / 100 / 2 ^ 53 * val vh) (l0 : val vh < 1 / 2 ^ 460 → val vl = 0) :
    RGood false (val a) (val x) (val vh + val vl) (logRT f GammaInc.F64.Data.T E El (onePair (mS f a x).1 (mS f a x).2).1 (onePair (mS f a x).1 (mS f a x).2).2 vh vl)
      (slopeT f K a ia sa x ((onePair (mS f a x).1 (mS f a x).2).1 + (onePair (mS f a x).1 (mS f a x).2).2) rr true false) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have a0' : 1 / 2 ^ 460 ≤ val a := le_trans (by norm_num) a0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨g1, g2, m1, m2, m3, h, h0, h3, e, b1, b2⟩ := mS_ok f fa fx a0' a1 xp x1
  obtain ⟨p1, p2, p3, p4⟩ := onePair_near g1 g2 m3 (m2.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num)))
  obtain ⟨-, M0, M1, MG, G1, S⟩ := MS_facts ap a1 xp x1
  have T0 := p_slope f hK (ia := ia) (sa := sa) (rr := rr) fa a0' a1 fx xp x1
  generalize onePair (mS f a x).1 (mS f a x).2 = r at *
  have eF : igamma (val a) (val x) = MS (val a) (val x) * Real.exp (-(-(val a * Real.log (val x)))) := by
    unfold MS; rw [mul_right_comm, ← Real.exp_add]; simp
  have N1 : |val r.1 + val r.2 - MS (val a) (val x)| ≤ (h + 725 / 10000) / 2 ^ 53 * val a := by
    have := abs_add_le (val r.1 + val r.2 - (1 + (val (mS f a x).1 + val (mS f a x).2))) (1 + (val (mS f a x).1 + val (mS f a x).2) - MS (val a) (val x))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add p3 e).trans ?_)
    have : (1 : ℝ) / 2 ^ 100 ≤ 9 / 1000 / 2 ^ 53 * val a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity))
    have e3 : (h + 725 / 10000) / 2 ^ 53 * val a = (h + 635 / 10000) / 2 ^ 53 * val a + 9 / 1000 / 2 ^ 53 * val a := by ring
    rw [e3]; linarith only [this]
  have N2 : (h + 725 / 10000) / 2 ^ 53 * val a ≤ 4 / 2 ^ 53 := (mul_le_mul (div_le_div_of_nonneg_right (by linarith only [h3] : _ ≤ (4 : ℝ)) (by positivity)) a1 ap.le (by positivity)).trans (by norm_num)
  have L2 : -Real.log (val x) ≤ 756 := by
    have h := Real.log_le_log (by positivity) x0
    rw [one_div, Real.log_inv, Real.log_pow] at h
    push_cast at h; linarith only [h, Real.log_two_lt_d9]
  have W0 : 0 ≤ -(val a * Real.log (val x)) := by
    have := mul_nonneg ap.le (neg_nonneg.2 (Real.log_nonpos xp.le x1)); linarith only [this]
  have eW : -(val a * Real.log (val x)) = val a * -Real.log (val x) := by ring
  have W1 : -(val a * Real.log (val x)) ≤ 756 := by
    have k := mul_le_mul a1 L2 (neg_nonneg.2 (Real.log_nonpos xp.le x1)) (by norm_num); rw [eW]; linarith only [k]
  obtain ⟨κ, hκ, C⟩ := c_sm (e := |val E + val El - -(val a * Real.log (val x))|) a0 xp x1 rfl L2 HA (by have := HE.sum; rw [eW] at this ⊢; exact this)
  rw [← eW] at C
  have Kb : 1001 / 1000 * ((h + 725 / 10000) / 2 ^ 53 * val a) * Real.exp (val x) ≤ κ / 2 ^ 53 * val a := by
    have : 1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ κ := by rcases hκ with k | ⟨k, k'⟩ <;> rw [k]; exacts [b1, b2 k']
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 53)) ap.le
    refine le_trans (le_of_eq ?_) this; ring
  have E0 := abs_nonneg (val E + val El - -(val a * Real.log (val x)))
  have Mp : 0 < MS (val a) (val x) := by linarith only [M0]
  have N0 : 0 ≤ (h + 725 / 10000) / 2 ^ 53 * val a := by positivity
  have T := fun {c : ℝ} (c0 : 0 ≤ c) (hc : (|val E + val El - -(val a * Real.log (val x))| + c) * Real.exp (val x) ≤ (286 / 100 - κ) / 2 ^ 53 * val a) =>
    tot_sm (c := c) Mp MG G1 S Kb (by positivity) hc (by linarith only [E0, c0])
  have q1 : |val r.2| ≤ 1 / 1000 := p4.trans (by norm_num)
  have q2 : |val r.1| ≤ 2 := by
    have := abs_le.1 (N1.trans (N2.trans (by norm_num : (4 : ℝ) / 2 ^ 53 ≤ 1 / 1000)))
    rw [abs_le] at q1 ⊢; exact ⟨by linarith only [this.1, q1.2, M0], by linarith only [this.2, q1.1, M1]⟩
  have q3 : 1 / 2 ≤ val r.1 := by
    have := abs_le.1 (N1.trans (N2.trans (by norm_num : (4 : ℝ) / 2 ^ 53 ≤ 1 / 1000)))
    rw [abs_le] at q1; linarith only [this.1, q1.2, M0]
  have dM : (h + 725 / 10000) / 2 ^ 53 * val a / MS (val a) (val x) * MS (val a) (val x) = (h + 725 / 10000) / 2 ^ 53 * val a := div_mul_cancel₀ _ Mp.ne'
  have V : 0 < val vh + val vl := by
    have v : 0 < val vh := lt_of_lt_of_le (by positivity) v0
    have := (abs_le.1 l1).1; norm_num at this; linarith only [this, v]
  obtain ⟨S1', X2, S2', gf, ge⟩ := T0
  have S1 : 1 / 2 ^ 800 ≤ |slp false (val a) (val x)| := le_trans (le_trans (by norm_num) (mul_le_mul a0 X2 (by norm_num) ap.le)) S1'
  have S2 : |slp false (val a) (val x)| ≤ 7 := by linarith only [S2', a1]
  refine logRT_good f Cert.Rows.log_ok (M := MS (val a) (val x)) (W := -(val a * Real.log (val x))) (δ := (h + 725 / 10000) / 2 ^ 53 * val a / MS (val a) (val x)) (εv := 0) HE.fE HE.fl p1 p2 fh fl
    (by rw [abs_of_pos (by linarith only [q3] : 0 < val r.1)]; linarith only [q1, q3]) (q2.trans (by norm_num)) v0 v1 l1 l0 eF (le_trans (by norm_num) M0) (M1.trans (by norm_num)) W0 (W1.trans (by norm_num))
    (by rw [dM]; exact N1) ?_ le_rfl ?_ (HE.lo.trans (mul_le_mul_of_nonneg_right (by norm_num) W0)) V (by rw [div_self V.ne', Real.log_one, abs_zero]) (by positivity) S1 ?_ (.inl ?_) gf ge
  · rw [div_le_iff₀ Mp]; refine N2.trans ?_; norm_num; linarith only [M0]
  · refine HA.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num))
  · rw [show 1001 / 1000 * ((h + 725 / 10000) / 2 ^ 53 * val a / MS (val a) (val x)) = 1001 / 1000 * ((h + 725 / 10000) / 2 ^ 53 * val a) / MS (val a) (val x) by ring, add_zero]
    rcases C with C | ⟨w, C⟩
    · exact .inl (T (by positivity) C)
    · exact .inr ⟨w, T (by positivity) C⟩
  · refine (scS_le (n := 7) xp S2 (by rw [abs_of_pos ap]; linarith only [a1]) (by linarith only [x1]) (by norm_num)).trans (by norm_num)

end Mathri.Special.GammaIncInv.F64
