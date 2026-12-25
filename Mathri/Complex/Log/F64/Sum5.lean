/-
The sum of five binary64 values by `n` passes of 2Sum and one plain sum (`sum5F n`): a pass keeps
the sum and leaves in the first four values only errors, `2^-49` of what they were and `2^-52` of the
sum (`pass5`). So the result is within `2^-53 (1 + 2^-40)` of the sum `T`, relatively, but for
`2^-(49 n + 48)` of the terms (`sum5F_near`), whatever cancels.
-/
module

public import Mathri.Complex.Log.Sum3
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64

/-- `q1 + … + q5` by `n` passes. -/
def sum5F : ℕ → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64
  | 0, q1, q2, q3, q4, q5 => q5 + (((q1 + q2) + q3) + q4)
  | n + 1, q1, q2, q3, q4, q5 =>
    let a := t2s q1 q2
    let b := t2s a.1 q3
    let c := t2s b.1 q4
    let d := t2s c.1 q5
    sum5F n a.2 b.2 c.2 d.2 d.1

/-- 2Sum: the sum and the error, bound innermost. -/
def t2sLet {Γ : List Ty} {t : Ty} (s bb lo : String) (a b : Var Γ .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .let_ s (.add64 (.var a) (.var b)) <|
  .let_ bb (.sub64 (v# 0) (.var a.succ)) <|
  .let_ lo (.add64 (.sub64 (.var a.succ.succ) (.sub64 (v# 1) (v# 0)))
    (.sub64 (.var b.succ.succ) (v# 0))) k

/-- `sum5F n` on the parameters `q1`, …, `q5`: each pass a function that calls the next. -/
def sum5IR : ℕ → Exp [.f64, .f64, .f64, .f64, .f64] .f64
  | 0 =>
    .note (.rem "after the passes, add from the smallest term up to the largest") <|
    .add64 (v# 0) (.add64 (.add64 (.add64 (v# 4) (v# 3)) (v# 2)) (v# 1))
  | n + 1 =>
    -- `[a.2, _, a.1, q5, q4, q3, q2, q1]`, and so on
    .note (.rem "one pass of 2Sum over q1..q5: the sum d and the four errors, unchanged in total") <|
    t2sLet "a" "a_bb" "a_lo" (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) <|
    t2sLet "b" "b_bb" "b_lo" (.succ (.succ .zero)) (.succ (.succ (.succ (.succ (.succ .zero))))) <|
    t2sLet "c" "c_bb" "c_lo" (.succ (.succ .zero))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) <|
    t2sLet "d" "d_bb" "d_lo" (.succ (.succ .zero))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) <|
    .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["q1", "q2", "q3", "q4", "q5"])
      s!"clog_sum5_{n}" .hot (sum5IR n)
      (.tcons (v# 9) (.tcons (v# 6) (.tcons (v# 3) (.tcons (v# 0) (.tcons (v# 2) .tnil)))))

theorem sum5IR_eval (n : ℕ) : ∀ q1 q2 q3 q4 q5 : Binary64,
    (sum5IR n).eval (.cons q5 (.cons q4 (.cons q3 (.cons q2 (.cons q1 .nil))))) =
      sum5F n q1 q2 q3 q4 q5 := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro q1 q2 q3 q4 q5
    let a := t2s q1 q2
    let b := t2s a.1 q3
    let c := t2s b.1 q4
    let d := t2s c.1 q5
    exact ih a.2 b.2 c.2 d.2 d.1

/-- A call of `sum5IR`. -/
def sum5E {Γ : List Ty} (n : ℕ) (q1 q2 q3 q4 q5 : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["q1", "q2", "q3", "q4", "q5"])
      s!"clog_sum5_{n}" .hot (sum5IR n)
    (.tcons q1 (.tcons q2 (.tcons q3 (.tcons q4 (.tcons q5 .tnil)))))

theorem sum5E_eval {Γ : List Ty} (n : ℕ) (q1 q2 q3 q4 q5 : Exp Γ .f64) (ρ : Env Γ) :
    (sum5E n q1 q2 q3 q4 q5).eval ρ =
      sum5F n (q1.eval ρ) (q2.eval ρ) (q3.eval ρ) (q4.eval ρ) (q5.eval ρ) :=
  sum5IR_eval n _ _ _ _ _

/-! ## The error -/

set_option exponentiation.threshold 2000

/-- `2^-1075`, half the least subnormal. -/
noncomputable def halfSub : ℝ := 2 ^ (-1075 : ℤ)

/-- One rounding. -/
theorem rn_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + halfSub := by
  have h := roundAt_err z
  rw [u_eq] at h
  exact h.trans (le_of_eq (by unfold halfSub; norm_num))

theorem halfSub_facts :
    0 < halfSub ∧ halfSub ≤ 1 / 2 ^ 1000 ∧ (2 : ℝ) ^ (-1074 : ℤ) = 2 * halfSub := by
  refine ⟨two_zpow_pos _, η_le', ?_⟩
  show (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ)
  rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]

/-- 2Sum within `2^21`. -/
private theorem t2s_near {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 21)
    (hb : |val b| ≤ 2 ^ 21) :
    Fin64 (t2s a b).1 ∧ Fin64 (t2s a b).2 ∧ val (t2s a b).1 + val (t2s a b).2 = val a + val b ∧
      |val (t2s a b).2| ≤ 1 / 2 ^ 53 * |val a + val b| := by
  obtain ⟨f1, f2, v1, s1⟩ := t2s_spec fa fb (ha.trans (by norm_num)) (hb.trans (by norm_num))
  have r := add_rel (onGrid_val fa) (onGrid_val fb)
  rw [← v1] at r
  refine ⟨f1, f2, s1, ?_⟩
  rwa [show val (t2s a b).2 = -(val (t2s a b).1 - (val a + val b)) by linarith only [s1], abs_neg]

/-- The size of the errors of a pass, on reals. -/
private theorem pass_real {q1 q2 q3 q4 q5 e1 e2 e3 e4 s1 s2 s3 : ℝ}
    (h1 : s1 + e1 = q1 + q2) (h2 : s2 + e2 = s1 + q3) (h3 : s3 + e3 = s2 + q4)
    (b1 : |e1| ≤ 1 / 2 ^ 53 * |q1 + q2|) (b2 : |e2| ≤ 1 / 2 ^ 53 * |s1 + q3|)
    (b3 : |e3| ≤ 1 / 2 ^ 53 * |s2 + q4|) (b4 : |e4| ≤ 1 / 2 ^ 53 * |s3 + q5|) :
    |s1| ≤ 2 * (|q1| + |q2| + |q3| + |q4|) ∧ |s2| ≤ 2 * (|q1| + |q2| + |q3| + |q4|) ∧
      |s3| ≤ 2 * (|q1| + |q2| + |q3| + |q4|) ∧
    |e1| + |e2| + |e3| + |e4| ≤ 1 / 2 ^ 49 * (|q1| + |q2| + |q3| + |q4|) +
      1 / 2 ^ 52 * |q1 + q2 + q3 + q4 + q5| := by
  have t1 := abs_add_le q1 q2
  have t2 := abs_add_le s1 q3
  have t3 := abs_add_le s2 q4
  have p1 := abs_nonneg q1
  have p2 := abs_nonneg q2
  have p3 := abs_nonneg q3
  have p4 := abs_nonneg q4
  have g1 := abs_sub (q1 + q2) e1
  rw [show q1 + q2 - e1 = s1 by linarith only [h1]] at g1
  have g2 := abs_sub (s1 + q3) e2
  rw [show s1 + q3 - e2 = s2 by linarith only [h2]] at g2
  have g3 := abs_sub (s2 + q4) e3
  rw [show s2 + q4 - e3 = s3 by linarith only [h3]] at g3
  have i1 : |s1| ≤ 5 / 4 * (|q1| + |q2|) := by linarith only [g1, b1, t1, p1, p2]
  have i2 : |s2| ≤ 3 / 2 * (|q1| + |q2| + |q3|) := by linarith only [i1, g2, b2, t2, p1, p2, p3]
  have i3 : |s3| ≤ 2 * (|q1| + |q2| + |q3| + |q4|) := by
    linarith only [i2, g3, b3, t3, p1, p2, p3, p4]
  refine ⟨by linarith only [i1, p1, p2, p3, p4], by linarith only [i2, p1, p2, p3, p4], i3, ?_⟩
  -- the last partial sum is the whole but for the errors
  have e : s3 + q5 = (q1 + q2 + q3 + q4 + q5) - (e1 + (e2 + e3)) := by linarith only [h1, h2, h3]
  have g4 := abs_sub (q1 + q2 + q3 + q4 + q5) (e1 + (e2 + e3))
  rw [← e] at g4
  have g5 := abs_add_le e1 (e2 + e3)
  have g6 := abs_add_le e2 e3
  linarith only [b1, b2, b3, b4, t1, t2, t3, i1, i2, g4, g5, g6, p1, p2, p3, p4,
    abs_nonneg (q1 + q2 + q3 + q4 + q5)]

/-- The plain sum at the end. -/
private theorem sum5_zero {q1 q2 q3 q4 q5 : Binary64} (f1 : Fin64 q1) (f2 : Fin64 q2)
    (f3 : Fin64 q3) (f4 : Fin64 q4) (f5 : Fin64 q5) {S : ℝ}
    (hA : |val q1| + |val q2| + |val q3| + |val q4| ≤ S) (hS : S ≤ 2 ^ 20) (h5 : |val q5| ≤ 2 ^ 21) :
    Fin64 (sum5F 0 q1 q2 q3 q4 q5) ∧
      |val (sum5F 0 q1 q2 q3 q4 q5) - (val q1 + val q2 + val q3 + val q4 + val q5)| ≤
        1 / 2 ^ 53 * |val q1 + val q2 + val q3 + val q4 + val q5| + 1 / 2 ^ 48 * S := by
  have p1 := abs_nonneg (val q1)
  have p2 := abs_nonneg (val q2)
  have p3 := abs_nonneg (val q3)
  have p4 := abs_nonneg (val q4)
  have t1 := abs_add_le (val q1) (val q2)
  have big : (2 : ℝ) ^ 30 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g1, v1, -⟩ := op_add f1 f2 (by linarith only [t1, hA, hS, p3, p4, big])
  have r1 := add_rel (onGrid_val f1) (onGrid_val f2)
  rw [← v1] at r1
  have a1 := abs_sub_abs_le_abs_sub (val (q1 + q2)) (val q1 + val q2)
  have t2 := abs_add_le (val (q1 + q2)) (val q3)
  have i1 : |val (q1 + q2)| ≤ 2 * (|val q1| + |val q2|) := by linarith only [r1, a1, t1, p1, p2]
  obtain ⟨g2, v2, -⟩ := op_add g1 f3 (by linarith only [i1, t2, hA, hS, p1, p2, p3, p4, big])
  have r2 := add_rel (onGrid_val g1) (onGrid_val f3)
  rw [← v2] at r2
  have a2 := abs_sub_abs_le_abs_sub (val (q1 + q2 + q3)) (val (q1 + q2) + val q3)
  have t3 := abs_add_le (val (q1 + q2 + q3)) (val q4)
  have i2 : |val (q1 + q2 + q3)| ≤ 3 * (|val q1| + |val q2| + |val q3|) := by
    linarith only [r2, a2, t2, i1, p1, p2, p3]
  obtain ⟨g3, v3, -⟩ := op_add g2 f4 (by linarith only [i2, t3, hA, hS, p1, p2, p3, p4, big])
  have r3 := add_rel (onGrid_val g2) (onGrid_val f4)
  rw [← v3] at r3
  have a3 := abs_sub_abs_le_abs_sub (val (q1 + q2 + q3 + q4)) (val (q1 + q2 + q3) + val q4)
  have t4 := abs_add_le (val q5) (val (q1 + q2 + q3 + q4))
  have i3 : |val (q1 + q2 + q3 + q4)| ≤ 4 * S := by
    linarith only [r3, a3, t3, i2, hA, p1, p2, p3, p4]
  obtain ⟨g4, v4, -⟩ := op_add f5 g3 (by linarith only [i3, t4, hS, h5, big])
  have r4 := add_rel (onGrid_val f5) (onGrid_val g3)
  rw [← v4] at r4
  refine ⟨g4, ?_⟩
  change |val (q5 + (q1 + q2 + q3 + q4)) - _| ≤ _
  set T := val q1 + val q2 + val q3 + val q4 + val q5 with hT
  set G := val (q1 + q2 + q3 + q4)
  have hG : |G - (T - val q5)| ≤ 12 / 2 ^ 53 * S := by
    have e : G - (T - val q5) = (G - (val (q1 + q2 + q3) + val q4)) +
        ((val (q1 + q2 + q3) - (val (q1 + q2) + val q3)) + (val (q1 + q2) - (val q1 + val q2))) := by
      rw [hT]; ring
    have h1 := abs_add_le (G - (val (q1 + q2 + q3) + val q4))
      ((val (q1 + q2 + q3) - (val (q1 + q2) + val q3)) + (val (q1 + q2) - (val q1 + val q2)))
    have h2 := abs_add_le (val (q1 + q2 + q3) - (val (q1 + q2) + val q3))
      (val (q1 + q2) - (val q1 + val q2))
    rw [e]
    linarith only [h1, h2, r1, r2, r3, t1, t2, t3, i1, i2, hA, p1, p2, p3, p4]
  have h1 := abs_sub_le (val (q5 + (q1 + q2 + q3 + q4))) (val q5 + G) T
  have h2 := abs_sub_abs_le_abs_sub (val q5 + G) T
  rw [show val q5 + G - T = G - (T - val q5) by ring] at h1 h2
  have : 0 ≤ S := by linarith only [hA, p1, p2, p3, p4]
  linarith only [r4, h1, h2, hG, this]

/-- **The sum by `n` passes.** -/
theorem sum5F_near (n : ℕ) : ∀ {q1 q2 q3 q4 q5 : Binary64}, Fin64 q1 → Fin64 q2 → Fin64 q3 →
    Fin64 q4 → Fin64 q5 → ∀ {S T : ℝ}, |val q1| + |val q2| + |val q3| + |val q4| ≤ S → S ≤ 2 ^ 19 →
    |val q5| ≤ 2 ^ 21 → val q1 + val q2 + val q3 + val q4 + val q5 = T → |T| ≤ 2 ^ 19 →
    Fin64 (sum5F n q1 q2 q3 q4 q5) ∧ |val (sum5F n q1 q2 q3 q4 q5) - T| ≤
      (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T| + 1 / 2 ^ 48 * (1 / 2 ^ 49) ^ n * S := by
  -- the error of the last sum, in terms of the first four values before the last pass
  suffices H : ∀ (n : ℕ) {q1 q2 q3 q4 q5 : Binary64}, Fin64 q1 → Fin64 q2 → Fin64 q3 →
      Fin64 q4 → Fin64 q5 → ∀ {S T : ℝ},
      |val q1| + |val q2| + |val q3| + |val q4| ≤ S + 1 / 2 ^ 51 * |T| → 0 ≤ S → S ≤ 2 ^ 19 →
      |val q5| ≤ 2 ^ 21 → val q1 + val q2 + val q3 + val q4 + val q5 = T → |T| ≤ 2 ^ 19 →
      Fin64 (sum5F n q1 q2 q3 q4 q5) ∧ |val (sum5F n q1 q2 q3 q4 q5) - T| ≤
        (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T| + 1 / 2 ^ 48 * (1 / 2 ^ 49) ^ n * S by
    intro q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 S T hA hS h5 hT hTb
    have hS0 : 0 ≤ S := le_trans (by positivity) hA
    exact H n f1 f2 f3 f4 f5 (hA.trans (le_add_of_nonneg_right (by positivity))) hS0 hS h5 hT hTb
  clear n
  intro n
  induction n with
  | zero =>
    intro q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 S T hA hS0 hS h5 hT hTb
    have hT0 := abs_nonneg T
    obtain ⟨f, h⟩ := sum5_zero f1 f2 f3 f4 f5 hA (by linarith only [hS, hTb]) h5
    rw [hT] at h
    exact ⟨f, by rw [pow_zero, mul_one]; linarith only [h, hT0]⟩
  | succ n ih =>
    intro q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 S T hA hS0 hS h5 hT hTb
    have hT0 := abs_nonneg T
    have p1 := abs_nonneg (val q1)
    have p2 := abs_nonneg (val q2)
    have p3 := abs_nonneg (val q3)
    have p4 := abs_nonneg (val q4)
    have hA2 : |val q1| + |val q2| + |val q3| + |val q4| ≤ 2 ^ 20 := by
      linarith only [hA, hS, hTb, hT0]
    obtain ⟨a1, a2, as, ab⟩ := t2s_near f1 f2 (by linarith only [hA2, p2, p3, p4])
      (by linarith only [hA2, p1, p3, p4])
    -- the partial sums stay below twice the terms
    have ba : |val (t2s q1 q2).1| ≤ 5 / 4 * (|val q1| + |val q2|) := by
      have g1 := abs_sub (val q1 + val q2) (val (t2s q1 q2).2)
      rw [show val q1 + val q2 - val (t2s q1 q2).2 = val (t2s q1 q2).1 by linarith only [as]] at g1
      have := abs_add_le (val q1) (val q2)
      linarith only [g1, this, ab, p1, p2]
    obtain ⟨b1, b2, bs, bb⟩ := t2s_near a1 f3 (by linarith only [ba, hA2, p1, p2, p3, p4])
      (by linarith only [hA2, p1, p2, p4])
    have bc : |val (t2s (t2s q1 q2).1 q3).1| ≤ 3 / 2 * (|val q1| + |val q2| + |val q3|) := by
      have g1 := abs_sub (val (t2s q1 q2).1 + val q3) (val (t2s (t2s q1 q2).1 q3).2)
      rw [show val (t2s q1 q2).1 + val q3 - val (t2s (t2s q1 q2).1 q3).2 =
        val (t2s (t2s q1 q2).1 q3).1 by linarith only [bs]] at g1
      have := abs_add_le (val (t2s q1 q2).1) (val q3)
      linarith only [g1, this, bb, ba, p1, p2, p3]
    obtain ⟨c1, c2, cs, cb⟩ := t2s_near b1 f4 (by linarith only [bc, hA2, p1, p2, p3, p4])
      (by linarith only [hA2, p1, p2, p3])
    have bd : |val (t2s (t2s (t2s q1 q2).1 q3).1 q4).1| ≤
        2 * (|val q1| + |val q2| + |val q3| + |val q4|) := by
      have g1 := abs_sub (val (t2s (t2s q1 q2).1 q3).1 + val q4)
        (val (t2s (t2s (t2s q1 q2).1 q3).1 q4).2)
      rw [show val (t2s (t2s q1 q2).1 q3).1 + val q4 - val (t2s (t2s (t2s q1 q2).1 q3).1 q4).2 =
        val (t2s (t2s (t2s q1 q2).1 q3).1 q4).1 by linarith only [cs]] at g1
      have := abs_add_le (val (t2s (t2s q1 q2).1 q3).1) (val q4)
      linarith only [g1, this, cb, bc, p1, p2, p3, p4]
    obtain ⟨d1, d2, ds, db⟩ := t2s_near c1 f5 (by linarith only [bd, hA2]) h5
    obtain ⟨-, -, -, hE⟩ := pass_real as bs cs ab bb cb db
    rw [hT] at hE
    set e1 := val (t2s q1 q2).2
    set e2 := val (t2s (t2s q1 q2).1 q3).2
    set e3 := val (t2s (t2s (t2s q1 q2).1 q3).1 q4).2
    set e4 := val (t2s (t2s (t2s (t2s q1 q2).1 q3).1 q4).1 q5).2
    have hsum : e1 + e2 + e3 + e4 + val (t2s (t2s (t2s (t2s q1 q2).1 q3).1 q4).1 q5).1 = T := by
      linarith only [as, bs, cs, ds, hT]
    have hE' : |e1| + |e2| + |e3| + |e4| ≤ 1 / 2 ^ 49 * S + 1 / 2 ^ 51 * |T| := by
      linarith only [hE, hA, hT0]
    have hd : |val (t2s (t2s (t2s (t2s q1 q2).1 q3).1 q4).1 q5).1| ≤ 2 ^ 21 := by
      have e : val (t2s (t2s (t2s (t2s q1 q2).1 q3).1 q4).1 q5).1 =
          T - (e1 + (e2 + (e3 + e4))) := by linarith only [hsum]
      have g1 := abs_sub T (e1 + (e2 + (e3 + e4)))
      have g2 := abs_add_le e1 (e2 + (e3 + e4))
      have g3 := abs_add_le e2 (e3 + e4)
      have g4 := abs_add_le e3 e4
      rw [e]; linarith only [g1, g2, g3, g4, hE', hS, hTb, hT0]
    obtain ⟨f, h⟩ := ih a2 b2 c2 d2 d1 hE' (by positivity) (by linarith only [hS, hS0]) hd hsum hTb
    refine ⟨f, h.trans (le_of_eq ?_)⟩
    rw [pow_succ]; ring

end Mathri.Complex.Log
