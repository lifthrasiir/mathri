/-
The series of `e^M - 1` for a binary32 `M` (`Mathri.Special.Logaddexp.F32.nearB`): `M²/2` is exact
(`sq_exact`), and the rest is within `(5/8)·2^-53·|M|³` (`tail_spec`).
-/
module

public import Mathri.Special.Logaddexp.F32.P0.NearA
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The square of a binary32 value, and half of it, are exact in binary64. -/
theorem sq_exact {M : Binary64} (fM : Fin64 M) (g : F32.OnGrid (val M)) (h : |val M| ≤ 1) :
    Fin64 (M * M) ∧ val (M * M) = val M ^ 2 ∧ Fin64 (M * M * d64 wHalf) ∧
      val (M * M * d64 wHalf) = val M ^ 2 / 2 := by
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hb : |val M * val M| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul h h (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have f := mul_fin fM fM (big64 (hb.trans (by norm_num)))
  obtain ⟨n, e, hn, hn', he⟩ := g
  have hnn : |n * n| < 2 ^ 53 := by
    rw [abs_mul]
    calc |n| * |n| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hn' hn' (abs_nonneg _) (abs_nonneg _)
      _ ≤ 2 ^ 53 := by norm_num
  have v : val (M * M) = val M ^ 2 := by
    rw [pow_two]
    refine mul_exact f ?_
    rw [hn, show (n : ℝ) * 2 ^ e * (n * 2 ^ e) = ((n * n : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
    exact onGrid_of_int _ _ hnn (by omega)
  have hb2 : |val (M * M) * val (d64 wHalf)| ≤ 1 := by
    rw [v, show val (d64 wHalf) = _ from vh, pow_two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hb]
  have f2 := mul_fin f fh (big64 (hb2.trans (by norm_num)))
  refine ⟨f, v, f2, ?_⟩
  rw [mul_exact f2, v, show val (d64 wHalf) = _ from vh]
  · ring
  · rw [v, show val (d64 wHalf) = _ from vh, hn,
      show ((n : ℝ) * 2 ^ e) ^ 2 * (1 / 2) = ((n * n : ℤ) : ℝ) * 2 ^ (e + e + -1) by
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; push_cast; norm_num; ring]
    exact onGrid_of_int _ _ hnn (by omega)

/-- One step `c + x·y` of Horner's rule. -/
private theorem horner_step {M : Binary64} (fM : Fin64 M) (h : |val M| ≤ 1 / 2 ^ 13) (c y : Binary64)
    (C Y e d : ℝ) (fc : Fin64 c) (fy : Fin64 y) (hc : |val c - C| ≤ d) (hd : d ≤ 1 / 2 ^ 56)
    (hC : |C| ≤ 1 / 6) (hy : |val y - Y| ≤ e) (he : e ≤ 1 / 2 ^ 50) (hY : |Y| ≤ 1 / 5) :
    Fin64 (c + M * y) ∧
      |val (c + M * y) - (C + val M * Y)| ≤ 1 / 2 ^ 53 * |C| + d + 1 / 2 ^ 61 := by
  have t60 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set x := val M with hx
  have b0 : |x * val y| ≤ 1 / 2 ^ 13 * (1 / 4) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub (val y) Y
    exact mul_le_mul h (by linarith only [this, hy, he, hY]) (abs_nonneg _) (by norm_num)
  obtain ⟨fp, -, hp⟩ := op_mul fM fy (big1000 (b0.trans (by norm_num)))
  rw [← hx] at hp
  have b1 : |x * (val y - Y)| ≤ 1 / 2 ^ 13 * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul h (hy.trans he) (abs_nonneg _) (by norm_num)
  have b2 : |val (M * y) - x * Y| ≤ 1 / 2 ^ 62 + 1 / 2 ^ 64 := by
    have := abs_sub_le (val (M * y)) (x * val y) (x * Y)
    rw [← mul_sub] at this
    linarith only [this, hp, b0, b1, t60]
  have b3 : |x * Y| ≤ 1 / 2 ^ 13 * (1 / 5) := by
    rw [abs_mul]; exact mul_le_mul h hY (abs_nonneg _) (by norm_num)
  obtain ⟨g1, g2⟩ := abs_le.1 b2
  obtain ⟨g3, g4⟩ := abs_le.1 hc
  obtain ⟨g5, g6⟩ := abs_le.1 b3
  obtain ⟨g7, g8⟩ := abs_le.1 (le_refl |C|)
  have b4 : |val c + val (M * y)| ≤ |C| + 1 / 2 ^ 15 := by
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, g4, g5, g6, g7, g8, hd]
  obtain ⟨fr, -, hr⟩ := op_add fc fp (big1000 (by linarith only [b4, hC]))
  refine ⟨fr, ?_⟩
  obtain ⟨k1, k2⟩ := abs_le.1 hr
  rw [abs_le]; constructor <;> linarith only [k1, k2, b4, g1, g2, g3, g4, t60]

/-- The series of `e^M - 1` past `M + M²/2`: `M³·P`. -/
theorem tail_spec {M : Binary64} (fM : Fin64 M) (h : |val M| ≤ 1 / 2 ^ 13)
    (hl : 1 / 2 ^ 149 ≤ |val M|) (fs : Fin64 (M * M)) (vs : val (M * M) = val M ^ 2) :
    ∃ q : Binary64, q = (M * M) * M * (d64 wC3 + M * (d64 wC4 + M * (d64 wC5 + M * d64 wC6))) ∧
      Fin64 q ∧ |val q| ≤ |val M| ^ 3 / 5 ∧
      |val q - (Real.exp (val M) - 1 - val M - val M ^ 2 / 2)| ≤ |val M| ^ 3 * (5 / 8) / 2 ^ 53 := by
  obtain ⟨f3, v3⟩ := of_decodes (w := wC3) (q := 6004799503160661 / 36028797018963968)
    (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wC4) (q := 6004799503160661 / 144115188075855872)
    (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := wC5) (q := 4803839602528529 / 576460752303423488)
    (by decide +kernel)
  obtain ⟨f6, v6⟩ := of_decodes (w := wC6) (q := 6405119470038039 / 4611686018427387904)
    (by decide +kernel)
  push_cast at v3 v4 v5 v6
  have t60 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set x := val M with hx
  have step := horner_step fM h
  rw [← hx] at step
  have w3 : |val (d64 wC3) - 1 / 6| ≤ 34 / 100 / 2 ^ 55 := by
    rw [show val (d64 wC3) = _ from v3]; norm_num [abs_le]
  have w4 : |val (d64 wC4) - 1 / 24| ≤ 1 / 2 ^ 57 := by
    rw [show val (d64 wC4) = _ from v4]; norm_num [abs_le]
  have w5 : |val (d64 wC5) - 1 / 120| ≤ 1 / 2 ^ 57 := by
    rw [show val (d64 wC5) = _ from v5]; norm_num [abs_le]
  have w6 : |val (d64 wC6) - 1 / 720| ≤ 1 / 2 ^ 57 := by
    rw [show val (d64 wC6) = _ from v6]; norm_num [abs_le]
  obtain ⟨x1, x2⟩ := abs_le.1 h
  -- the values of Horner's rule
  have xy : ∀ Y : ℝ, |Y| ≤ 1 / 5 → |x * Y| ≤ 1 / 2 ^ 13 * (1 / 5) := fun Y hY => by
    rw [abs_mul]; exact mul_le_mul h hY (abs_nonneg _) (by norm_num)
  have Y5 : |1 / 120 + x * (1 / 720)| ≤ 1 / 5 := by
    rw [abs_le]; constructor <;> linarith only [x1, x2]
  have Y4 : |1 / 24 + x * (1 / 120 + x * (1 / 720))| ≤ 1 / 5 := by
    obtain ⟨g1, g2⟩ := abs_le.1 (xy _ Y5)
    rw [abs_le]; constructor <;> linarith only [g1, g2]
  obtain ⟨g1, g2⟩ := abs_le.1 (xy _ Y4)
  have cn : ∀ n : ℝ, 6 ≤ n → |1 / n| ≤ 1 / 6 := fun n hn => by
    rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) hn
  obtain ⟨k5, z5⟩ := step _ _ (1 / 120) (1 / 720) (1 / 2 ^ 57) _ f5 f6 w5 (by norm_num) (cn _ (by norm_num)) w6
    (by norm_num) (by norm_num [abs_le])
  obtain ⟨k4, z4⟩ := step _ _ (1 / 24) _ _ _ f4 k5 w4 (by norm_num) (cn _ (by norm_num)) z5
    (by norm_num [abs_of_pos]) Y5
  obtain ⟨k3, z3⟩ := step _ _ (1 / 6) _ _ _ f3 k4 w3 (by norm_num) (cn _ (by norm_num)) z4
    (by norm_num [abs_of_pos]) Y4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at z3
  set P := 1 / 6 + x * (1 / 24 + x * (1 / 120 + x * (1 / 720))) with hP
  set y3 := d64 wC3 + M * (d64 wC4 + M * (d64 wC5 + M * d64 wC6))
  refine ⟨_, rfl, ?_⟩
  -- the cube
  obtain ⟨a, ha⟩ : ∃ a, a = |x| := ⟨_, rfl⟩
  rw [← ha] at h hl ⊢
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) hl
  have a3 : 0 < a ^ 3 := by positivity
  have a3' : a ^ 3 ≤ 1 / 2 ^ 39 := by
    have := pow_le_pow_left₀ a0.le h 3
    refine this.trans (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ a ^ 3 / 2 ^ 120 := by
    have h1 := pow_le_pow_left₀ (by positivity) hl 3
    have h2 : (1 : ℝ) / 2 ^ 1000 ≤ (1 / 2 ^ 149) ^ 3 / 2 ^ 120 := by
      rw [div_pow, one_pow, ← pow_mul, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h2.trans (div_le_div_of_nonneg_right h1 (by positivity))
  have hc3 : |val (M * M) * val M| = a ^ 3 := by rw [vs, ← hx, ← pow_succ, abs_pow, ha]
  obtain ⟨fc, -, hc⟩ := op_mul fs fM (big1000 (by rw [hc3]; exact a3'.trans (by norm_num)))
  rw [hc3, vs, ← hx, ← pow_succ] at hc
  norm_num only at hc
  set c := M * M * M
  have tc : |val c - x ^ 3| ≤ a ^ 3 * (1 + 1 / 2 ^ 40) / 2 ^ 53 := by linarith only [hc, tiny, a3]
  have xa : |x ^ 3| = a ^ 3 := by rw [abs_pow, ha]
  have ca : |val c| ≤ a ^ 3 * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub (val c) (x ^ 3)
    rw [xa] at this
    linarith only [this, tc, a3]
  have Pa : |P| ≤ 17 / 100 := by rw [abs_le]; constructor <;> linarith only [g1, g2, hP]
  have ya : |val y3| ≤ 171 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val y3) P
    linarith only [this, z3, Pa]
  have cy : |val c * val y3| ≤ a ^ 3 * (172 / 1000) := by
    rw [abs_mul]
    refine (mul_le_mul ca ya (abs_nonneg _) (by positivity)).trans ?_
    linarith only [a3]
  obtain ⟨fq, -, hq⟩ := op_mul fc k3 (big1000 (by linarith only [cy, a3', a3]))
  refine ⟨fq, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (c * y3)) (val c * val y3)
    linarith only [this, hq, cy, tiny, a3]
  · have e1 : |val c * val y3 - x ^ 3 * P| ≤ a ^ 3 * (43 / 100) / 2 ^ 53 := by
      have e : val c * val y3 - x ^ 3 * P = val c * (val y3 - P) + (val c - x ^ 3) * P := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m1 := mul_le_mul ca z3 (abs_nonneg _) (by positivity)
      have m2 := mul_le_mul tc Pa (abs_nonneg _) (by positivity)
      linarith only [m1, m2, a3]
    have e2 : |Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 * P| ≤ a ^ 3 / 2 ^ 60 := by
      have hb := Real.exp_bound (x := x) (by rw [← ha]; exact h.trans (by norm_num)) (n := 7)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb
      rw [← ha] at hb
      have h4 : a ^ 7 ≤ a ^ 3 / 2 ^ 52 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0.le h 4) a3.le
        have e : a ^ 7 = a ^ 3 * a ^ 4 := by ring
        rw [e]; refine this.trans (le_of_eq ?_); norm_num; ring
      have e : Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 * P = Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 +
          x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) := by rw [hP]; ring
      rw [e]
      refine hb.trans ?_
      linarith only [h4, a3]
    have t1 := abs_sub_le (val (c * y3)) (val c * val y3) (x ^ 3 * P)
    have t2 := abs_sub_le (val (c * y3)) (x ^ 3 * P) (Real.exp x - 1 - x - x ^ 2 / 2)
    rw [abs_sub_comm (x ^ 3 * P)] at t2
    linarith only [t1, t2, e1, e2, hq, cy, tiny, a3]

end Mathri.Special.Logaddexp.F32
