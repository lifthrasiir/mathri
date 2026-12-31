/-
The arguments of the series for `a ≥ 1`: `y = 1 - 2(a - w)/(a - m)` (`yN_near`), exact where the slope is small, and `s = 4/a - 3` for
`a ≤ 2` (`s0_near`).
-/
module

public import Mathri.Special.F64.Plain
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Special.GammaInc.SmallArg
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- Rounding below `2^(53-n)`, by the grid of `2^-n`. -/
theorem rn_abs {w : ℝ} {n : ℕ} (hn : n ≤ 1000) (h : |w| * 2 ^ n ≤ 2 ^ 53) : |Model.roundAt fmt w - w| ≤ 1 / 2 ^ (n + 1) := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have hr := abs_sub_round (w * 2 ^ n)
  have hb : |round (w * 2 ^ n)| ≤ 2 ^ 53 := by
    replace h : |w * 2 ^ n| ≤ 2 ^ 53 := by rwa [abs_mul, abs_of_pos p]
    have k := abs_sub_abs_le_abs_sub ((round (w * 2 ^ n) : ℤ) : ℝ) (w * 2 ^ n)
    rw [abs_sub_comm] at k
    have k2 : ((|round (w * 2 ^ n)| : ℤ) : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith only [k, h, hr]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast k2)
  have hg := onGrid_of_int_le (round (w * 2 ^ n)) (-n) hb (by omega)
  refine (round_nearest hg w).trans ?_
  have e : (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 ^ n := by rw [zpow_neg, zpow_natCast, one_div]
  rw [e, show ((round (w * 2 ^ n) : ℤ) : ℝ) * (1 / 2 ^ n) - w = -(w * 2 ^ n - (round (w * 2 ^ n) : ℤ)) / 2 ^ n by field_simp; ring, abs_div, abs_neg, abs_of_pos p, pow_succ,
    div_le_div_iff₀ p (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr p.le]

private theorem one_ok : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this

/-- **`y = 1 - 2(a - w)/(a - m)`**: `Q` bounds the quotient, `R` is `M/(a - M)`; `a - w` is exact from `w = a/2` on. -/
theorem yN_near {a w m : Binary64} {M κ Q R e : ℝ} (fa : Fin64 a) (fw : Fin64 w) (fm : Fin64 m) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 600) (w0 : 0 ≤ val w)
    (w1 : val w ≤ val a) (mw : val m ≤ val w) (M0 : 0 ≤ M) (M1 : M ≤ val a / 3) (hm : |val m - M| ≤ κ / 2 ^ 53 * M + 1 / 2 ^ 1000) (κ0 : 0 ≤ κ) (κ2 : κ ≤ 2)
    (he : e = 1 ∨ e = 0 ∧ val a / 2 ≤ val w) (hQ : 2 * (val a - val w) ≤ Q * (val a - M)) (hR : M ≤ R * (val a - M)) (R1 : R ≤ 1 / 2) :
    let y := d64 4607182418800017408 - ((a - w) + (a - w)) / (a - m)
    Fin64 y ∧ |val y - (1 - 2 * (val a - val w) / (val a - M))| ≤ (Q * (e + 1 + κ * R + 1 / 50) + 3 / 2) / 2 ^ 53 ∧ ∃ k : ℤ, val y * 2 ^ 200 = k := by
  intro y
  have a0 : 0 < val a := by linarith only [a1]
  have e0 : 0 ≤ e := by rcases he with h | h; exacts [by rw [h]; norm_num, h.1.ge]
  have e1 : e ≤ 1 := by rcases he with h | h; exacts [h.le, by rw [h.1]; norm_num]
  have B : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * val a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have D0 : 2 / 3 * val a ≤ val a - M := by linarith only [M1]
  have Dp : 0 < val a - M := by linarith only [D0, a0]
  have R0 : 0 ≤ R := by by_contra h; have := mul_neg_of_neg_of_pos (not_le.1 h) Dp; linarith only [this, hR, M0]
  have Q0 : 0 ≤ Q := by by_contra h; have := mul_neg_of_neg_of_pos (not_le.1 h) Dp; linarith only [this, hQ, w1]
  -- the numerator
  have N0 : 0 ≤ val a - val w := by linarith only [w1]
  obtain ⟨f1, v1, r1⟩ := op_sub fa fw (by rw [abs_of_nonneg N0]; linarith only [w0, a2, B, a0])
  have n1 : |val (a - w) - (val a - val w)| ≤ (e + 1 / 1000) / 2 ^ 53 * (val a - val w) := by
    have p := mul_nonneg (by positivity : (0 : ℝ) ≤ (e + 1 / 1000) / 2 ^ 53) N0
    rcases he with h | ⟨h, h2⟩
    · rcases eq_or_lt_of_le N0 with z | z
      · rw [v1, ← z, roundAt_of_onGrid onGrid_zero, sub_self, abs_zero, mul_zero]
      · by_cases c : val a / 2 ≤ val w
        · rw [v1, sterbenz (onGrid_val fa) (onGrid_val fw) (by linarith only [c]) (by linarith only [w1, a0, w0]), sub_self, abs_zero]; exact p
        · rw [abs_of_pos z] at r1
          rw [h]; linarith only [r1, t, not_le.1 c, z, a0]
    · rw [v1, sterbenz (onGrid_val fa) (onGrid_val fw) (by linarith only [h2]) (by linarith only [w1, a0, w0]), sub_self, abs_zero]; exact p
  have n53 : (e + 1 / 1000) / 2 ^ 53 ≤ 1 / 2 ^ 52 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [e1]
  have n2 := abs_le.1 (n1.trans (mul_le_mul_of_nonneg_right n53 N0))
  have n3 : (0 : ℝ) < 1 - 1 / 2 ^ 52 := by norm_num
  have nn0 : 0 ≤ val (a - w) := by linarith only [n2.1, mul_nonneg n3.le N0]
  have nn1 : val (a - w) ≤ 2 * val a := by
    have k : (1 : ℝ) / 2 ^ 52 * (val a - val w) ≤ 1 * (val a - val w) := mul_le_mul_of_nonneg_right (by norm_num) N0
    linarith only [n2.2, k, w0]
  have g2 : OnGrid (val (a - w) + val (a - w)) := by
    have := onGrid_val f1
    rw [← two_mul]
    exact Mathri.F64.onGrid_two_mul this
  obtain ⟨f2, v2, -⟩ := op_add f1 f1 (by rw [abs_of_nonneg (by linarith only [nn0])]; linarith only [nn1, a2, B])
  rw [roundAt_of_onGrid g2] at v2
  -- the denominator
  have m1 := abs_le.1 hm
  have κM : κ / 2 ^ 53 * M ≤ 1 / 2 ^ 52 * M := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [κ2]) M0
  have M2 : (1 : ℝ) / 2 ^ 52 * M ≤ 1 / 1000 * val a := by
    have := mul_le_mul (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000) M1 M0 (by norm_num); linarith only [this, a0]
  have t2 : (1 : ℝ) / 2 ^ 900 * val a ≤ 1 / 1000 * val a := mul_le_mul_of_nonneg_right (by norm_num) a0.le
  obtain ⟨f3, -, r3⟩ := op_sub fa fm (by rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, κM, M2, t, t2, M0, M1, a2, B, a0])
  have d1 : |val (a - m) - (val a - M)| ≤ (1 + κ * R + 1 / 1000) / 2 ^ 53 * (val a - M) := by
    have k := abs_add_le (val (a - m) - (val a - val m)) (M - val m)
    rw [show val (a - m) - (val a - val m) + (M - val m) = val (a - m) - (val a - M) by ring, abs_sub_comm M] at k
    have k2 : |val a - val m| ≤ (1 + 1 / 10000) * (val a - M) := by
      have h : 1 / 2 ^ 52 * M ≤ 1 / 100000 * val a := by
        have := mul_le_mul (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100000) M1 M0 (by norm_num); linarith only [this, a0]
      have h' : (1 : ℝ) / 2 ^ 900 * val a ≤ 1 / 100000 * val a := mul_le_mul_of_nonneg_right (by norm_num) a0.le
      rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, κM, h, h', t, D0, a0]
    have k3 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ κ / 2 ^ 53)
    have k4 : (1 : ℝ) / 2 ^ 900 * val a ≤ 1 / 10000 / 2 ^ 53 * (val a - M) := by
      have := mul_le_mul_of_nonneg_left D0 (by positivity : (0 : ℝ) ≤ 1 / 10000 / 2 ^ 53)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10000 / 2 ^ 53 * (2 / 3)) a0.le
      linarith only [this, n]
    linarith only [k, r3, k2, hm, k3, k4, t, Dp]
  have nd : val (a - w) ≤ val (a - m) := by
    rw [v1, sub_val f3]; exact Model.roundAt_mono fmt (by linarith only [mw])
  generalize val a - M = D at *
  generalize val a - val w = N at *
  generalize hd : val (a - m) = d at *
  generalize val (a - w) = n at *
  have κR : κ * R ≤ 1 := by have := mul_le_mul κ2 R1 R0 (by norm_num); linarith only [this]
  have κR0 : 0 ≤ κ * R := mul_nonneg κ0 R0
  have d2 : (1 + κ * R + 1 / 1000) / 2 ^ 53 ≤ 1 / 2 ^ 51 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [κR]
  have d3 := abs_le.1 (d1.trans (mul_le_mul_of_nonneg_right d2 Dp.le))
  have dp : (1 - 1 / 2 ^ 51) * D ≤ d := by linarith only [d3.1]
  have d0 : 0 < d := lt_of_lt_of_le (mul_pos (by norm_num) Dp) dp
  -- the quotient
  set q := (n + n) / d with hq
  have q1 : |q - 2 * N / D| ≤ Q * (e + 1 + κ * R + 1 / 100) / 2 ^ 53 := by
    have E : q - 2 * N / D = (2 * (n - N) - 2 * N / D * (d - D)) / d := by
      have h : 2 * N / D * D = 2 * N := div_mul_cancel₀ _ Dp.ne'
      rw [hq, eq_div_iff d0.ne', sub_mul, div_mul_cancel₀ _ d0.ne']; linear_combination -h
    have s0 : 0 ≤ 2 * N / D := by positivity
    have s1 : 2 * N / D ≤ Q := by rw [div_le_iff₀ Dp]; exact hQ
    have sD : 2 * N / D * D = 2 * N := div_mul_cancel₀ _ Dp.ne'
    rw [E, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    have k := abs_sub (2 * (n - N)) (2 * N / D * (d - D))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg s0] at k
    have k2 := mul_le_mul_of_nonneg_left d1 s0
    have k3 : 2 * N / D * ((1 + κ * R + 1 / 1000) / 2 ^ 53 * D) = (1 + κ * R + 1 / 1000) / 2 ^ 53 * (2 * N) := by linear_combination (1 + κ * R + 1 / 1000) / 2 ^ 53 * sD
    rw [k3] at k2
    have k4 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (e + 1 + κ * R + 2 / 1000) / 2 ^ 53)
    have k5 := mul_le_mul_of_nonneg_left dp (by positivity : (0 : ℝ) ≤ Q * (e + 1 + κ * R + 1 / 100) / 2 ^ 53)
    have k6 : Q * D * ((e + 1 + κ * R + 2 / 1000) / 2 ^ 53) ≤ Q * D * ((e + 1 + κ * R + 1 / 100) / 2 ^ 53 * (1 - 1 / 2 ^ 51)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (e + 1 + κ * R + 1 / 100) * (1 / 2 ^ 51) ≤ 4 * (1 / 2 ^ 51) := mul_le_mul_of_nonneg_right (by linarith only [e1, κR]) (by positivity)
      have n : (4 : ℝ) * (1 / 2 ^ 51) ≤ 8 / 1000 := by norm_num
      linarith only [this, n]
    linarith only [k, n1, k2, k4, k5, k6]
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q2 : q ≤ 2 := by rw [hq, div_le_iff₀ d0]; linarith only [nd]
  obtain ⟨f4, v4⟩ := div_ok f2 f3 (by rw [hd]; exact d0.ne') (by rw [v2, hd, ← hq, abs_of_nonneg q0]; exact q2.trans (by norm_num))
  rw [v2, hd, ← hq] at v4
  have r4 := rn_abs (w := q) (n := 52) (by norm_num) (by rw [abs_of_nonneg q0]; norm_num; linarith only [q2])
  have t0 : 0 ≤ Model.roundAt fmt q := by have := Model.roundAt_mono fmt q0 .nearest; rwa [roundAt_of_onGrid onGrid_zero] at this
  have t1 : Model.roundAt fmt q ≤ 2 := by
    have g : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)
    have := Model.roundAt_mono fmt q2 .nearest; rwa [roundAt_of_onGrid g] at this
  have g4 := onGrid_roundAt q
  rw [← v4] at r4 t0 t1 g4
  have b1 : |1 - val ((a - w + (a - w)) / (a - m))| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [t0, t1]
  obtain ⟨f5, v5, -⟩ := op_sub one_ok.1 f4 (by rw [one_ok.2]; exact b1.trans (by norm_num))
  rw [one_ok.2] at v5
  have r5 := rn_abs (w := 1 - val ((a - w + (a - w)) / (a - m))) (n := 53) (by norm_num) (by linarith only [b1])
  rw [← v5] at r5
  change |val y - _| ≤ _ at r5
  refine ⟨f5, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := abs_le.1 r5
    obtain ⟨a3, a4⟩ := abs_le.1 r4
    obtain ⟨a5, a6⟩ := abs_le.1 q1
    have E : (Q * (e + 1 + κ * R + 1 / 50) + 3 / 2) / 2 ^ 53 = Q * (e + 1 + κ * R + 1 / 100) / 2 ^ 53 + 1 / 2 ^ 53 + 1 / 2 ^ 54 + Q / 100 / 2 ^ 53 := by ring
    have Qp : 0 ≤ Q / 100 / 2 ^ 53 := by positivity
    rw [E, abs_le]
    constructor <;> linarith only [a1, a2, a3, a4, a5, a6, Qp]
  · obtain ⟨k, hk⟩ := sub_grid (n := 4) g4 t0 (by norm_num)
    refine ⟨-k, ?_⟩
    change val y = _ at v5
    rw [v5, show 1 - val ((a - w + (a - w)) / (a - m)) = -(val ((a - w + (a - w)) / (a - m)) - ((4 : ℤ) : ℝ) / 4) by push_cast; ring, Model.roundAt_neg_nearest]
    push_cast at hk ⊢; rw [neg_mul, hk]

/-- **`s = 4/a - 3`** for `1 ≤ a ≤ 2`: `4 - 3a` is exact. -/
theorem s0_near {a ia : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (a2 : val a ≤ 2) (hi : val ia = Model.roundAt fmt (1 / val a)) :
    let s := (d64 4616189618054758400 - (a + a) - a) * ia
    Fin64 s ∧ |val s - (4 / val a - 3)| ≤ 3 / 2 ^ 54 ∧ ∃ k : ℤ, val s * 2 ^ 200 = k := by
  intro s
  have a0 : 0 < val a := by linarith only [a1]
  have four : Fin64 (d64 4616189618054758400) ∧ val (d64 4616189618054758400) = 4 := by
    have := of_decodes (w := 4616189618054758400) (q := 4) (by decide +kernel); push_cast at this; exact this
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fa) 0 (by rw [zpow_zero, abs_of_pos a0]; exact a1)
  have e52 : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
  rw [e52] at hm
  have m1 : (2 : ℤ) ^ 52 ≤ m := by
    have : (2 : ℝ) ^ 52 ≤ m := by rw [hm] at a1; linarith only [a1]
    exact_mod_cast this
  have m2 : m ≤ 2 ^ 53 := by
    have : (m : ℝ) ≤ 2 ^ 53 := by rw [hm] at a2; linarith only [a2]
    exact_mod_cast this
  have G : ∀ n : ℤ, |n| ≤ 2 ^ 53 → OnGrid ((n : ℝ) * (1 / 2 ^ 52)) := fun n h => by
    have := onGrid_of_int_le n (-52) h (by norm_num)
    rwa [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at this
  obtain ⟨f1, v1, -⟩ := op_add fa fa (by rw [abs_of_pos (by linarith only [a0])]; exact le_trans (by linarith only [a2]) (by norm_num : (4 : ℝ) ≤ 2 ^ 1000))
  rw [roundAt_of_onGrid (by rw [← two_mul]; exact Mathri.F64.onGrid_two_mul (onGrid_val fa))] at v1
  obtain ⟨f2, v2, -⟩ := op_sub four.1 f1 (by rw [four.2, v1, abs_le]; constructor <;> linarith only [a1, a2, (by norm_num : (4 : ℝ) ≤ 2 ^ 1000)])
  rw [four.2, v1, roundAt_of_onGrid (by
    have := G (2 ^ 54 - 2 * m) (by rw [abs_le]; constructor <;> omega)
    convert this using 1; rw [hm]; push_cast; ring)] at v2
  obtain ⟨f3, v3, -⟩ := op_sub f2 fa (by rw [v2, abs_le]; constructor <;> linarith only [a1, a2, (by norm_num : (4 : ℝ) ≤ 2 ^ 1000)])
  rw [v2, roundAt_of_onGrid (by
    have := G (2 ^ 54 - 3 * m) (by rw [abs_le]; constructor <;> omega)
    convert this using 1; rw [hm]; push_cast; ring)] at v3
  -- the reciprocal
  have i1 : 1 / val a ≤ 1 := by rw [div_le_one a0]; exact a1
  have i2 : 1 / 2 ≤ 1 / val a := one_div_le_one_div_of_le a0 a2
  have r1 := rn_abs (w := 1 / val a) (n := 53) (by norm_num) (by rw [abs_of_pos (by positivity)]; linarith only [i1])
  rw [← hi] at r1
  have j1 : val ia ≤ 1 := by
    have := Model.roundAt_mono fmt i1 .nearest; rwa [← hi, roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))] at this
  have j2 : 1 / 2 ≤ val ia := by
    have := Model.roundAt_mono fmt i2 .nearest
    rwa [← hi, roundAt_of_onGrid (by have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); convert this using 1; norm_num)] at this
  have key : |(4 - 3 * val a) * val ia| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, by have := mul_le_mul_of_nonneg_right (show 4 - 3 * val a ≤ 1 by linarith only [a1]) (by linarith only [j2] : 0 ≤ val ia); linarith only [this, j1]⟩
    rcases eq_or_lt_of_le m2 with h | h
    · have a' : val a = 2 := by rw [hm, h]; norm_num
      have : val ia = 1 / 2 := by rw [hi, a', roundAt_of_onGrid (by have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); convert this using 1; norm_num)]
      rw [this, a']; norm_num
    · have h' : (m : ℝ) ≤ 2 ^ 53 - 1 := by have : m ≤ 2 ^ 53 - 1 := by omega
                                           exact_mod_cast this
      have a3 : val a ≤ 2 - 1 / 2 ^ 52 := by rw [hm]; linarith only [h']
      have k := (abs_le.1 r1).2
      rcases le_total (3 * val a) 4 with c | c
      · have := mul_nonneg (sub_nonneg.2 c) (by linarith only [j2] : 0 ≤ val ia); linarith only [this]
      · have k1 := mul_le_mul_of_nonneg_left (show val ia ≤ 1 / val a + 1 / 2 ^ 54 by linarith only [k]) (sub_nonneg.2 c)
        have k2 : (3 * val a - 4) * (1 / val a) = 3 - 4 * (1 / val a) := by field_simp
        have k3 : 1 / 2 + 1 / 2 ^ 54 ≤ 1 / val a := by
          rw [le_div_iff₀ a0]; have := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 1 / 2 + 1 / 2 ^ 54)
          exact this.trans (by norm_num)
        rw [mul_add, k2] at k1
        linarith only [k1, k3, a3]
  have v3' : val (d64 4616189618054758400 - (a + a) - a) = 4 - 3 * val a := by rw [v3]; ring
  obtain ⟨f4, v4, -⟩ := op_mul f3 fi (by rw [v3']; exact key.trans (by norm_num))
  rw [v3'] at v4
  have r4 := rn_abs (n := 53) (by norm_num) (by linarith only [key] : |(4 - 3 * val a) * val ia| * 2 ^ 53 ≤ 2 ^ 53)
  refine ⟨f4, ?_, ?_⟩
  · rw [← v4] at r4
    have e : (4 - 3 * val a) * val ia - (4 / val a - 3) = (4 - 3 * val a) * (val ia - 1 / val a) := by field_simp
    have b : |(4 - 3 * val a) * (val ia - 1 / val a)| ≤ 2 * (1 / 2 ^ 54) := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [a1, a2]) r1 (abs_nonneg _) (by norm_num)
    have := abs_add_le (val s - (4 - 3 * val a) * val ia) ((4 - 3 * val a) * val ia - (4 / val a - 3))
    rw [sub_add_sub_cancel, e] at this
    change |val s - _| ≤ _ at r4
    linarith only [this, b, r4]
  · -- the last place
    by_cases z : (4 - 3 * val a) = 0
    · exact ⟨0, by change val s = _ at v4; rw [v4, z, zero_mul, roundAt_of_onGrid onGrid_zero]; norm_num⟩
    · have c : 1 / 2 ^ 52 ≤ |4 - 3 * val a| := by
        have e : 4 - 3 * val a = ((2 ^ 54 - 3 * m : ℤ) : ℝ) * (1 / 2 ^ 52) := by rw [hm]; push_cast; ring
        have n0 : (2 ^ 54 - 3 * m : ℤ) ≠ 0 := fun h => z (by rw [e, h]; simp)
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 52), ← Int.cast_abs]
        have : (1 : ℝ) ≤ ((|2 ^ 54 - 3 * m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs n0
        exact le_mul_of_one_le_left (by positivity) this
      have p : 1 / 2 ^ 53 ≤ |(4 - 3 * val a) * val ia| := by
        rw [abs_mul, abs_of_pos (by linarith only [j2] : 0 < val ia)]
        exact le_trans (by norm_num) (mul_le_mul c j2 (by norm_num) (abs_nonneg _))
      have p2 : 1 / 2 ^ 54 ≤ |val s| := by
        have e := rerr ((4 - 3 * val a) * val ia)
        rw [← v4] at e
        have t := abs_sub_abs_le_abs_sub ((4 - 3 * val a) * val ia) (val s)
        rw [abs_sub_comm] at t
        change |val s - _| ≤ _ at e
        have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4) (abs_nonneg ((4 - 3 * val a) * val ia))
        linarith only [e, t, n, p, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val f4) (-54) (by rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num]; exact p2)
      exact ⟨n * 2 ^ 94, by change val s = _ at hn; rw [hn, show (2 : ℝ) ^ ((-54 : ℤ) - 52) = 1 / 2 ^ 106 by norm_num]; push_cast; ring⟩

end Mathri.Special.GammaIncInv.F64
