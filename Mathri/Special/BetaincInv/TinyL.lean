/-
A root so small that only the power counts: `log2 x` is the target's logarithm over `a` without the constant (`root_tiny`).
-/
module

public import Mathri.Special.BetaincInv.LogForm
public import Mathri.Special.BetaincInv.Near
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.LogR
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics Set
open Mathri.Special.BetaincReg.F64 (smL)

variable {a b x P : ℝ}

/-- `log jr` is small against `a` itself. -/
theorem jr_log (ha : 0 < a) (a1 : a ≤ 1) (hb : 0 < b) (h0 : 0 < x) {c : ℝ} (c2 : 2 ≤ c) (cb : b ≤ c) (hx : c * x ≤ 1 / 2 ^ 20) :
    |Real.log (jr a b x)| ≤ 101 / 100 * (a * (c * x)) := by
  have cx : 0 < c * x := by positivity
  have x1 : x ≤ 1 / 2 ^ 20 := by have := mul_le_mul_of_nonneg_right c2 h0.le; linarith only [this, hx, h0]
  have h1 : x < 1 := by linarith only [x1]
  have q0 : 0 < a / (a + 1) := by positivity
  have q1 : a / (a + 1) ≤ a := div_le_self ha.le (by linarith only [ha])
  have y0 := mul_pos ha cx
  have y1 : a * (c * x) ≤ 1 / 2 ^ 20 := by have := mul_le_mul_of_nonneg_right a1 cx.le; linarith only [this, hx]
  have qc : c * x * (a / (a + 1)) ≤ a * (c * x) := by have := mul_le_mul_of_nonneg_left q1 cx.le; linarith only [this]
  rcases le_total b 1 with b1 | b1
  · have lo := jr_ge2 ha hb b1 h0 h1
    have hi := jr_line ha hb h0 h1 (c := c) fun t ht => by
      have z0 : 0 < 1 - t := by linarith only [ht.2, x1]
      refine (Real.rpow_le_rpow_of_exponent_ge z0 (by linarith only [ht.1]) (by linarith only [hb] : -1 ≤ b - 1)).trans ?_
      have tc := mul_le_mul_of_nonneg_right c2 ht.1.le
      have tt := mul_nonneg ht.1.le (by linarith only [ht.2, x1] : 0 ≤ 1 / 2 - t)
      rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ z0]
      have := mul_le_mul_of_nonneg_left tc z0.le
      linarith only [this, tt, tc]
    rw [abs_of_nonneg (Real.log_nonneg lo)]
    have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos lo)
    linarith only [this, hi, qc, y0]
  · have hi := jr_le1 ha b1 h0 h1
    have lo := jr_quad ha hb h0 h1 (c := c) (d := 0) fun t ht => by
      have z0 : 0 < 1 - t := by linarith only [ht.2, x1]
      have tc := mul_le_mul_of_nonneg_right c2 ht.1.le
      have tb := mul_le_mul_of_nonneg_right cb ht.1.le
      rcases le_total b 2 with b2 | b2
      · have := Real.rpow_le_rpow_of_exponent_ge z0 (by linarith only [ht.1]) (by linarith only [b2] : b - 1 ≤ 1)
        rw [Real.rpow_one] at this; linarith only [this, tc, ht.1]
      · have := one_add_mul_self_le_rpow_one_add (s := -t) (p := b - 1) (by linarith only [ht.2, x1]) (by linarith only [b2])
        rw [← sub_eq_add_neg] at this; linarith only [this, tb, ht.1]
    have j1 : 1 - a * (c * x) ≤ jr a b x := by linarith only [lo, qc]
    have j0 : 0 < jr a b x := by linarith only [j1, y1]
    rw [abs_of_nonpos (Real.log_nonpos j0.le hi)]
    have l := Real.one_sub_inv_le_log_of_pos j0
    have i : (jr a b x)⁻¹ ≤ 1 + 101 / 100 * (a * (c * x)) := by
      rw [inv_le_iff_one_le_mul₀ j0]
      have := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ 1 + 101 / 100 * (a * (c * x)))
      have yy := mul_le_mul_of_nonneg_left y1 y0.le
      linarith only [this, yy, y0]
    linarith only [l, i]

/-- `log2 I` over `a` in the terms of the program. -/
private theorem log_form (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (P0 : 0 < P) (n : ℕ) (hn : 1 ≤ b + n) :
    Real.log (betainc a b x) - Real.log P = a * (Real.log 2 * (Real.logb 2 ((b + n + (a - 1) / 2) * x) + smL (b + n) a - Real.logb 2 (P * prS a b n) / a)) + Real.log (jr a b x) := by
  have pn := prS_pos ha hb n
  have L0 := Real.log_pos one_lt_two
  rw [log_inc ha hb h0 h1 n hn]
  have e : a * (Real.log 2 * (Real.logb 2 (P * prS a b n) / a)) = Real.log P + Real.log (prS a b n) := by
    rw [← Real.log_mul P0.ne' pn.ne', Real.logb]; field_simp
  linear_combination e

/-- **The tiny root.** -/
theorem root_tiny (ha : 0 < a) (a1 : a ≤ 1) (hb : 0 < b) (P0 : 0 < P) (r : Root a b P x) (n : ℕ) (hn : 8 ≤ b + n) {T : ℝ}
    (hT : T = Real.logb 2 (P * prS a b n) / a - smL (b + n) a - Real.logb 2 (b + n + (a - 1) / 2)) (h : T + Real.logb 2 (b + n + (a - 1) / 2) ≤ -599 / 10) :
    |Real.logb 2 x - T| ≤ 1 / 2 ^ 57 ∧ x ≤ 1 / 2 ^ 59 := by
  obtain ⟨l, hl⟩ : ∃ l, l = b + n + (a - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = smL (b + n) a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.logb 2 (P * prS a b n) / a := ⟨_, rfl⟩
  have F := fun {z : ℝ} (z0 : 0 < z) (z1 : z < 1) => log_form ha hb z0 z1 P0 n (by linarith only [hn])
  simp only [← hl, ← hS, ← hq] at F hT h
  have L0 := Real.log_pos one_lt_two
  have L1 := Mathri.Real.log2_gt
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have l7 : 15 / 2 ≤ l := by rw [hl]; linarith only [hn, ha]
  have lp : 0 < l := by linarith only [l7]
  have bl : b ≤ 2 * l := by rw [hl]; linarith only [hn, ha, n0]
  -- the factor
  have J : ∀ {z : ℝ}, 0 < z → l * z ≤ 1 / 2 ^ 59 → |Real.log (jr a b z)| ≤ a * (Real.log 2 * (1 / 2 ^ 57)) := fun {z} z0 hz => by
    have := jr_log ha a1 hb z0 (c := 2 * l) (by linarith only [l7]) bl (by linarith only [hz])
    refine this.trans ?_
    have a2 : 101 / 100 * (2 * l * z) ≤ Real.log 2 * (1 / 2 ^ 57) := by linarith only [hz, L1]
    have := mul_le_mul_of_nonneg_left a2 ha.le
    linarith only [this]
  have aL := mul_pos ha L0
  -- a point above the root
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / 2 ^ 59 / l := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have lz : l * z = 1 / 2 ^ 59 := by rw [hz]; field_simp
  have z1 : z ≤ 1 / 2 ^ 59 := by have := mul_le_mul_of_nonneg_right l7 z0.le; linarith only [this, lz, z0]
  have zz : z < 1 := z1.trans_lt (by norm_num)
  have l59 : Real.logb 2 (l * z) = -59 := by
    rw [lz, show (1 : ℝ) / 2 ^ 59 = 2 ^ (-59 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_num]; exact Real.logb_rpow two_pos (by norm_num)
  have xz : x ≤ z := by
    by_contra c
    have c := ((r.lt ha hb z0 zz).2).1 (not_le.1 c)
    have I0 := betainc_pos ha hb z0 zz.le
    have c' := Real.log_lt_log I0 c
    have f := F z0 zz
    rw [l59] at f
    have j := (abs_le.1 (J z0 lz.le)).1
    have g : 0 ≤ a * (Real.log 2 * (-59 + S - q - 1 / 2 ^ 57)) := mul_nonneg ha.le (mul_nonneg L0.le (by rw [hT] at h; linarith only [h]))
    linarith only [c', f, j, g]
  obtain ⟨x0, x1, e⟩ := r
  have f := F x0 x1
  have lx : l * x ≤ 1 / 2 ^ 59 := by rw [← lz]; exact mul_le_mul_of_nonneg_left xz lp.le
  have j := J x0 lx
  rw [e, sub_self, Real.logb_mul lp.ne' x0.ne'] at f
  refine ⟨?_, xz.trans z1⟩
  have k : a * (Real.log 2 * |Real.logb 2 x - T|) ≤ a * (Real.log 2 * (1 / 2 ^ 57)) := by
    refine le_trans (le_of_eq ?_) j
    have i : a * (Real.log 2 * |Real.logb 2 x - T|) = |a * (Real.log 2 * (Real.logb 2 x - T))| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos L0]
    rw [i, ← abs_neg]
    congr 1; rw [hT]; linarith only [f]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left k ha) L0

end Mathri.Special.BetaincInv
