/-
`csch` and `coth` on `2^-28 ≤ a < 1/8` (`Mathri.Special.Sech.polF`): Horner's scheme on six binary64
coefficients stays within `2^-52` of its polynomial (`hornF_err`), so `a·P(a²)` is within
`2^-56/a`, and `1/a + a·P(a²)` within `2^-58/a` of the function (`Mathri.Special.Sech.csch_poly`,
`coth_poly`); the quotient's last addition then rounds faithfully (`polF_spec`).
-/
module

public import Mathri.Special.Sech.F64.Quot
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.F64 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words `ws` hold the coefficients `qs`, at most `1` in magnitude. -/
def wordsOK : List ℕ → List ℚ → Bool
  | [], [] => true
  | w :: ws, q :: qs => decodes w q && decide (|q| ≤ 1) && wordsOK ws qs
  | _, _ => false

set_option maxRecDepth 100000 in
theorem csP_ok : wordsOK wCsP
    [-6004799503160661 / 2 ^ 55, 1401119884070821 / 2 ^ 56, -4727588180266171 / 2 ^ 61,
      7747144501855533 / 2 ^ 65, -3148644587964827 / 2 ^ 67, 2554029863644925 / 2 ^ 70] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ctP_ok : wordsOK wCtP
    [6004799503160661 / 2 ^ 54, -6405119470038039 / 2 ^ 58, 4880091024790887 / 2 ^ 61,
      -7808145639665419 / 2 ^ 65, 3154806319056735 / 2 ^ 67, -5110555115529855 / 2 ^ 71] = true := by
  decide +kernel

/-- `hb` on `[0, 1/32]`: at most `33/32·…`, and Lipschitz. -/
theorem hb_lip : ∀ {ws : List ℕ} {qs : List ℚ}, wordsOK ws qs = true → ∀ {s z : ℝ}, 0 ≤ s →
    s ≤ 1 / 32 → 0 ≤ z → z ≤ 1 / 32 → |hb qs z| ≤ 9 / 8 ∧ |hb qs z - hb qs s| ≤ 2 * |z - s|
  | [], [], _, s, z, _, _, _, _ => by
    simp only [hb, sub_self, abs_zero]; exact ⟨by norm_num, by positivity⟩
  | w :: ws, q :: qs, h, s, z, hs0, hs1, hz0, hz1 => by
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hq⟩, h'⟩ := h
    have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
    obtain ⟨i1, i2⟩ := hb_lip h' hs0 hs1 hz0 hz1
    simp only [hb]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hz0]
      have := mul_le_mul hz1 i1 (abs_nonneg _) (by norm_num)
      linarith only [this, hq']
    · rw [show (q : ℝ) + z * hb qs z - (q + s * hb qs s) =
        (z - s) * hb qs z + s * (hb qs z - hb qs s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      have h1 := mul_le_mul_of_nonneg_left i1 (abs_nonneg (z - s))
      have h2 := mul_le_mul hs1 i2 (abs_nonneg _) (by norm_num)
      have := abs_nonneg (z - s)
      linarith only [h1, h2, this]
  | [], _ :: _, h, _, _, _, _, _, _ => by simp [wordsOK] at h
  | _ :: _, [], h, _, _, _, _, _, _ => by simp [wordsOK] at h

/-- **Horner's scheme** is within `2^-52` of its polynomial. -/
theorem hornF_err {z : Binary64} (fz : Fin64 z) (hz0 : 0 ≤ val z) (hz1 : val z ≤ 1 / 32) :
    ∀ {ws : List ℕ} {qs : List ℚ}, wordsOK ws qs = true →
      Fin64 (hornF z ws) ∧ |val (hornF z ws) - hb qs (val z)| ≤ 1 / 2 ^ 52
  | [], [], _ => by
    obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    push_cast at v0
    exact ⟨f0, by simp only [hornF, hb]; rw [v0, sub_self, abs_zero]; positivity⟩
  | [w], [q], h => by
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := of_decodes h.1.1
    exact ⟨f, by simp only [hornF, hb]; rw [v, mul_zero, add_zero, sub_self, abs_zero]; positivity⟩
  | w :: w' :: ws, q :: q' :: qs, h => by
    have h0 := h
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hq⟩, h'⟩ := h
    have h' : wordsOK (w' :: ws) (q' :: qs) = true := by
      simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq]; exact h'
    have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
    obtain ⟨fc, vc⟩ := of_decodes hd
    obtain ⟨fh, eh⟩ := hornF_err fz hz0 hz1 h'
    have bh := (hb_lip h' hz0 hz1 hz0 hz1).1
    show Fin64 (d64 w + z * hornF z (w' :: ws)) ∧
      |val (d64 w + z * hornF z (w' :: ws)) - (q + val z * hb (q' :: qs) (val z))| ≤ 1 / 2 ^ 52
    set H := hb (q' :: qs) (val z)
    set y := hornF z (w' :: ws)
    have by' : |val y| ≤ 5 / 4 := by
      have := abs_sub_abs_le_abs_sub (val y) H
      norm_num at *; linarith only [this, eh, bh]
    have bzy : |val z * val y| ≤ 5 / 128 := by
      rw [abs_mul, abs_of_nonneg hz0]
      exact (mul_le_mul hz1 by' (abs_nonneg _) (by norm_num)).trans (by norm_num)
    obtain ⟨f1, v1⟩ := mul_ok fz fh (bzy.trans (by norm_num))
    have e1 := rn_err (val z * val y)
    rw [← v1] at e1
    have b1 : |val (z * y)| ≤ 1 / 16 := by
      have := abs_sub_abs_le_abs_sub (val (z * y)) (val z * val y)
      norm_num at *; linarith only [this, e1, bzy]
    have b2 : |val (d64 w) + val (z * y)| ≤ 17 / 16 := by
      rw [vc]; exact (abs_add_le _ _).trans (by linarith only [hq', b1])
    obtain ⟨f2, v2⟩ := add_ok fc f1 (b2.trans (by norm_num))
    have e2 := rn_err (val (d64 w) + val (z * y))
    rw [← v2] at e2
    refine ⟨f2, ?_⟩
    have e3 : |val z * val y - val z * H| ≤ 1 / 32 * (1 / 2 ^ 52) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hz0]
      exact mul_le_mul hz1 eh (abs_nonneg _) (by norm_num)
    rw [vc] at e2 b2
    have e : val (d64 w + z * y) - (q + val z * H) = (val (d64 w + z * y) - (q + val (z * y))) +
        (val (z * y) - val z * val y) + (val z * val y - val z * H) := by ring
    rw [e]
    have := abs_add_three (val (d64 w + z * y) - (q + val (z * y))) (val (z * y) - val z * val y)
      (val z * val y - val z * H)
    norm_num at *; linarith only [this, e2, b2, e1, bzy, e3]
  | [], _ :: _, h => by simp [wordsOK] at h
  | _ :: _, [], h => by simp [wordsOK] at h
  | [_], _ :: _ :: _, h => by simp [wordsOK] at h
  | _ :: _ :: _, [_], h => by simp [wordsOK] at h

/-- **The path next to `0`** is faithful, for a `T` within `2^-58/a` of `1/a + a·P(a²)`. -/
theorem polF_spec {ws : List ℕ} {qs : List ℚ} (h : wordsOK ws qs = true) {a : Binary64}
    (fa : Fin64 a) (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a ≤ 1 / 8) {T : ℝ}
    (hT : |(val a)⁻¹ + val a * hb qs (val a ^ 2) - T| ≤ (val a)⁻¹ / 2 ^ 58) :
    Fin64 (polF ws a) ∧ |val (polF ws a) - T| ≤ ulp T := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hi : 0 < (val a)⁻¹ := inv_pos.2 ha
  have hs0 : 0 ≤ val a ^ 2 := sq_nonneg _
  have hs1 : val a ^ 2 ≤ 1 / 64 := by nlinarith only [ha, h1]
  -- `z = a·a`
  have hsq : |val a * val a| = val a ^ 2 := by rw [abs_of_pos (mul_pos ha ha)]; ring
  obtain ⟨fz, vz⟩ := mul_ok fa fa (by rw [hsq]; exact hs1.trans (by norm_num))
  have ez := rn_err (val a * val a)
  rw [← vz, hsq, show val a * val a = val a ^ 2 by ring] at ez
  have hs2 : 1 / 2 ^ 56 ≤ val a ^ 2 := by
    calc (1 : ℝ) / 2 ^ 56 = (1 / 2 ^ 28) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h0 2
  obtain ⟨z1, z2⟩ := abs_le.1 ez
  have hz0 : 0 ≤ val (a * a) := by norm_num at *; linarith only [z1, hs2]
  have hz1 : val (a * a) ≤ 1 / 32 := by norm_num at *; linarith only [z2, hs1]
  obtain ⟨fh, eh⟩ := hornF_err fz hz0 hz1 h
  obtain ⟨-, hl⟩ := hb_lip h hs0 (hs1.trans (by norm_num)) hz0 hz1
  have bH := (hb_lip h hs0 (hs1.trans (by norm_num)) hs0 (hs1.trans (by norm_num))).1
  set H := hb qs (val a ^ 2)
  set y := hornF (a * a) ws
  have ey : |val y - H| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_le (val y) (hb qs (val (a * a))) H
    norm_num at *; linarith only [this, eh, hl, ez, hs1]
  have by' : |val y| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub (val y) H
    norm_num at *; linarith only [this, ey, bH]
  -- `c = a·y`
  have bc : |val a * val y| ≤ val a * (5 / 4) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left by' ha.le
  obtain ⟨fc, vc⟩ := mul_ok fa fh (bc.trans (by norm_num at *; linarith only [h1]))
  have ec := rn_err (val a * val y)
  rw [← vc] at ec
  have ec' : |val (a * y) - val a * H| ≤ val a / 2 ^ 50 := by
    have t := abs_sub_le (val (a * y)) (val a * val y) (val a * H)
    have t2 : |val a * val y - val a * H| ≤ val a * (1 / 2 ^ 51) := by
      rw [← mul_sub, abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left ey ha.le
    norm_num at *; linarith only [t, t2, ec, bc, h0]
  -- against `1/a`
  have hai : val a ≤ (val a)⁻¹ / 64 := by
    rw [le_div_iff₀ (by norm_num), ← one_div, le_div_iff₀ ha]
    have : val a * 64 * val a = val a ^ 2 * 64 := by ring
    rw [this]; linarith only [hs1]
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  have hi1 : (val a)⁻¹ ≤ 2 ^ 28 := by
    have := inv_anti₀ (by norm_num) h0
    exact this.trans (by norm_num)
  have bT : (val a)⁻¹ * (31 / 32) ≤ T := by
    have b1 : |val a * H| ≤ val a * (9 / 8) := by
      rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left bH ha.le
    obtain ⟨a1, -⟩ := abs_le.1 b1
    obtain ⟨-, a2⟩ := abs_le.1 hT
    norm_num at *; linarith only [a1, a2, hai, hi]
  refine quotF_spec f1 f0 fa f0 fc (by rw [v1]; norm_num) (by rw [v1]; norm_num)
    (le_trans (by norm_num) h0) (h1.trans (by norm_num))
    (by rw [v1, one_div]; exact hi1.trans (by norm_num))
    (by rw [v0, abs_zero, v1]; positivity) (by rw [v0, abs_zero]; positivity) ?_
    (lt_of_lt_of_le (by positivity) bT) ?_
  · rw [v1, one_div]
    have := abs_sub_abs_le_abs_sub (val (a * y)) (val a * val y)
    norm_num at *; linarith only [this, ec, bc, hai, h0]
  · rw [v1, v0, add_zero, add_zero, one_div]
    have t := abs_sub_le ((val a)⁻¹ + val (a * y)) ((val a)⁻¹ + val a * H) T
    rw [show (val a)⁻¹ + val (a * y) - ((val a)⁻¹ + val a * H) = val (a * y) - val a * H by ring] at t
    norm_num at *; linarith only [t, ec', hT, hai, bT, hi]

end Mathri.Special.Sech
