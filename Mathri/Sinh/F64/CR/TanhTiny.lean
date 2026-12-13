/-
The ends of the correctly rounded binary64 `tanh` that need no axiom:

* `thCR_tiny`: below `2^-27`, `RN(tanh x) = x` (`|tanh x - x| ≤ |x|³/2`, `Mathri.Sinh.tanh_tiny`,
  is below the `(3/4)·2^-54·|x|` of `Mathri.Atan.fk_rn_tiny`);
* `thCR_one`: from the word `0x40330fc1931f09ca` up, `RN(tanh a) = 1`: there `2a > 55·log 2`
  (`log 2` from its 192-bit enclosure `Mathri.Exp.ln2_mem192`), so `1 - tanh a < 2^-54`;
* `thCR_b27`: on `[2^-27, 2^-26)`, the bracket of the axiom rounds one way. With
  `x = n·2^-79` and `|tanh x - (x - x³/3 + 2x⁵/15)| ≤ x⁷/16` (`thCR_tanh5`), `x - tanh x` crosses
  the midpoint `2^-80` below `x` between `n* = 8183583624766079` and `n* + 1`: up to `n*` the
  bracket lies within `2^-80` below `x`, from `n* + 1` within `2^-80` of `x - 2^-79`.
-/
module

public import Mathri.Atan.F64.CR.FastSpecRound
public import Mathri.Real.Tanh
public import Mathri.Sin.F64.CR.Tiny
public import Mathri.Exp.F64.CR.AccRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Below `2^-27` -/

/-- **`RN(tanh x) = x`** for a finite `x` with `|x| ≤ 2^-27`. -/
theorem thCR_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 27) :
    Model.roundAt fmt (Real.tanh (val x)) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, Real.tanh_zero]; exact roundAt_of_onGrid onGrid_zero
  refine Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 ?_
  have ht := tanh_tiny (h.trans (by norm_num))
  have h2 : |val x| ^ 2 ≤ 1 / 2 ^ 54 := by
    calc |val x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 1 / 2 ^ 54 := by norm_num
  have h3 : |val x| ^ 3 ≤ |val x| * (1 / 2 ^ 54) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have := abs_nonneg (val x)
  linarith only [ht, h3, this]

/-! ## From `0x40330fc1931f09ca` up -/

/-- **`RN(tanh a) = 1`** from the word `0x40330fc1931f09ca` (`2682674314446053/2^47`) up. -/
theorem thCR_one {a : ℝ} (h : 2682674314446053 / 2 ^ 47 ≤ a) : Model.roundAt fmt (Real.tanh a) = 1 := by
  have hl := (Mathri.Exp.ln2_mem192).2
  have h55 : 55 * Real.log 2 ≤ 2 * a := by
    have : (55 : ℝ) * (Mathri.Exp.ln2Hi192 : ℝ) ≤ 2 * (2682674314446053 / 2 ^ 47) := by
      unfold Mathri.Exp.ln2Hi192; push_cast; norm_num
    linarith only [this, hl, h]
  have hE : Real.exp (55 * Real.log 2) ≤ Real.exp (2 * a) := Real.exp_le_exp.2 h55
  rw [show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hE
  set E := Real.exp (-2 * a) with hEd
  have h0 : 0 < E := Real.exp_pos _
  have hp : Real.exp (2 * a) * E = 1 := by rw [hEd, ← Real.exp_add]; simp
  have hE55 : E * 2 ^ 55 ≤ 1 := by
    have := Real.exp_pos (2 * a)
    nlinarith only [hE, hp, h0]
  have ht : Real.tanh a = (1 - E) / (1 + E) := by
    rw [tanh_exp, ← hEd]; field_simp
  have hd : 0 < 1 + E := by linarith only [h0]
  have t1 : 1 - 1 / 2 ^ 54 < Real.tanh a := by
    rw [ht, lt_div_iff₀ hd]; nlinarith only [hE55, h0]
  have t2 : Real.tanh a ≤ 1 := by
    rw [ht, div_le_one hd]; linarith only [h0]
  have d := round_nearest (onGrid_int 1 (by norm_num)) (Real.tanh a)
  push_cast at d
  rw [abs_of_nonneg (by linarith only [t2] : (0 : ℝ) ≤ 1 - Real.tanh a)] at d
  have d1 := abs_le.1 d
  have := grid_eq_pow (j := 0) (onGrid_roundAt (Real.tanh a))
    (by rw [zpow_zero]; linarith only [d1.1, t1])
    (by rw [zpow_zero]; linarith only [d1.2, t2, t1])
  rwa [zpow_zero] at this

/-! ## On `[2^-27, 2^-26)` -/

/-- The coefficients of `(a·Sd - (a - a³/3 + 2a⁵/15)·Cs)/a⁷`. -/
def thR5 : List ℚ :=
  [-17 / 315, -29 / 5670, -221 / 1247400, -313 / 97297200, -37 / 1026432000, -1 / 3592512000]

private theorem thR5_abs : hbAbs thR5 (1 / 64) ≤ 1 / 18 := by
  simp only [thR5, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos]

/-- **`tanh` to the fifth order** on `[0, 1/8]`. -/
private theorem thCR_tanh5 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 8) :
    |Real.tanh a - (a - a ^ 3 / 3 + 2 * a ^ 5 / 15)| ≤ a ^ 7 / 16 := by
  have hs0 := sq_nonneg a
  have hs1 : a ^ 2 ≤ 1 / 64 := by nlinarith only [h0, h1]
  have hp : |a - a ^ 3 / 3 + 2 * a ^ 5 / 15| ≤ 1 := by
    have e : a - a ^ 3 / 3 + 2 * a ^ 5 / 15 = a * (1 - a ^ 2 / 3 + 2 * (a ^ 2) ^ 2 / 15) := by ring
    have hq : |1 - a ^ 2 / 3 + 2 * (a ^ 2) ^ 2 / 15| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hs0, hs1]
    rw [e, abs_mul, abs_of_nonneg h0]
    nlinarith only [hq, h0, h1, abs_nonneg (1 - a ^ 2 / 3 + 2 * (a ^ 2) ^ 2 / 15)]
  have g := tanh_poly_gen h0 (h1.trans (by norm_num)) hp
  have e : a * expSd (a ^ 2) - (a - a ^ 3 / 3 + 2 * a ^ 5 / 15) * expCs (a ^ 2) =
      a ^ 7 * hb thR5 (a ^ 2) := by
    simp only [thR5, hb, expSd, expCs]; push_cast; ring
  have ha7 : 0 ≤ a ^ 7 := pow_nonneg h0 7
  rw [e, abs_mul, abs_of_nonneg ha7] at g
  have hh := hb_abs_le thR5 hs0 (b := 1 / 64) (by push_cast; exact hs1)
  have hB : ((hbAbs thR5 (1 / 64) : ℚ) : ℝ) ≤ 1 / 18 := by
    have h := (Rat.cast_le (K := ℝ)).mpr thR5_abs; push_cast at h; exact h
  have k1 : a ^ 7 * |hb thR5 (a ^ 2)| ≤ a ^ 7 * (1 / 18) := mul_le_mul_of_nonneg_left (hh.trans hB) ha7
  have ha : a ^ 7 ≤ 1 := by
    calc a ^ 7 ≤ (1 / 8) ^ 7 := pow_le_pow_left₀ h0 h1 7
      _ ≤ 1 := by norm_num
  have k2 : a ^ 14 = a ^ 7 * a ^ 7 := by ring
  have k3 : a ^ 7 * a ^ 7 ≤ a ^ 7 * 1 := mul_le_mul_of_nonneg_left ha ha7
  linarith only [g, k1, k2, k3, ha7]

/-- The candidate `n*`. -/
private abbrev thNs : ℝ := 8183583624766079

set_option maxRecDepth 20000 in
/-- A real within `2^-80` of a grid point `r ≥ 2^-27 + 2^-79` rounds to `r`. -/
private theorem thCR_rn80 {v r : ℝ} (hr : OnGrid r) (hr1 : 1 / 2 ^ 27 + 1 / 2 ^ 79 ≤ r)
    (h : |v - r| < 1 / 2 ^ 80) : Model.roundAt fmt v = r := by
  have hn := round_nearest hr v
  rw [abs_sub_comm r v] at hn
  have hd : |Model.roundAt fmt v - r| < 1 / 2 ^ 79 := by
    have := abs_sub_le (Model.roundAt fmt v) v r; linarith only [this, hn, h]
  have hd' := abs_lt.1 hd
  have e27 : (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have e79 : (2 : ℝ) ^ ((-27 : ℤ) - 52) = 1 / 2 ^ 79 := by norm_num
  refine Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt v) hr (-27) ?_ ?_ (by rw [e79]; exact hd)
  · rw [e27]; exact le_trans (by linarith only [hd'.1, hr1]) (le_abs_self _)
  · rw [e27]; exact le_trans (by linarith only [hr1]) (le_abs_self _)

set_option maxRecDepth 20000 in
/-- **The bracket rounds one way** on `[2^-27, 2^-26)`. -/
theorem thCR_b27 {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 27 ≤ val x) (h2 : val x < 1 / 2 ^ 26) :
    Model.roundAt fmt (Real.tanh (val x) - Real.tanh (val x) / 2 ^ 118) =
      Model.roundAt fmt (Real.tanh (val x) + Real.tanh (val x) / 2 ^ 118) := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-27)
    (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show ((-27 : ℤ) - 52) = -79 by norm_num] at hn
  set X := val x with hXd
  have e79 : (2 : ℝ) ^ (-79 : ℤ) = 1 / 2 ^ 79 := by norm_num
  rw [e79] at hn
  have hX0 : 0 ≤ X := by linarith only [h1]
  have t5 := abs_le.1 (thCR_tanh5 hX0 (by linarith only [h2]))
  set T := Real.tanh X with hTd
  -- the powers of `X`
  have p2 : X ^ 2 ≤ 1 / 2 ^ 52 := by
    calc X ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := pow_le_pow_left₀ hX0 h2.le 2
      _ = 1 / 2 ^ 52 := by norm_num
  have p3 : 0 ≤ X ^ 3 := by positivity
  have p5 : X ^ 5 ≤ 1 / 2 ^ 130 := by
    calc X ^ 5 ≤ (1 / 2 ^ 26) ^ 5 := pow_le_pow_left₀ hX0 h2.le 5
      _ = 1 / 2 ^ 130 := by norm_num
  have p5' : 0 ≤ X ^ 5 := by positivity
  have p7 : X ^ 7 ≤ 1 / 2 ^ 182 := by
    calc X ^ 7 ≤ (1 / 2 ^ 26) ^ 7 := pow_le_pow_left₀ hX0 h2.le 7
      _ = 1 / 2 ^ 182 := by norm_num
  have p7' : 0 ≤ X ^ 7 := by positivity
  have hT0 : 0 ≤ T := by linarith only [t5.1, p3, p5', p7, h1, h2, p2,
    show X ^ 3 ≤ X * (1 / 2 ^ 52) by rw [pow_succ']; exact mul_le_mul_of_nonneg_left p2 hX0]
  have hTX : T ≤ X := by
    have : X ^ 5 ≤ X ^ 3 * (1 / 2 ^ 52) := by
      rw [show X ^ 5 = X ^ 3 * X ^ 2 by ring]; exact mul_le_mul_of_nonneg_left p2 p3
    have : X ^ 7 ≤ X ^ 3 * (1 / 2 ^ 52) := by
      have q : X ^ 4 ≤ 1 / 2 ^ 52 := by nlinarith only [p2, sq_nonneg X]
      rw [show X ^ 7 = X ^ 3 * X ^ 4 by ring]; exact mul_le_mul_of_nonneg_left q p3
    linarith only [t5.2, p3, this, ‹X ^ 5 ≤ X ^ 3 * (1 / 2 ^ 52)›]
  have hTb : T / 2 ^ 118 ≤ 1 / 2 ^ 144 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hTX, h2]
  have hTb0 : 0 ≤ T / 2 ^ 118 := by positivity
  have k5 : X ^ 5 ≤ X * (1 / 2 ^ 104) := by
    rw [show X ^ 5 = X * (X ^ 2) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hX0
    calc (X ^ 2) ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := pow_le_pow_left₀ (sq_nonneg X) p2 2
      _ = 1 / 2 ^ 104 := by norm_num
  have k7 : X ^ 7 ≤ X * (1 / 2 ^ 156) := by
    rw [show X ^ 7 = X * (X ^ 2) ^ 3 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hX0
    calc (X ^ 2) ^ 3 ≤ (1 / 2 ^ 52) ^ 3 := pow_le_pow_left₀ (sq_nonneg X) p2 3
      _ = 1 / 2 ^ 156 := by norm_num
  have hTX' : X / 2 ≤ T := by
    have : X ^ 3 ≤ X * (1 / 2 ^ 52) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left p2 hX0
    linarith only [t5.1, this, k7, p5', hX0]
  by_cases hA : X ≤ 5 / 4 * (1 / 2 ^ 27)
  · -- `X` near `2^-27`: both ends within `(3/4)·2^-54·X` of `X`
    have hX0' : X ≠ 0 := by linarith only [h1]
    have q2 : X ^ 2 ≤ 25 / 16 * (1 / 2 ^ 54) := by
      calc X ^ 2 ≤ (5 / 4 * (1 / 2 ^ 27)) ^ 2 := pow_le_pow_left₀ hX0 hA 2
        _ = 25 / 16 * (1 / 2 ^ 54) := by norm_num
    have q3 : X ^ 3 ≤ X * (25 / 16 * (1 / 2 ^ 54)) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left q2 hX0
    have hXa : |X| = X := abs_of_nonneg hX0
    have b : ∀ v : ℝ, |v - T| ≤ T / 2 ^ 118 → Model.roundAt fmt v = X := fun v hv => by
      refine Mathri.Atan.fk_rn_tiny (onGrid_val hx) hX0' ?_
      rw [hXa]
      have hv' := abs_le.1 hv
      rw [abs_le]; constructor <;>
        linarith only [hv'.1, hv'.2, t5.1, t5.2, q3, k5, k7, p5', hTb, hTX, hTb0, hX0, h1]
    rw [b _ (by rw [show T - T / 2 ^ 118 - T = -(T / 2 ^ 118) by ring, abs_neg, abs_of_nonneg hTb0]),
      b _ (by rw [show T + T / 2 ^ 118 - T = T / 2 ^ 118 by ring, abs_of_nonneg hTb0])]
  by_cases hc : (n : ℝ) ≤ thNs
  · -- both ends round to `X`
    have hX1 : 1 / 2 ^ 27 + 1 / 2 ^ 79 ≤ X := by linarith only [hA]
    have hxs : X ^ 3 / 3 - 2 * X ^ 5 / 15 + X ^ 7 / 16 + 1 / 2 ^ 144 < 1 / 2 ^ 80 := by
      by_cases he : (n : ℝ) = thNs
      · rw [hn, he]; norm_num [thNs]
      · have hc' : (n : ℝ) ≤ thNs - 1 := by
          have : n < 8183583624766079 := by
            have : (n : ℝ) < 8183583624766079 := lt_of_le_of_ne hc he
            exact_mod_cast this
          have : n ≤ 8183583624766078 := by omega
          have : (n : ℝ) ≤ 8183583624766078 := by exact_mod_cast this
          norm_num [thNs]; linarith only [this]
        have hX3 : X ^ 3 ≤ ((thNs - 1) * (1 / 2 ^ 79)) ^ 3 := by
          refine pow_le_pow_left₀ hX0 ?_ 3
          rw [hn]; exact mul_le_mul_of_nonneg_right hc' (by norm_num)
        have : ((thNs - 1) * (1 / 2 ^ 79) : ℝ) ^ 3 / 3 + 1 / 2 ^ 182 + 1 / 2 ^ 144 < 1 / 2 ^ 80 := by
          norm_num [thNs]
        linarith only [hX3, this, p7, p5']
    have b : ∀ v : ℝ, |v - T| ≤ T / 2 ^ 118 → Model.roundAt fmt v = X := fun v hv => by
      refine thCR_rn80 (onGrid_val hx) hX1 ?_
      have hv' := abs_le.1 hv
      rw [abs_lt]; constructor <;> linarith only [hv'.1, hv'.2, t5.1, t5.2, hxs, hTb, hTX, hTb0,
        hTX', hX0, h1, p7, p7']
    rw [b _ (by rw [show T - T / 2 ^ 118 - T = -(T / 2 ^ 118) by ring, abs_neg, abs_of_nonneg hTb0]),
      b _ (by rw [show T + T / 2 ^ 118 - T = T / 2 ^ 118 by ring, abs_of_nonneg hTb0])]
  · -- both ends round to `X - 2^-79`
    have hnz : (8183583624766080 : ℤ) ≤ n := by
      have : (8183583624766079 : ℤ) < n := by
        have : (8183583624766079 : ℝ) < n := lt_of_not_ge hc
        exact_mod_cast this
      omega
    have hc' : thNs + 1 ≤ (n : ℝ) := by
      have : (8183583624766080 : ℝ) ≤ n := by exact_mod_cast hnz
      norm_num [thNs]; linarith only [this]
    have hX3 : ((thNs + 1) * (1 / 2 ^ 79)) ^ 3 ≤ X ^ 3 := by
      refine pow_le_pow_left₀ (by norm_num [thNs]) ?_ 3
      rw [hn]; exact mul_le_mul_of_nonneg_right hc' (by norm_num)
    have hxs : 1 / 2 ^ 80 < ((thNs + 1) * (1 / 2 ^ 79) : ℝ) ^ 3 / 3 - 2 / 15 * (1 / 2 ^ 130) -
        1 / 2 ^ 182 - 1 / 2 ^ 144 := by
      norm_num [thNs]
    have hX3' : X ^ 3 < 1 / 2 ^ 78 := by
      calc X ^ 3 < (1 / 2 ^ 26) ^ 3 := pow_lt_pow_left₀ h2 hX0 (by norm_num)
        _ = 1 / 2 ^ 78 := by norm_num
    have hr : OnGrid (X - 1 / 2 ^ 79) := by
      have e : X - 1 / 2 ^ 79 = ((n - 1 : ℤ) : ℝ) * 2 ^ (-79 : ℤ) := by rw [hn, e79]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have : (n : ℝ) < 2 ^ 53 := by
        have := h2; rw [hn] at this; norm_num at this ⊢; linarith only [this]
      have : n < 2 ^ 53 := by exact_mod_cast this
      rw [abs_lt]; constructor <;> omega
    have hX1 : 1 / 2 ^ 27 + 1 / 2 ^ 79 ≤ X - 1 / 2 ^ 79 := by
      have : (thNs + 1) * (1 / 2 ^ 79) ≤ X := by rw [hn]; exact mul_le_mul_of_nonneg_right hc' (by norm_num)
      have e : (1 : ℝ) / 2 ^ 27 + 1 / 2 ^ 79 + 1 / 2 ^ 79 ≤ (thNs + 1) * (1 / 2 ^ 79) := by norm_num [thNs]
      linarith only [this, e]
    have b : ∀ v : ℝ, |v - T| ≤ T / 2 ^ 118 → Model.roundAt fmt v = X - 1 / 2 ^ 79 := fun v hv => by
      refine thCR_rn80 hr hX1 ?_
      have hv' := abs_le.1 hv
      rw [abs_lt]; constructor <;> linarith only [hv'.1, hv'.2, t5.1, t5.2, hxs, hX3, hX3', hTb, hTX,
        hTb0, p5, p5', p7, p7']
    rw [b _ (by rw [show T - T / 2 ^ 118 - T = -(T / 2 ^ 118) by ring, abs_neg, abs_of_nonneg hTb0]),
      b _ (by rw [show T + T / 2 ^ 118 - T = T / 2 ^ 118 by ring, abs_of_nonneg hTb0])]

end Mathri.Sinh
