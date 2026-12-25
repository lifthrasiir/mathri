/-
`B(a, b) = Γ(a)Γ(b)/Γ(a + b)` for `a, b > 0`, as `betaf` needs it: `Γ` moves little when its argument does
(`gamma_near`), `B` is far below the least binary32 when both arguments are 80 or more (`beta_small`), and
Stirling's series of `Γ(h)/Γ(h + l)` for `h ≥ 80` (`beta_stir`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathri.Real.Stirling
import Mathri.Real.GammaBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta

/-- `B(a, b)` for `a, b > 0`. -/
noncomputable def betaR (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

theorem betaR_comm (a b : ℝ) : betaR a b = betaR b a := by
  unfold betaR; rw [mul_comm, add_comm]

theorem betaR_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < betaR a b := by
  have h1 := Real.Gamma_pos_of_pos ha
  have h2 := Real.Gamma_pos_of_pos hb
  have h3 := Real.Gamma_pos_of_pos (add_pos ha hb)
  unfold betaR; positivity

/-- `log Γ`. -/
noncomputable def lG (x : ℝ) : ℝ := Real.log (Real.Gamma x)

private theorem lG_succ {x : ℝ} (hx : 0 < x) : lG (x + 1) = Real.log x + lG x := by
  unfold lG
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

/-- Slopes of `log Γ` grow. -/
private theorem lG_slope {x y z w : ℝ} (hx : 0 < x) (h1 : x < y) (h2 : y ≤ w) (h3 : x ≤ z) (h4 : z < w) :
    (lG y - lG x) / (y - x) ≤ (lG w - lG z) / (w - z) := by
  have hc := Real.convexOn_log_Gamma
  have mx : x ∈ Set.Ioi (0 : ℝ) := hx
  have mz : z ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hx h3
  have my : y ∈ Set.Ioi (0 : ℝ) := hx.trans h1
  have mw : w ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le my h2
  have a1 : (lG y - lG x) / (y - x) ≤ (lG w - lG x) / (w - x) := by
    rcases eq_or_lt_of_le h2 with rfl | h
    · exact le_rfl
    · exact hc.secant_mono mx my mw h1.ne' (h1.trans h).ne' h2
  have a2 : (lG w - lG x) / (w - x) ≤ (lG w - lG z) / (w - z) := by
    rcases eq_or_lt_of_le h3 with rfl | h
    · exact le_rfl
    · have := hc.secant_mono mw mx mz (h.trans h4).ne h4.ne h3
      have e1 : (lG x - lG w) / (x - w) = (lG w - lG x) / (w - x) := by
        rw [← neg_sub, ← neg_sub w x, neg_div_neg_eq]
      have e2 : (lG z - lG w) / (z - w) = (lG w - lG z) / (w - z) := by
        rw [← neg_sub, ← neg_sub w z, neg_div_neg_eq]
      rw [← e1, ← e2]; exact this
  exact a1.trans a2

private theorem lG_near_lt {x y : ℝ} (hx : 0 < x) (h : x < y) (hy : y ≤ 162)
    (h1 : y - x ≤ 1 / 2 ^ 52 * x) (h2 : y - x ≤ 161 / 2 ^ 53) : |lG y - lG x| ≤ 1 / 2 ^ 38 := by
  have hy0 : 0 < y := hx.trans h
  have two : ∀ {z : ℝ}, 0 < z → lG z = lG (z + 2) - Real.log z - Real.log (z + 1) := fun {z} hz => by
    have e1 := lG_succ hz
    have e2 := lG_succ (x := z + 1) (by linarith only [hz])
    rw [show z + 1 + 1 = z + 2 by ring] at e2
    linarith only [e1, e2]
  have d0 : 0 < y - x := by linarith only [h]
  have lo := lG_slope (x := x + 1) (y := x + 2) (z := x + 2) (w := y + 2) (by linarith only [hx])
    (by linarith only) (by linarith only [h]) (by linarith only) (by linarith only [h])
  have hi := lG_slope (x := x + 2) (y := y + 2) (z := y + 2) (w := y + 3) (by linarith only [hx])
    (by linarith only [h]) (by linarith only) (by linarith only [h]) (by linarith only)
  have s1 := lG_succ (x := x + 1) (by linarith only [hx])
  have s2 := lG_succ (x := y + 2) (by linarith only [hy0])
  rw [show x + 1 + 1 = x + 2 by ring] at s1
  rw [show y + 2 + 1 = y + 3 by ring] at s2
  rw [show x + 2 - (x + 1) = 1 by ring, show y + 2 - (x + 2) = y - x by ring, div_one,
    show lG (x + 2) - lG (x + 1) = Real.log (x + 1) by linarith only [s1]] at lo
  rw [show y + 3 - (y + 2) = 1 by ring, show y + 2 - (x + 2) = y - x by ring, div_one,
    show lG (y + 3) - lG (y + 2) = Real.log (y + 2) by linarith only [s2]] at hi
  have l1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith only [hx])
  have l2 := Real.log_le_sub_one_of_pos (x := y + 2) (by linarith only [hy0])
  have lo' : 0 ≤ lG (y + 2) - lG (x + 2) := by
    have : 0 ≤ (lG (y + 2) - lG (x + 2)) / (y - x) := by linarith only [lo, l1]
    have := mul_nonneg this d0.le
    rwa [div_mul_cancel₀ _ d0.ne'] at this
  have hi' : lG (y + 2) - lG (x + 2) ≤ 163 * (161 / 2 ^ 53) := by
    have : (lG (y + 2) - lG (x + 2)) / (y - x) ≤ 163 := by linarith only [hi, l2, hy]
    rw [div_le_iff₀ d0] at this
    linarith only [this, h2]
  have lg : ∀ {c : ℝ}, 0 ≤ c → 0 ≤ Real.log (y + c) - Real.log (x + c) ∧
      Real.log (y + c) - Real.log (x + c) ≤ 1 / 2 ^ 52 := fun {c} hc => by
    have p1 : 0 < x + c := by linarith only [hx, hc]
    have p2 : 0 < y + c := by linarith only [hy0, hc]
    rw [← Real.log_div p2.ne' p1.ne']
    refine ⟨Real.log_nonneg ((one_le_div p1).2 (by linarith only [h])), ?_⟩
    refine (Real.log_le_sub_one_of_pos (div_pos p2 p1)).trans ?_
    rw [div_sub_one p1.ne', div_le_iff₀ p1]
    have : 0 ≤ 1 / 2 ^ 52 * c := by positivity
    linarith only [h1, this]
  have g0 := lg le_rfl
  have g1 := lg (c := 1) zero_le_one
  rw [add_zero, add_zero] at g0
  rw [two hx, two hy0, abs_le]
  norm_num at hi' g0 g1 ⊢
  constructor <;> linarith only [lo', hi', g0.1, g0.2, g1.1, g1.2]

/-- `|log Γ(t) - log Γ(s)| ≤ 2^-38` for `|t - s| ≤ 2^-53·s`, `0 < s ≤ 161`. -/
theorem lG_near {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 161) (h : |t - s| ≤ 1 / 2 ^ 53 * s) :
    |lG t - lG s| ≤ 1 / 2 ^ 38 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  norm_num at h1 h2
  rcases lt_trichotomy s t with h' | rfl | h'
  · exact lG_near_lt hs h' (by linarith only [h2, hs1]) (by norm_num; linarith only [h2, hs])
      (by norm_num; linarith only [h2, hs1])
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]
    exact lG_near_lt (by linarith only [h1, hs]) h' (by linarith only [hs1])
      (by norm_num; linarith only [h1, hs]) (by norm_num; linarith only [h1, hs1])

/-- `Γ(a')/Γ(a' + b) ≤ Γ(a)/Γ(a + b)` for `a ≤ a'`. -/
theorem ratio_anti {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ a') :
    Real.Gamma a' / Real.Gamma (a' + b) ≤ Real.Gamma a / Real.Gamma (a + b) := by
  have ga := Real.Gamma_pos_of_pos ha
  have ga' := Real.Gamma_pos_of_pos (ha.trans_le h)
  have gb := Real.Gamma_pos_of_pos (add_pos ha hb)
  have gb' := Real.Gamma_pos_of_pos (add_pos (ha.trans_le h) hb)
  have hsl := lG_slope (x := a) (y := a + b) (z := a') (w := a' + b) ha (by linarith only [hb])
    (by linarith only [h]) h (by linarith only [hb])
  rw [add_sub_cancel_left, add_sub_cancel_left, div_le_div_iff_of_pos_right hb] at hsl
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div ga'.ne' gb'.ne',
    Real.log_div ga.ne' gb.ne']
  unfold lG at hsl
  linarith only [hsl]

/-- From 80 on in both arguments. -/
theorem beta_small {a b : ℝ} (ha : 80 ≤ a) (hb : 80 ≤ b) : betaR a b ≤ 1 / 2 ^ 151 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := by linarith only [hb]
  have h1 := mul_le_mul_of_nonneg_right (ratio_anti (a := 80) (by norm_num) hb0 ha)
    (Real.Gamma_pos_of_pos hb0).le
  have h2 := mul_le_mul_of_nonneg_right (ratio_anti (a := 80) (b := 80) (by norm_num) (by norm_num) hb)
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 80)).le
  have e1 : Real.Gamma 80 = (Nat.factorial 79 : ℝ) := by
    rw [show (80 : ℝ) = ((79 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have e2 : Real.Gamma (80 + 80) = (Nat.factorial 159 : ℝ) := by
    rw [show (80 + 80 : ℝ) = ((159 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h3 : Real.Gamma 80 / Real.Gamma (80 + 80) * Real.Gamma 80 ≤ 1 / 2 ^ 151 := by
    rw [e1, e2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : Nat.factorial 79 * Nat.factorial 79 * 2 ^ 151 ≤ Nat.factorial 159 := by decide +kernel
    exact_mod_cast this
  calc betaR a b = Real.Gamma a / Real.Gamma (a + b) * Real.Gamma b := by unfold betaR; ring
    _ ≤ Real.Gamma 80 / Real.Gamma (80 + b) * Real.Gamma b := h1
    _ = Real.Gamma b / Real.Gamma (b + 80) * Real.Gamma 80 := by rw [add_comm]; ring
    _ ≤ _ := h2.trans h3

/-- The corrections of Stirling's series that `betaf` takes. -/
noncomputable def corr2 (y : ℝ) : ℝ := (1 / 12 - 1 / 360 / (y * y)) / y

/-- `log Γ(h) - log Γ(h + l)`, `h ≥ 80`. -/
theorem beta_stir {h l : ℝ} (hh : 80 ≤ h) (hl : 0 < l) :
    |(lG (h + l) - lG h) - ((h - 1 / 2) * Real.log (1 + l / h) + l * Real.log (h + l) - l +
      (corr2 (h + l) - corr2 h))| ≤ 1 / 2 ^ 38 := by
  have hh0 : 0 < h := by linarith only [hh]
  have hs0 : 0 < h + l := by linarith only [hh0, hl]
  have key : ∀ {y : ℝ}, 80 ≤ y → |lG y - (Mathri.Real.stirMain y + corr2 y)| ≤ 1 / 2 ^ 40 := fun {y} hy => by
    have hy0 : 0 < y := by linarith only [hy]
    have h1 := Mathri.Real.abs_stirE_le hy0
    have hD : Mathri.Real.stirD ≤ 1 := by
      unfold Mathri.Real.stirD
      have hp := Real.pi_gt_three
      have : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith only [hp]) 8
      rw [div_le_one (by positivity)]
      norm_num at this ⊢; linarith only [this]
    have p7 : (80 : ℝ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy 7
    have p5 : (80 : ℝ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy 5
    have h2 : Mathri.Real.stirD / (7 * y ^ 7) ≤ 1 / 2 ^ 44 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num at p7 ⊢; linarith only [p7, hD]
    have h3 : 0 ≤ 1 / (1260 * y ^ 5) ∧ 1 / (1260 * y ^ 5) ≤ 1 / 2 ^ 41 := by
      refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
      norm_num at p5 ⊢; linarith only [p5]
    have h4 : 0 ≤ 1 / (1680 * y ^ 7) ∧ 1 / (1680 * y ^ 7) ≤ 1 / 2 ^ 44 := by
      refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
      norm_num at p7 ⊢; linarith only [p7]
    have e : lG y - (Mathri.Real.stirMain y + corr2 y) =
        Mathri.Real.stirE y + 1 / (1260 * y ^ 5) - 1 / (1680 * y ^ 7) := by
      unfold Mathri.Real.stirE Mathri.Real.stirCorr corr2 lG
      field_simp; ring
    have h5 := abs_le.1 (h1.trans h2)
    rw [e, abs_le]
    generalize 1 / (1260 * y ^ 5) = u at *
    generalize 1 / (1680 * y ^ 7) = w at *
    norm_num at h5 h3 h4 ⊢
    constructor <;> linarith only [h5.1, h5.2, h3.1, h3.2, h4.1, h4.2]
  have k1 := abs_le.1 (key hh)
  have k2 := abs_le.1 (key (y := h + l) (by linarith only [hh, hl]))
  have e : Mathri.Real.stirMain (h + l) - Mathri.Real.stirMain h =
      (h - 1 / 2) * Real.log (1 + l / h) + l * Real.log (h + l) - l := by
    have e1 : Real.log (1 + l / h) = Real.log (h + l) - Real.log h := by
      rw [← Real.log_div hs0.ne' hh0.ne']; congr 1; field_simp
    unfold Mathri.Real.stirMain
    rw [e1]; ring
  rw [← e, abs_le]
  norm_num at k1 k2 ⊢
  constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2]

end Mathri.Special.Beta
