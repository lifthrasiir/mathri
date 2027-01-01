/-
Real analysis of the binary32 tier `p5` of the logarithms (`Mathri.Log.F32.PnFn`), `u = 2^-24`:

* `lt_abs_le_log`: `|w| ≤ 1.002·|log(1 + w)|` for `|w| ≤ 1/510`;
* `lt_sum`: the assembly of the roundings of `y = w²·c1 + (w·c0 + s)`, with FMA in any rounding mode or
  without in round-to-nearest.
-/
module

public import Mathri.Real.Log2
import Mathri.Real.Exp2
import Mathri.Log2.Table
import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log.LT

open Mathri.Log2

/-- `|w| ≤ 1.002·|log(1 + w)|` for `|w| ≤ 1/510`. -/
theorem lt_abs_le_log {w : ℝ} (hw : |w| ≤ 1 / 510) : |w| ≤ 1002 / 1000 * |Real.log (1 + w)| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hw
  have hp : 0 < 1 + w := by linarith only [n1]
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hp
  rcases le_or_gt 0 w with h | h
  · have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e, div_le_iff₀ hp] at l1
    have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith only [h])
    have := mul_le_mul_of_nonneg_left n2 h0
    rw [abs_of_nonneg h, abs_of_nonneg h0]; linarith only [l1, this, h0]
  · rw [abs_of_neg h, abs_of_neg (by linarith only [l2, h])]
    linarith only [l2, h]

/-- **The assembly.** `p` is `w²·c1`, `a` is `w·c0 + s`, `X = |ws|/L`. -/
theorem lt_sum {L S s w ws p c0 c1 a y Y φ σ η : ℝ} (hη0 : 0 ≤ η)
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) (hY : Y = S + Real.log (1 + ws) / L) (hs : |s - S| ≤ σ)
    (hw : |w - ws| ≤ 21 / 10 / 2 ^ 24 * |ws| + 2 * η) (hwW : |w| ≤ 1 / 500) (hsW : |ws| ≤ 1 / 510)
    (hc0 : |c0| * L ≤ 1001 / 1000) (hc1 : |c1| ≤ 1)
    (hp : |p - w * w * c1| ≤ 21 / 10 / 2 ^ 24 * (w * w) + 4 * η)
    (ha : |a - (w * c0 + s)| ≤ 101 / 100 / 2 ^ 24 * |w * c0| + 2 / 2 ^ 24 * |w * c0 + s| + 4 * η)
    (hy : |y - (p + a)| ≤ 2 / 2 ^ 24 * |p + a| + 2 * η)
    (hP : |w * c0 + w * w * c1 - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 403 / 100 / 2 ^ 24 * |Y| + 1001 / 1000 * (σ + φ * |w|) +
      33 / 10 / 2 ^ 24 * (|ws| / L) + 60 * η := by
  have hL0 : 0 < L := by linarith only [hL1]
  have w0 := abs_nonneg w
  have ws0 := abs_nonneg ws
  have y0 := abs_nonneg Y
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hs
  have hφw : 0 ≤ φ * |w| := (abs_nonneg _).trans hP
  have hww : |w| ≤ |ws| + (21 / 10 / 2 ^ 24 * |ws| + 2 * η) := by
    have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw]
  obtain ⟨X, hX⟩ : ∃ X, X = |ws| / L := ⟨_, rfl⟩
  have hXs : |ws| = X * L := by rw [hX]; field_simp
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hsX : |ws| ≤ 24 / 10 * X := by
    rw [hXs]; have := mul_le_mul_of_nonneg_left hL2 hX0; linarith only [this]
  -- `w²`
  have hW0 : 0 ≤ w * w := mul_self_nonneg w
  have hW1 : w * w ≤ 1 / 500 * |w| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hwW w0
  -- `w·c0`
  have hwc : |w * c0| ≤ 1002 / 1000 * X + 4 * η := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hww (abs_nonneg c0)
    have h2 : |ws| * |c0| ≤ 1001 / 1000 * X := by
      rw [hXs]; have := mul_le_mul_of_nonneg_left hc0 hX0; linarith only [this]
    have h3 : |c0| ≤ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg c0); linarith only [this, hc0]
    have h4 := mul_le_mul_of_nonneg_left h3 hη0
    linarith only [h1, h2, h4, hX0, hη0]
  -- the logarithm at `w` and `ws`
  have e2 : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤ 2105 / 1000 / 2 ^ 24 * X + 4 * η := by
    have h1 := log_one_add_sub hwW (hsW.trans (by norm_num)) (by norm_num : (1 : ℝ) / 500 < 1)
    rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have h3 : (2105 / 1000 / 2 ^ 24 * X + 4 * η) * L = 2105 / 1000 / 2 ^ 24 * |ws| + 4 * η * L := by
      rw [hXs]; ring
    rw [h3]
    refine h1.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hL1 hη0
    linarith only [hw, this, ws0, hη0]
  -- the exact value of the program's sum
  obtain ⟨V, hV⟩ : ∃ V, V = w * w * c1 + (w * c0 + s) := ⟨_, rfl⟩
  have e3 : |V - Y| ≤ φ * |w| + (2105 / 1000 / 2 ^ 24 * X + 4 * η) + σ := by
    have e : V - Y = (w * c0 + w * w * c1 - Real.log (1 + w) / L) +
        (Real.log (1 + w) / L - Real.log (1 + ws) / L) + (s - S) := by rw [hV, hY]; ring
    rw [e]
    have a1 := abs_add_le ((w * c0 + w * w * c1 - Real.log (1 + w) / L) +
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)) (s - S)
    have a2 := abs_add_le (w * c0 + w * w * c1 - Real.log (1 + w) / L)
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)
    linarith only [a1, a2, hP, e2, hs]
  have bV : |V| ≤ |Y| + (φ * |w| + (2105 / 1000 / 2 ^ 24 * X + 4 * η) + σ) := by
    have := abs_sub_abs_le_abs_sub V Y; linarith only [this, e3]
  have hwQ : |w * w * c1| ≤ w * w := by
    rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_of_le_one_right hW0 hc1
  have bA : |w * c0 + s| ≤ |V| + w * w := by
    have := abs_sub V (w * w * c1)
    rw [show V - w * w * c1 = w * c0 + s by rw [hV]; ring] at this
    linarith only [this, hwQ]
  have e4 : p + a - V = (p - w * w * c1) + (a - (w * c0 + s)) := by rw [hV]; ring
  have e5 : |p + a - V| ≤ (21 / 10 / 2 ^ 24 * (w * w) + 4 * η) +
      (101 / 100 / 2 ^ 24 * |w * c0| + 2 / 2 ^ 24 * |w * c0 + s| + 4 * η) := by
    rw [e4]; have := abs_add_le (p - w * w * c1) (a - (w * c0 + s)); linarith only [this, hp, ha]
  have bS : |p + a| ≤ |V| + ((21 / 10 / 2 ^ 24 * (w * w) + 4 * η) +
      (101 / 100 / 2 ^ 24 * |w * c0| + 2 / 2 ^ 24 * |w * c0 + s| + 4 * η)) := by
    have := abs_sub_abs_le_abs_sub (p + a) V; linarith only [this, e5]
  have e6 := abs_add_le ((y - (p + a)) + (p + a - V)) (V - Y)
  rw [show (y - (p + a)) + (p + a - V) + (V - Y) = y - Y by ring] at e6
  have e7 := abs_add_le (y - (p + a)) (p + a - V)
  rw [← hX]
  linarith only [e6, e7, hy, bS, e5, bA, bV, e3, hW1, hww, hsX, hX0, hη0, hσ, hφw, y0, hW0, hwc]

/-- **The bound**: `32u·|Y|`, from the size of `w` and the error of `s` for `k = 0` or `k ≠ 0`. -/
theorem lt_total {L S s w ws p c0 c1 a y Y φ : ℝ}
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) (hY : Y = S + Real.log (1 + ws) / L)
    (hw : |w - ws| ≤ 21 / 10 / 2 ^ 24 * |ws| + 2 * (1 / 2 ^ 150)) (hwW : |w| ≤ 1 / 500)
    (hsW : |ws| ≤ 1 / 510) (hc0 : |c0| * L ≤ 1001 / 1000) (hc1 : |c1| ≤ 1)
    (hp : |p - w * w * c1| ≤ 21 / 10 / 2 ^ 24 * (w * w) + 4 * (1 / 2 ^ 150))
    (ha : |a - (w * c0 + s)| ≤
      101 / 100 / 2 ^ 24 * |w * c0| + 2 / 2 ^ 24 * |w * c0 + s| + 4 * (1 / 2 ^ 150))
    (hy : |y - (p + a)| ≤ 2 / 2 ^ 24 * |p + a| + 2 * (1 / 2 ^ 150))
    (hP : |w * c0 + w * w * c1 - Real.log (1 + w) / L| ≤ φ * |w|) (hφ0 : 0 ≤ φ)
    (hφL : φ * (L * |Y|) ≤ 219 / 10 / 2 ^ 24 * |Y|) (hφ2 : φ ≤ 1)
    (hKEY : 1 / 2 ^ 26 ≤ L * |Y| ∧ |ws| ≤ 1013 / 1000 * (L * |Y|) ∧
        |s - S| ≤ 21 / 10 / 2 ^ 24 * |Y| + 5 * (1 / 2 ^ 150) ∨
      1 / 2 ^ 26 ≤ L * |Y| ∧ |ws| ≤ 7 / 1000 * (L * |Y|) ∧
        |s - S| ≤ 15 / 2 ^ 24 * |Y| + 5 * (1 / 2 ^ 150)) :
    |y - Y| ≤ 32 / 2 ^ 24 * |Y| := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 150 := by norm_num
  have hL0 : 0 < L := by linarith only [hL1]
  have hG0 := abs_nonneg Y
  have hLY : L * |Y| ≤ 24 / 10 * |Y| := mul_le_mul_of_nonneg_right hL2 hG0
  have hww : |w| ≤ 1001 / 1000 * |ws| + 2 * (1 / 2 ^ 150) := by
    have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw, abs_nonneg ws]
  have hXp : ∀ {β : ℝ}, |ws| ≤ β * (L * |Y|) → |ws| / L ≤ β * |Y| := fun {β} h => by
    rw [div_le_iff₀ hL0]; linarith only [h]
  have hφw : ∀ {β : ℝ}, 0 ≤ β → |ws| ≤ β * (L * |Y|) →
      φ * |w| ≤ 1001 / 1000 * β * (219 / 10 / 2 ^ 24 * |Y|) + 2 * (1 / 2 ^ 150) :=
    fun {β} hβ h => by
      have i1 := mul_le_mul_of_nonneg_left hww hφ0
      have i2 := mul_le_mul_of_nonneg_left h hφ0
      have i3 := mul_le_mul_of_nonneg_right hφ2 hη0
      have i4 := mul_le_mul_of_nonneg_left hφL hβ
      linarith only [i1, i2, i3, i4]
  rcases hKEY with ⟨hY26, hw1, hσ⟩ | ⟨hY26, hw1, hσ⟩
  · have hsum := lt_sum hη0 hL1 hL2 hY hσ hw hwW hsW hc0 hc1 hp ha hy hP
    linarith only [hsum, hXp hw1, hφw (by norm_num) hw1, hY26, hLY, hG0]
  · have hsum := lt_sum hη0 hL1 hL2 hY hσ hw hwW hsW hc0 hc1 hp ha hy hP
    linarith only [hsum, hXp hw1, hφw (by norm_num) hw1, hY26, hLY, hG0]

/-- `|log z| ≤ 0.357` on the range of `z`. -/
theorem lt_log_z {z : ℝ} (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100) : |Real.log z| ≤ 3570 / 10000 := by
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have l07 : Real.log (7 / 10) ≤ Real.log z := Real.log_le_log (by norm_num) hz7
  have l14 : Real.log z ≤ Real.log (141 / 100) := Real.log_le_log hz0 hz141
  have b1 := (Mathri.Real.log_mem_logSeries (7 / 10) (by norm_num) 21).1
  have b2 := (Mathri.Real.log_mem_logSeries (141 / 100) (by norm_num) 21).2
  have c1 : (-3570 / 10000 : ℚ) ≤ (logE 21 (7 / 10)).lo := by decide +kernel
  have c2 : (logE 21 (141 / 100)).hi ≤ (3570 / 10000 : ℚ) := by decide +kernel
  replace c1 := cast c1; replace c2 := cast c2
  unfold logE at c1 c2
  push_cast at b1 b2 c1 c2
  rw [abs_le]; constructor <;> linarith only [l07, l14, b1, b2, c1, c2]

/-- The part `s = T` where `k = 0`, off the interval of `1`. -/
theorem lt_s_zero {L t ρ ws Y : ℝ} (hL0 : 0 < L) (hwsb : |ws| ≤ 1 / 511)
    (hYS : Y = -Real.log ρ / L + Real.log (1 + ws) / L) (hw1 : |ws| ≤ 1013 / 1000 * (L * |Y|))
    (hln : |t * L + Real.log ρ| ≤ L * |t| * (1001 / 1000 / 2 ^ 24)) :
    |t - -Real.log ρ / L| ≤ 21 / 10 / 2 ^ 24 * |Y| := by
  have hG : 0 ≤ L * |Y| := mul_nonneg hL0.le (abs_nonneg _)
  have e : t - -Real.log ρ / L = (t * L + Real.log ρ) / L := by field_simp; ring
  rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  have ht2 : |t| * L ≤ 203 / 100 * (L * |Y|) + L * |t| * (1001 / 1000 / 2 ^ 24) := by
    have e2 : t * L = (t * L + Real.log ρ) + (Y * L - Real.log (1 + ws)) := by
      rw [hYS]; field_simp; ring
    have a1 := abs_add_le (t * L + Real.log ρ) (Y * L - Real.log (1 + ws))
    rw [← e2, abs_mul, abs_of_pos hL0] at a1
    have a2 := abs_sub (Y * L) (Real.log (1 + ws))
    rw [abs_mul, abs_of_pos hL0] at a2
    have a3 := log_one_add_sub (a := ws) (b := 0) (W := 1 / 511) hwsb (by simp) (by norm_num)
    rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at a3
    linarith only [a1, a2, a3, hln, hw1, hG]
  linarith only [hln, ht2, hG]

/-- The part `s` where `k ≠ 0`. -/
theorem lt_s_far {L k c t lr s Y η : ℝ} (hL0 : 0 < L) (hη0 : 0 ≤ η) (hk1 : 1 ≤ |k|) (hC0 : 0 ≤ c)
    (hG : 32 / 100 * |k| ≤ L * |Y|) (hcL : |c * L - Real.log 2| ≤ 1 / 2 ^ 24) (hlr : |lr| ≤ 36 / 100)
    (hln : |t * L + lr| ≤ L * |t| * (1001 / 1000 / 2 ^ 24))
    (es : |s - (k * c + t)| ≤ 101 / 100 / 2 ^ 24 * |k * c| + 2 / 2 ^ 24 * |k * c + t| + 4 * η) :
    |s - (k * Real.log 2 - lr) / L| ≤ 15 / 2 ^ 24 * |Y| + 5 * η := by
  have hG0 := abs_nonneg Y
  have hLG := mul_nonneg hL0.le hG0
  have hkL : |k| ≤ 3125 / 1000 * (L * |Y|) := by linarith only [hG]
  -- `S = k·C + T`, times `L`
  have e1 : |(k * c + t) * L - (k * Real.log 2 - lr)| ≤
      1 / 2 ^ 24 * |k| + L * |t| * (1001 / 1000 / 2 ^ 24) := by
    have e : (k * c + t) * L - (k * Real.log 2 - lr) = k * (c * L - Real.log 2) + (t * L + lr) := by ring
    rw [e]
    have a1 := abs_add_le (k * (c * L - Real.log 2)) (t * L + lr)
    rw [abs_mul k] at a1
    have a2 := mul_le_mul_of_nonneg_left hcL (abs_nonneg k)
    linarith only [a1, a2, hln]
  -- `|k·C|·L` and `|T|·L`
  have hkcL : |k * c| * L ≤ 2170 / 1000 * (L * |Y|) := by
    have hcl2 : c * L ≤ 6932 / 10000 := by
      have := (abs_le.1 hcL).2; linarith only [this, Real.log_two_lt_d9]
    rw [abs_mul, abs_of_nonneg hC0]
    have := mul_le_mul_of_nonneg_left hcl2 (abs_nonneg k)
    linarith only [this, hkL, abs_nonneg k, hG]
  have htL : L * |t| ≤ 1130 / 1000 * (L * |Y|) := by
    have e3 := abs_add_le (t * L + lr) (-lr)
    rw [abs_neg, add_neg_cancel_right, abs_mul, abs_of_pos hL0] at e3
    linarith only [e3, hln, hlr, hG, hk1, mul_nonneg hL0.le (abs_nonneg t)]
  have e2 : |(k * c + t) - (k * Real.log 2 - lr) / L| ≤ 45 / 10 / 2 ^ 24 * |Y| := by
    have e : (k * c + t) - (k * Real.log 2 - lr) / L =
        ((k * c + t) * L - (k * Real.log 2 - lr)) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [e1, htL, hkL, hLG]
  have e3 : |k * c| ≤ 2170 / 1000 * |Y| := by
    refine le_of_mul_le_mul_right ?_ hL0
    linarith only [hkcL]
  have e4 : |t| ≤ 1130 / 1000 * |Y| := by
    refine le_of_mul_le_mul_left ?_ hL0
    linarith only [htL]
  have e5 := abs_sub_le s (k * c + t) ((k * Real.log 2 - lr) / L)
  have e6 := abs_add_le (k * c) t
  linarith only [e2, e3, e4, e5, e6, es, hG0, hη0]

end Mathri.Log.LT
