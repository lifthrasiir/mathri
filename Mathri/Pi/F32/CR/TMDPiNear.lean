/-
The binary32 `sin(πr)` below the lanes of `Mathri.Pi.F32.CR.PiCert`, and the rounding near `1`.

For `x ∈ [π·2^-26, π·2^-25]` and `τ ≤ 1`, `sin(τx)/τ` and `sin x` are both `x` to within
`1685·2^-60·x` (`sin_lin`): a lane `W = sin x` stands for `V = sin(τx)`.

* `good_scaled`: `V` normal, `τ = 2^k`; rounding commutes with `2^k`, and `(V ± b)/τ` lie within
  the margin `3400·2^-60·W` of a lane that decides it.
* `good_sub`: `V` subnormal, `τ = 2^(j-123)`; the midpoints of the subnormal grid, divided by `τ`,
  are binary32 numbers, which a check of points keeps from `W`.
* `round_one`, `round_tiny`: reals near `1`, near `2^-126`.
-/
module

public import Mathri.F32.RoundScale
public import Mathri.F32.ScaleReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `sin(τx)/τ` and `sin x` are `x` to within `1685·2^-60·x`, for `x ≤ π·2^-25`, `0 < τ ≤ 1`. -/
private theorem sin_lin {x τ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2 ^ 25) (hτ0 : 0 < τ) (hτ : τ ≤ 1) :
    x - 1685 / 2 ^ 60 * x ≤ sin (τ * x) / τ ∧ sin (τ * x) / τ ≤ x := by
  have hp := pi_lt_d4
  have hxc : x ≤ 3.1416 / 2 ^ 25 := by
    have : π / 2 ^ 25 ≤ 3.1416 / 2 ^ 25 := by gcongr
    linarith only [hx, this]
  set y := τ * x with hy
  have hy0 : 0 ≤ y := mul_nonneg hτ0.le hx0
  have hyx : y ≤ x := by
    have := mul_le_mul_of_nonneg_right hτ hx0; rw [one_mul] at this; exact this
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith only [hyx, hxc]
  have sb := (abs_le.1 (sin_bound hy1)).1
  rw [abs_of_nonneg hy0] at sb
  have hx2 : x ^ 2 ≤ 9.87 / 2 ^ 50 := by
    have := pow_le_pow_left₀ hx0 hxc 2
    have e : ((3.1416 : ℝ) / 2 ^ 25) ^ 2 ≤ 9.87 / 2 ^ 50 := by norm_num
    linarith only [this, e]
  have e3 : y ^ 3 ≤ y * x ^ 2 := by
    rw [pow_succ', show y ^ 2 = y * y by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hy0, hyx]) hy0
  have e5 : y ^ 5 ≤ y * x ^ 4 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyx 4) hy0
  have hx4 : x ^ 4 ≤ 98 / 2 ^ 100 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]
    have := pow_le_pow_left₀ (by positivity) hx2 2
    linarith only [this, (by norm_num : ((9.87 : ℝ) / 2 ^ 50) ^ 2 ≤ 98 / 2 ^ 100)]
  have h3 : y * x ^ 2 / 6 ≤ y * (9.87 / 2 ^ 50) / 6 := by gcongr
  have h5 : y * x ^ 4 / 100 ≤ y * (98 / 2 ^ 100) / 100 := by gcongr
  have hsl : y - 1685 / 2 ^ 60 * y ≤ sin y := by
    have : 9.87 / 2 ^ 50 / 6 + 0.98 / 2 ^ 100 ≤ (1685 : ℝ) / 2 ^ 60 := by norm_num
    nlinarith only [sb, e3, e5, h3, h5, this, hy0]
  constructor
  · rw [le_div_iff₀ hτ0]
    have : (x - 1685 / 2 ^ 60 * x) * τ = y - 1685 / 2 ^ 60 * y := by rw [hy]; ring
    rw [this]; exact hsl
  · rw [div_le_iff₀ hτ0]
    have := sin_le hy0
    linarith only [this, hy, mul_comm τ x]

/-- A real within `2^-25` of `1` rounds to `1`. -/
theorem round_one {z : ℝ} (h : |z - 1| < 1 / 2 ^ 25) : Model.roundAt fmt z = 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hm := roundAt_mul_ulp (z := z) (KB := -1) (by norm_num; linarith only [h2])
    (Or.inl (by norm_num; linarith only [h1]))
  rw [show ulpE (-1) = -24 by unfold ulpE; norm_num] at hm
  have := roundAt_eq_pow (z := z) (K := -24) (T := 0) (by norm_num) (by norm_num) hm
    (by norm_num; norm_num at h; linarith only [h, abs_nonneg (z - 1)] )
  simpa using this

/-- A real within `2^-150` of `2^-126` rounds to `2^-126`. -/
theorem round_tiny {z : ℝ} (h : |z - 2 ^ (-126 : ℤ)| < 1 / 2 ^ 150) :
    Model.roundAt fmt z = 2 ^ (-126 : ℤ) :=
  roundAt_eq_pow (K := -149) (T := -126) (by norm_num) (by norm_num) (roundAt_mul_of_le z le_rfl)
    (by
      have e : (2 : ℝ) ^ (-149 : ℤ) / 2 = 1 / 2 ^ 150 := by norm_num
      rw [e]; exact h)

theorem pi_bounds : 3.14 < π ∧ π < 3.15 := ⟨by linarith only [pi_gt_d2], by linarith only [pi_lt_d2]⟩

/-- **`V = sin(τx)` normal, `τ = 2^k`**: if a lane `W = sin x` decides `W ± 3400·2^-60·W`, then
`V ± b` round alike, `b = 25·2^-54·V + 2^-190`. -/
theorem good_scaled {x τ : ℝ} {k : ℤ} (hτ : τ = 2 ^ k) (hk1 : k ≤ -1) (hk2 : -102 ≤ k)
    (hx1 : π / 2 ^ 26 ≤ x) (hx2 : x ≤ π / 2 ^ 25)
    (hW : Model.roundAt fmt (sin x - 3400 / 2 ^ 60 * sin x) =
      Model.roundAt fmt (sin x + 3400 / 2 ^ 60 * sin x))
    (hV : 2 ^ (-126 : ℤ) ≤ sin (τ * x) - (25 / 2 ^ 54 * sin (τ * x) + 1 / 2 ^ 190)) :
    Model.roundAt fmt (sin (τ * x) - (25 / 2 ^ 54 * sin (τ * x) + 1 / 2 ^ 190)) =
      Model.roundAt fmt (sin (τ * x) + (25 / 2 ^ 54 * sin (τ * x) + 1 / 2 ^ 190)) := by
  have hτ0 : 0 < τ := by rw [hτ]; exact zpow_pos (by norm_num) k
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hτ2 : 1 / τ ≤ 2 ^ 102 := by
    rw [hτ, div_le_iff₀ (zpow_pos (by norm_num) k), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by push_cast; omega)
  have hpb := pi_bounds
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  obtain ⟨v1, v2⟩ := sin_lin hx0 hx2 hτ0 hτ1
  obtain ⟨w1, w2⟩ := sin_lin hx0 hx2 one_pos le_rfl
  simp only [one_mul, div_one] at w1 w2
  set V := sin (τ * x)
  set W := sin x
  set b := 25 / 2 ^ 54 * V + 1 / 2 ^ 190
  set β := 3400 / 2 ^ 60 * W
  -- `b/τ ≤ 25·2^-54·x + 2^-88`
  have hbt : b / τ ≤ 25 / 2 ^ 54 * x + 1 / 2 ^ 88 := by
    have e : b / τ = 25 / 2 ^ 54 * (V / τ) + 1 / 2 ^ 190 * (1 / τ) := by simp only [b]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hτ2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 190)
    have h2 := mul_le_mul_of_nonneg_left v2 (by norm_num : (0 : ℝ) ≤ 25 / 2 ^ 54)
    have e2 : (1 : ℝ) / 2 ^ 190 * 2 ^ 102 = 1 / 2 ^ 88 := by norm_num
    linarith only [this, h2, e2]
  have hb0 : 0 ≤ b / τ := by
    have : 0 ≤ V := by
      have := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hτ0.le hx0)
        (by nlinarith only [hτ1, hx2, hpb.1, hx0, hτ0])
      exact this
    positivity
  have hβ : 1685 / 2 ^ 60 * x + 25 / 2 ^ 54 * x + 1 / 2 ^ 88 ≤ β := by
    have hW1 : 3400 / 2 ^ 60 * (x - 1685 / 2 ^ 60 * x) ≤ β := by
      simp only [β]; exact mul_le_mul_of_nonneg_left w1 (by norm_num)
    have hxl : 3.14 / 2 ^ 26 ≤ x := le_trans (by gcongr; exact hpb.1.le) hx1
    nlinarith only [hW1, hxl]
  set u := (V - b) / τ
  set v := (V + b) / τ
  have hu : W - β ≤ u := by
    have : u = V / τ - b / τ := by simp only [u]; ring
    rw [this]; linarith only [v1, hbt, hβ, w2]
  have hv : v ≤ W + β := by
    have : v = V / τ + b / τ := by simp only [v]; ring
    rw [this]; linarith only [v2, hbt, hβ, w1]
  have huv : u ≤ v := by
    have : u = V / τ - b / τ := by simp only [u]; ring
    have : v = V / τ + b / τ := by simp only [v]; ring
    linarith only [hb0, ‹u = _›, this]
  have r1 := Model.roundAt_mono fmt hu
  have r2 := Model.roundAt_mono fmt huv
  have r3 := Model.roundAt_mono fmt hv
  have ruv : Model.roundAt fmt u = Model.roundAt fmt v := by
    rw [hW] at r1; exact le_antisymm r2 (r3.trans r1)
  -- scale back
  have hWb : (2 : ℝ) ^ (-126 : ℤ) ≤ W - β := by
    have hxl : 3.14 / 2 ^ 26 ≤ x := le_trans (by gcongr; exact hpb.1.le) hx1
    have : β ≤ 3400 / 2 ^ 60 * x := mul_le_mul_of_nonneg_left w2 (by norm_num)
    have e : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    rw [e]; nlinarith only [w1, this, hxl]
  have h126 : (0 : ℝ) < 2 ^ (-126 : ℤ) := zpow_pos (by norm_num) _
  have hu0 : 0 ≤ u := by linarith only [hWb, hu, h126]
  have hu126 : (2 : ℝ) ^ (-126 : ℤ) ≤ |u| := by
    rw [abs_of_nonneg hu0]; linarith only [hWb, hu]
  have hv126 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v| := by
    rw [abs_of_nonneg (by linarith only [hu0, huv])]; linarith only [hWb, hu, huv]
  have eu : u * 2 ^ k = V - b := by simp only [u]; rw [← hτ]; field_simp
  have ev : v * 2 ^ k = V + b := by simp only [v]; rw [← hτ]; field_simp
  have hVb : (2 : ℝ) ^ (-126 : ℤ) ≤ |V - b| := le_trans hV (le_abs_self _)
  have hVb' : (2 : ℝ) ^ (-126 : ℤ) ≤ |V + b| := by
    have : V - b ≤ V + b := by linarith only [hb0, mul_nonneg hb0 hτ0.le,
      (div_mul_cancel₀ b hτ0.ne' : b / τ * τ = b)]
    exact le_trans (le_trans hV this) (le_abs_self _)
  rw [← eu, ← ev, roundAt_mul_two_zpow k hu126 (by rw [eu]; exact hVb),
    roundAt_mul_two_zpow k hv126 (by rw [ev]; exact hVb'), ruv]

/-- **`V = sin(τx)` subnormal, `τ = 2^(j-123)`**: if no binary32 number lies within
`K·2^-60·W` of a lane `W = sin x`, `3·2^j·K ≥ 3·2^j·3400 + 2^19`, then `V ± b` round alike. -/
theorem good_sub {x τ : ℝ} {j : ℕ} (hj : j ≤ 21) (hτ : τ = 2 ^ ((j : ℤ) - 123))
    (hx1 : π / 2 ^ 26 ≤ x) (hx2 : x ≤ π / 2 ^ 25) {K : ℕ}
    (hK : 3 * 2 ^ j * 3400 + 2 ^ 19 ≤ 3 * 2 ^ j * K)
    (hfar : ∀ (n : ℕ) (e : ℤ), -149 ≤ e → n < 2 ^ 24 →
      |(n : ℝ) * 2 ^ e - sin x| ≤ K / 2 ^ 60 * sin x → False)
    (hV : sin (τ * x) < 2 ^ (-126 : ℤ)) (hV0 : 1 / 2 ^ 148 ≤ sin (τ * x)) :
    Model.roundAt fmt (sin (τ * x) - (25 / 2 ^ 54 * sin (τ * x) + 1 / 2 ^ 190)) =
      Model.roundAt fmt (sin (τ * x) + (25 / 2 ^ 54 * sin (τ * x) + 1 / 2 ^ 190)) := by
  have hτ0 : 0 < τ := by rw [hτ]; exact zpow_pos (by norm_num) _
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpb := pi_bounds
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  obtain ⟨v1, v2⟩ := sin_lin hx0 hx2 hτ0 hτ1
  obtain ⟨w1, w2⟩ := sin_lin hx0 hx2 one_pos le_rfl
  simp only [one_mul, div_one] at w1 w2
  set V := sin (τ * x)
  set W := sin x
  set b := 25 / 2 ^ 54 * V + 1 / 2 ^ 190
  have hxl : 3.14 / 2 ^ 26 ≤ x := le_trans (by gcongr; exact hpb.1.le) hx1
  have hV126 : V < 1 / 2 ^ 126 := by rw [show (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) by norm_num]; exact hV
  have hb : b < 1 / 2 ^ 170 := by simp only [b]; nlinarith only [hV126]
  have hb0 : 0 ≤ b := by simp only [b]; nlinarith only [hV0]
  -- no midpoint of the subnormal grid within `b` of `V`
  have hmid : ∀ M : ℕ, b < |V - (2 * M + 1) / 2 ^ 150| := by
    intro M
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    have hn : 2 * M + 1 < 2 ^ 24 := by
      have : ((2 * M + 1 : ℕ) : ℝ) < 2 ^ 24 + 1 := by
        push_cast
        have : (2 * M + 1 : ℝ) / 2 ^ 150 < (2 ^ 24 + 1) / 2 ^ 150 := by
          have e : ((2 : ℝ) ^ 24 + 1) / 2 ^ 150 = 1 / 2 ^ 126 + 1 / 2 ^ 150 := by norm_num
          rw [e]; linarith only [c1, hV126, hb]
        exact (div_lt_div_iff_of_pos_right (by positivity)).1 this
      have : 2 * M + 1 < 2 ^ 24 + 1 := by exact_mod_cast this
      omega
    refine hfar (2 * M + 1) (-27 - j) (by omega) hn ?_
    -- `(2M+1)·2^(-27-j) = p0/τ`
    have ep : ((2 * M + 1 : ℕ) : ℝ) * 2 ^ (-27 - (j : ℤ)) = (2 * M + 1) / 2 ^ 150 / τ := by
      rw [hτ, div_div, ← zpow_natCast (2 : ℝ) 150, ← zpow_add₀ (by norm_num)]
      push_cast
      rw [div_eq_mul_inv, ← zpow_neg]; congr 2; ring
    rw [ep]
    have hbt : b / τ ≤ 25 / 2 ^ 54 * x + 1 / 2 ^ (67 + j) := by
      have e : b / τ = 25 / 2 ^ 54 * (V / τ) + 1 / 2 ^ 190 * (1 / τ) := by simp only [b]; ring
      have e2 : (1 : ℝ) / 2 ^ 190 * (1 / τ) = 1 / 2 ^ (67 + j) := by
        have hτ' : τ = 2 ^ j / 2 ^ 123 := by
          rw [hτ, zpow_sub₀ (by norm_num)]; norm_cast
        rw [hτ', show 190 = 123 + 67 by norm_num, pow_add, pow_add]; field_simp
      rw [e, e2]
      have := mul_le_mul_of_nonneg_left v2 (by norm_num : (0 : ℝ) ≤ 25 / 2 ^ 54)
      linarith only [this]
    have hd : |(2 * M + 1) / 2 ^ 150 / τ - V / τ| ≤ b / τ := by
      rw [← sub_div, abs_div, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact hc) hτ0.le
    have hVW : |V / τ - W| ≤ 1685 / 2 ^ 60 * x := by
      rw [abs_le]; constructor <;> linarith only [v1, v2, w1, w2]
    have hKr : (3400 : ℝ) + 2 ^ 19 / (3 * 2 ^ j) ≤ K := by
      have : ((3 * 2 ^ j * 3400 + 2 ^ 19 : ℕ) : ℝ) ≤ ((3 * 2 ^ j * K : ℕ) : ℝ) := by exact_mod_cast hK
      push_cast at this
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith only [this]
    have hW0 : 0 ≤ W := le_trans (by nlinarith only [hxl]) w1
    have hm1 : (3400 + 2 ^ 19 / (3 * 2 ^ j)) / 2 ^ 60 * W ≤ K / 2 ^ 60 * W := by gcongr
    have hm2 : 25 / 2 ^ 54 * x + 1 / 2 ^ (67 + j) + 1685 / 2 ^ 60 * x ≤
        (3400 + 2 ^ 19 / (3 * 2 ^ j)) / 2 ^ 60 * W := by
      have hWl : x - 1685 / 2 ^ 60 * x ≤ W := w1
      have e : (3400 + 2 ^ 19 / (3 * 2 ^ j)) / 2 ^ 60 * W =
          3400 / 2 ^ 60 * W + (1 / (3 * 2 ^ (41 + j) : ℝ)) * W := by
        rw [pow_add]; field_simp
      rw [e]
      have a1 : 3400 / 2 ^ 60 * (x - 1685 / 2 ^ 60 * x) ≤ 3400 / 2 ^ 60 * W :=
        mul_le_mul_of_nonneg_left hWl (by norm_num)
      have a2 : (1 / (3 * 2 ^ (41 + j) : ℝ)) * (x - 1685 / 2 ^ 60 * x) ≤
          (1 / (3 * 2 ^ (41 + j) : ℝ)) * W := mul_le_mul_of_nonneg_left hWl (by positivity)
      have a3 : (1 : ℝ) / 2 ^ (67 + j) ≤ (1 / (3 * 2 ^ (41 + j) : ℝ)) * (x - 1685 / 2 ^ 60 * x) := by
        rw [show (67 + j) = 26 + (41 + j) by ring, pow_add]
        have hq : (0 : ℝ) < 2 ^ (41 + j) := by positivity
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        field_simp
        nlinarith only [hxl, hq]
      nlinarith only [a1, a2, a3, hxl]
    calc |(2 * M + 1) / 2 ^ 150 / τ - W|
        ≤ |(2 * M + 1) / 2 ^ 150 / τ - V / τ| + |V / τ - W| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hd, hVW, hbt, hm1, hm2]
  -- the grid point nearest to `V`
  set N := ⌊V * 2 ^ 149 + 1 / 2⌋₊ with hN
  have hV0' : 0 ≤ V * 2 ^ 149 + 1 / 2 := by have := hV0; positivity
  have hN1 := Nat.floor_le hV0'
  have hN2 := Nat.lt_floor_add_one (V * 2 ^ 149 + 1 / 2)
  rw [← hN] at hN1 hN2
  have hN0 : 1 ≤ N := by
    have : (1 : ℝ) ≤ V * 2 ^ 149 + 1 / 2 := by
      have : (2 : ℝ) ≤ V * 2 ^ 149 := by
        have := mul_le_mul_of_nonneg_right hV0 (by positivity : (0 : ℝ) ≤ 2 ^ 149)
        norm_num at this ⊢; linarith only [this]
      linarith only [this]
    exact Nat.one_le_iff_ne_zero.2 (fun h => by rw [h] at hN2; norm_num at hN2; linarith only [hN2, this])
  have hlo := hmid (N - 1)
  have hhi := hmid N
  have e1 : (2 * ((N - 1 : ℕ) : ℝ) + 1) / 2 ^ 150 = (N : ℝ) / 2 ^ 149 - 1 / 2 ^ 150 := by
    rw [Nat.cast_sub hN0]; push_cast; field_simp; ring
  have e2 : (2 * (N : ℝ) + 1) / 2 ^ 150 = (N : ℝ) / 2 ^ 149 + 1 / 2 ^ 150 := by field_simp
  rw [e1] at hlo
  rw [e2] at hhi
  have hVl : (N : ℝ) / 2 ^ 149 - 1 / 2 ^ 150 ≤ V := by
    have : (N : ℝ) ≤ V * 2 ^ 149 + 1 / 2 := hN1
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    nlinarith only [this]
  have hVh : V ≤ (N : ℝ) / 2 ^ 149 + 1 / 2 ^ 150 := by
    have : V * 2 ^ 149 + 1 / 2 < N + 1 := hN2
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith only [this]
  rw [abs_of_nonneg (by linarith only [hVl])] at hlo
  rw [abs_of_nonpos (by linarith only [hVh])] at hhi
  -- the binade of `V`
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV0
  obtain ⟨KB, h1, h2⟩ := exists_mem_Ico_zpow hVp (by norm_num : (1 : ℝ) < 2)
  have hKB1 : KB ≤ -127 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, h1, hV]
  have hKB2 : -148 ≤ KB := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-148 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-148 : ℤ) = 1 / 2 ^ 148 := by norm_num
    exact absurd (h2.trans_le (this.trans e.le)) (not_lt.2 hV0)
  have hU : ulpE KB = -149 := by unfold ulpE; omega
  refine good_of_near (V := V) (b := b) (KB := KB) (by omega) h1 h2 hb0 ?_ (N := N) ?_
  · simp only [b]; nlinarith only [hV0]
  · intro z hz
    rw [hU, show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, abs_lt]
    have e3 : (N : ℝ) * (1 / 2 ^ 149) = N / 2 ^ 149 := by ring
    rw [e3]
    rcases hz with rfl | rfl <;> constructor <;> linarith only [hlo, hhi, hb0, hVl, hVh]

end Mathri.Pi.F32.CR
