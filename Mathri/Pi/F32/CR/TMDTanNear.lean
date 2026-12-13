/-
The binary32 `tan(πr)` below the lanes of `T 26`, `r < 2^-26`.

For `x ∈ [π·2^-26, π·2^-25]` and `τ ≤ 1`, `tan(τx)/τ` lies in `[x, x + τ²x³]` (`tan_lin`): a lane
`W = x` stands for `V = tan(τx)`.

* `tgood_scaled`: `V` normal, `τ = 2^k`, `k ≤ -1`; rounding commutes with `2^k`, and `(V ± b)/τ`
  lie within the margin `7600·2^-60·x` of the lane.
* `tgood_sub`: `V` subnormal, `τ = 2^(j-123)`; the midpoints of the subnormal grid, divided by `τ`,
  are binary32 numbers, which a check of points keeps from `x`.
-/
module

public import Mathri.Pi.F32.CR.TMDPiNear
import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `y ≤ tan y ≤ y + y³`, `0 < y ≤ 1/2`. -/
theorem tan_cube {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) : y ≤ tan y ∧ tan y ≤ y + y ^ 3 := by
  have hp := pi_bounds
  have hc := one_sub_sq_div_two_le_cos (x := y)
  have hc0 : 0 < 1 - y ^ 2 / 2 := by nlinarith only [h0, h1]
  have hcos : 0 < cos y := lt_of_lt_of_le hc0 hc
  refine ⟨(lt_tan h0 (by linarith only [h1, hp.1])).le, ?_⟩
  rw [tan_eq_sin_div_cos, div_le_iff₀ hcos]
  have hs := sin_le h0.le
  have hy3 : 0 ≤ y + y ^ 3 := by positivity
  have : (y + y ^ 3) * (1 - y ^ 2 / 2) ≤ (y + y ^ 3) * cos y := mul_le_mul_of_nonneg_left hc hy3
  have h3 : 0 ≤ y ^ 3 * (1 - y ^ 2) := mul_nonneg (by positivity) (by nlinarith only [h0, h1])
  have key : y ≤ (y + y ^ 3) * (1 - y ^ 2 / 2) := by nlinarith only [h3]
  linarith only [this, hs, key]

/-- `x ≤ tan(τx)/τ ≤ x + τ²x³`, `0 < x ≤ 1/2`, `0 < τ ≤ 1`. -/
private theorem tan_lin {x τ : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (hτ0 : 0 < τ) (hτ : τ ≤ 1) :
    x ≤ tan (τ * x) / τ ∧ tan (τ * x) / τ ≤ x + τ ^ 2 * x ^ 3 := by
  have hy0 : 0 < τ * x := mul_pos hτ0 hx0
  have hy1 : τ * x ≤ 1 / 2 := by nlinarith only [hτ, hx, hx0]
  obtain ⟨a1, a2⟩ := tan_cube hy0 hy1
  constructor
  · rw [le_div_iff₀ hτ0]; linarith only [a1]
  · rw [div_le_iff₀ hτ0]; nlinarith only [a2]

/-- `b ≤ 2^-48·V + 2^-189·(1 + 2^-18)` for the bound of the axiom, `πr ≤ 2^-20`. -/
theorem pifB_small {r : ℝ} (h0 : 0 < r) (h1 : π * r ≤ 1 / 2 ^ 20) :
    0 ≤ tan (π * r) ∧
      1 / 2 ^ 48 * |tan (π * r)| + 2 * (1 / 2 ^ 190 * (1 + |tan (π * r)|) / |cos (π * r)|) ≤
        1 / 2 ^ 48 * tan (π * r) + 1 / 2 ^ 189 * (1 + 1 / 2 ^ 18) := by
  have hy0 : 0 < π * r := mul_pos pi_pos h0
  obtain ⟨t1, t2⟩ := tan_cube hy0 (by linarith only [h1])
  have hT0 : 0 ≤ tan (π * r) := by linarith only [t1, hy0]
  have hc := one_sub_sq_div_two_le_cos (x := π * r)
  have hy2 : (π * r) ^ 2 ≤ 1 / 2 ^ 40 := by
    have := pow_le_pow_left₀ hy0.le h1 2; norm_num at this ⊢; linarith only [this]
  have hy3 : (π * r) ^ 3 ≤ 1 / 2 ^ 60 := by
    have := pow_le_pow_left₀ hy0.le h1 3; norm_num at this ⊢; linarith only [this]
  have hc1 : 1 - 1 / 2 ^ 41 ≤ cos (π * r) := by linarith only [hc, hy2]
  have hcp : 0 < cos (π * r) := lt_of_lt_of_le (by norm_num) hc1
  refine ⟨hT0, ?_⟩
  rw [abs_of_nonneg hT0, abs_of_pos hcp]
  have hT1 : tan (π * r) ≤ 1 / 2 ^ 19 := by linarith only [t2, h1, hy3]
  have hq : (1 + tan (π * r)) / cos (π * r) ≤ 1 + 1 / 2 ^ 18 := by
    rw [div_le_iff₀ hcp]
    have := mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 18)
    have e : (1 + 1 / 2 ^ 19 : ℝ) ≤ (1 + 1 / 2 ^ 18) * (1 - 1 / 2 ^ 41) := by norm_num
    linarith only [this, e, hT1]
  have e : 2 * (1 / 2 ^ 190 * (1 + tan (π * r)) / cos (π * r)) =
      1 / 2 ^ 189 * ((1 + tan (π * r)) / cos (π * r)) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 189)
  linarith only [this]

/-- **`V = tan(τx)` normal, `τ = 2^k`, `k ≤ -1`**: if the lane `x` decides `x ± 7600·2^-60·x`, then
`V ± b` round alike, `b ≤ 2^-48·V + 2^-188`. -/
theorem tgood_scaled {x τ b : ℝ} {k : ℤ} (hτ : τ = 2 ^ k) (hk1 : k ≤ -1) (hk2 : -103 ≤ k)
    (hx1 : π / 2 ^ 26 ≤ x) (hx2 : x ≤ π / 2 ^ 25)
    (hW : Model.roundAt fmt (x - 7600 / 2 ^ 60 * x) = Model.roundAt fmt (x + 7600 / 2 ^ 60 * x))
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2 ^ 48 * tan (τ * x) + 1 / 2 ^ 188)
    (hV : 2 ^ (-126 : ℤ) ≤ tan (τ * x) - b) :
    Model.roundAt fmt (tan (τ * x) - b) = Model.roundAt fmt (tan (τ * x) + b) := by
  have hτ0 : 0 < τ := by rw [hτ]; exact zpow_pos (by norm_num) k
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ]
    calc (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hτ2 : 1 / τ ≤ 2 ^ 103 := by
    rw [hτ, div_le_iff₀ (zpow_pos (by norm_num) k), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by push_cast; omega)
  have hpb := pi_bounds
  have hxl : 3.14 / 2 ^ 26 ≤ x := le_trans (by gcongr; exact hpb.1.le) hx1
  have hxh : x ≤ 3.15 / 2 ^ 25 := le_trans hx2 (by gcongr; exact hpb.2.le)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hxl
  obtain ⟨v1, v2⟩ := tan_lin hx0 (by linarith only [hxh]) hτ0 (by linarith only [hτ1])
  set V := tan (τ * x)
  have hx2' : x ^ 2 ≤ 9.93 / 2 ^ 50 := by
    have := pow_le_pow_left₀ hx0.le hxh 2; norm_num at this ⊢; linarith only [this]
  have hτsq : τ ^ 2 ≤ 1 / 4 := by nlinarith only [hτ1, hτ0]
  -- `V/τ ≤ x + x³/4 ≤ x + 2550·2^-60·x`
  have hc3 : τ ^ 2 * x ^ 3 ≤ 2550 / 2 ^ 60 * x := by
    have : τ ^ 2 * x ^ 2 ≤ 1 / 4 * (9.93 / 2 ^ 50) :=
      mul_le_mul hτsq hx2' (by positivity) (by norm_num)
    have e : τ ^ 2 * x ^ 3 = (τ ^ 2 * x ^ 2) * x := by ring
    rw [e]
    calc τ ^ 2 * x ^ 2 * x ≤ 1 / 4 * (9.93 / 2 ^ 50) * x := mul_le_mul_of_nonneg_right this hx0.le
      _ ≤ 2550 / 2 ^ 60 * x := mul_le_mul_of_nonneg_right (by norm_num) hx0.le
  have hVt : V / τ ≤ x + 2550 / 2 ^ 60 * x := by linarith only [v2, hc3]
  -- `b/τ ≤ 2^-48·(V/τ) + 2^-85`
  have hbt : b / τ ≤ 1 / 2 ^ 48 * (V / τ) + 1 / 2 ^ 85 := by
    have e : (1 / 2 ^ 48 * V + 1 / 2 ^ 188) / τ = 1 / 2 ^ 48 * (V / τ) + 1 / 2 ^ 188 * (1 / τ) := by
      ring
    have h1 := div_le_div_of_nonneg_right hb hτ0.le
    have h2 := mul_le_mul_of_nonneg_left hτ2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 188)
    have e2 : (1 : ℝ) / 2 ^ 188 * 2 ^ 103 = 1 / 2 ^ 85 := by norm_num
    linarith only [h1, e, h2, e2]
  have hb86 : (1 : ℝ) / 2 ^ 85 ≤ 1 / 2 ^ 59 * x := by nlinarith only [hxl]
  have hβ : b / τ ≤ 4100 / 2 ^ 60 * x := by
    have : 1 / 2 ^ 48 * (V / τ) ≤ 1 / 2 ^ 48 * (x + 2550 / 2 ^ 60 * x) :=
      mul_le_mul_of_nonneg_left hVt (by norm_num)
    nlinarith only [hbt, this, hb86, hx0]
  have hb0t : 0 ≤ b / τ := div_nonneg hb0 hτ0.le
  set u := (V - b) / τ
  set v := (V + b) / τ
  have eu : u = V / τ - b / τ := by simp only [u]; ring
  have ev : v = V / τ + b / τ := by simp only [v]; ring
  have hu : x - 7600 / 2 ^ 60 * x ≤ u := by rw [eu]; nlinarith only [v1, hβ, hx0]
  have hv : v ≤ x + 7600 / 2 ^ 60 * x := by rw [ev]; nlinarith only [hVt, hβ, hx0]
  have huv : u ≤ v := by rw [eu, ev]; linarith only [hb0t]
  have r1 := Model.roundAt_mono fmt hu
  have r2 := Model.roundAt_mono fmt huv
  have r3 := Model.roundAt_mono fmt hv
  have ruv : Model.roundAt fmt u = Model.roundAt fmt v := by
    rw [hW] at r1; exact le_antisymm r2 (r3.trans r1)
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
  have hu126 : (2 : ℝ) ^ (-126 : ℤ) ≤ |u| := by
    rw [e126, abs_of_nonneg (by nlinarith only [hu, hxl])]; nlinarith only [hu, hxl]
  have hv126 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v| := by
    rw [e126, abs_of_nonneg (by nlinarith only [hu, hxl, huv])]; nlinarith only [hu, hxl, huv]
  have eu' : u * 2 ^ k = V - b := by simp only [u]; rw [← hτ]; field_simp
  have ev' : v * 2 ^ k = V + b := by simp only [v]; rw [← hτ]; field_simp
  have hVb : (2 : ℝ) ^ (-126 : ℤ) ≤ |V - b| := le_trans hV (le_abs_self _)
  have hVb' : (2 : ℝ) ^ (-126 : ℤ) ≤ |V + b| :=
    le_trans (le_trans hV (by linarith only [hb0])) (le_abs_self _)
  rw [← eu', ← ev', roundAt_mul_two_zpow k hu126 (by rw [eu']; exact hVb),
    roundAt_mul_two_zpow k hv126 (by rw [ev']; exact hVb'), ruv]

/-- **`V = tan(τx)` subnormal, `τ = 2^(j-123)`**: if no binary32 number lies within `K·2^-60·x`
of `x`, `3·2^j·K ≥ 3·2^j·4100 + 2^20`, then `V ± b` round alike, `b ≤ 2^-48·V + 2^-189·(1 + 2^-18)`. -/
theorem tgood_sub {x τ b : ℝ} {j : ℕ} (hj : j ≤ 21) (hτ : τ = 2 ^ ((j : ℤ) - 123))
    (hx1 : π / 2 ^ 26 ≤ x) (hx2 : x ≤ π / 2 ^ 25) {K : ℕ}
    (hK : 3 * 2 ^ j * 4100 + 2 ^ 20 ≤ 3 * 2 ^ j * K)
    (hfar : ∀ (n : ℕ) (e : ℤ), -149 ≤ e → n < 2 ^ 24 →
      |(n : ℝ) * 2 ^ e - x| ≤ K / 2 ^ 60 * x → False)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2 ^ 48 * tan (τ * x) + 1 / 2 ^ 189 * (1 + 1 / 2 ^ 18))
    (hV : tan (τ * x) < 2 ^ (-126 : ℤ)) (hV0 : 1 / 2 ^ 148 ≤ tan (τ * x)) :
    Model.roundAt fmt (tan (τ * x) - b) = Model.roundAt fmt (tan (τ * x) + b) := by
  have hτ0 : 0 < τ := by rw [hτ]; exact zpow_pos (by norm_num) _
  have hτ' : τ = 2 ^ j / 2 ^ 123 := by rw [hτ, zpow_sub₀ (by norm_num)]; norm_cast
  have hτs : τ ≤ 1 / 2 ^ 102 := by
    rw [hτ', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ^ j ≤ 2 ^ 21 := pow_le_pow_right₀ (by norm_num) hj
    norm_num at this ⊢; linarith only [this]
  have hpb := pi_bounds
  have hxl : 3.14 / 2 ^ 26 ≤ x := le_trans (by gcongr; exact hpb.1.le) hx1
  have hxh : x ≤ 3.15 / 2 ^ 25 := le_trans hx2 (by gcongr; exact hpb.2.le)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hxl
  obtain ⟨v1, v2⟩ := tan_lin hx0 (by linarith only [hxh]) hτ0 (by linarith only [hτs])
  set V := tan (τ * x)
  have hV126 : V < 1 / 2 ^ 126 := by rw [show (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) by norm_num]; exact hV
  have hb' : b < 1 / 2 ^ 170 := by nlinarith only [hb, hV126]
  -- `τ²x³ ≤ 2^-200·x`
  have hc3 : τ ^ 2 * x ^ 3 ≤ 1 / 2 ^ 200 * x := by
    have h1 : τ ^ 2 ≤ 1 / 2 ^ 204 := by
      have := pow_le_pow_left₀ hτ0.le hτs 2; norm_num at this ⊢; linarith only [this]
    have h2 : x ^ 2 ≤ 1 := by nlinarith only [hxh, hx0]
    have : τ ^ 2 * x ^ 2 ≤ 1 / 2 ^ 204 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have e : τ ^ 2 * x ^ 3 = (τ ^ 2 * x ^ 2) * x := by ring
    rw [e]; nlinarith only [this, hx0]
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
          rw [e]; linarith only [c1, hV126, hb']
        exact (div_lt_div_iff_of_pos_right (by positivity)).1 this
      have : 2 * M + 1 < 2 ^ 24 + 1 := by exact_mod_cast this
      omega
    refine hfar (2 * M + 1) (-27 - j) (by omega) hn ?_
    have ep : ((2 * M + 1 : ℕ) : ℝ) * 2 ^ (-27 - (j : ℤ)) = (2 * M + 1) / 2 ^ 150 / τ := by
      rw [hτ, div_div, ← zpow_natCast (2 : ℝ) 150, ← zpow_add₀ (by norm_num)]
      push_cast
      rw [div_eq_mul_inv, ← zpow_neg]; congr 2; ring
    rw [ep]
    have hbt : b / τ ≤ 1 / 2 ^ 48 * (V / τ) + (1 + 1 / 2 ^ 18) / 2 ^ (66 + j) := by
      have e : (1 / 2 ^ 48 * V + 1 / 2 ^ 189 * (1 + 1 / 2 ^ 18)) / τ =
          1 / 2 ^ 48 * (V / τ) + (1 + 1 / 2 ^ 18) / 2 ^ (66 + j) := by
        rw [hτ', show 189 = 123 + 66 by norm_num, pow_add, pow_add]; field_simp
      rw [← e]; exact div_le_div_of_nonneg_right hb hτ0.le
    have hd : |(2 * M + 1) / 2 ^ 150 / τ - V / τ| ≤ b / τ := by
      rw [← sub_div, abs_div, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact hc) hτ0.le
    have hVW : |V / τ - x| ≤ 1 / 2 ^ 200 * x := by
      rw [abs_le]; constructor <;> linarith only [v1, v2, hc3, hx0]
    have hKr : (4100 : ℝ) + 2 ^ 20 / (3 * 2 ^ j) ≤ K := by
      have : ((3 * 2 ^ j * 4100 + 2 ^ 20 : ℕ) : ℝ) ≤ ((3 * 2 ^ j * K : ℕ) : ℝ) := by exact_mod_cast hK
      push_cast at this
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith only [this]
    have hm1 : (4100 + 2 ^ 20 / (3 * 2 ^ j)) / 2 ^ 60 * x ≤ K / 2 ^ 60 * x := by gcongr
    have hm2 : 1 / 2 ^ 48 * (V / τ) + (1 + 1 / 2 ^ 18) / 2 ^ (66 + j) + 1 / 2 ^ 200 * x ≤
        (4100 + 2 ^ 20 / (3 * 2 ^ j)) / 2 ^ 60 * x := by
      have e : (4100 + 2 ^ 20 / (3 * 2 ^ j)) / 2 ^ 60 * x =
          4100 / 2 ^ 60 * x + (1 / (3 * 2 ^ (40 + j) : ℝ)) * x := by
        rw [pow_add]; field_simp
      rw [e]
      have a1 : 1 / 2 ^ 48 * (V / τ) ≤ 1 / 2 ^ 48 * (x + 1 / 2 ^ 200 * x) :=
        mul_le_mul_of_nonneg_left (by linarith only [v2, hc3]) (by norm_num)
      have a3 : (1 + 1 / 2 ^ 18 : ℝ) / 2 ^ (66 + j) ≤ (1 / (3 * 2 ^ (40 + j) : ℝ)) * x := by
        rw [show (66 + j) = 26 + (40 + j) by ring, pow_add]
        have hq : (0 : ℝ) < 2 ^ (40 + j) := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hxl, hq]
      nlinarith only [a1, a3, hx0]
    calc |(2 * M + 1) / 2 ^ 150 / τ - x|
        ≤ |(2 * M + 1) / 2 ^ 150 / τ - V / τ| + |V / τ - x| := abs_sub_le _ _ _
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
  · nlinarith only [hb, hV0]
  · intro z hz
    rw [hU, show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, abs_lt]
    have e3 : (N : ℝ) * (1 / 2 ^ 149) = N / 2 ^ 149 := by ring
    rw [e3]
    rcases hz with rfl | rfl <;> constructor <;> linarith only [hlo, hhi, hb0, hVl, hVh]

end Mathri.Pi.F32.CR
