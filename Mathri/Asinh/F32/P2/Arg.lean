/-
What the arguments of `asinhf_p2`, `acoshf_p2` and `atanhf_p2` share:

* `a2_one_plus`: the kernel on `vh + vl = 1 + u` (`vh = RN(1 + u)`, `vl = u - (vh - 1)`), within
  `2u·log(1 + u)` of `log(1 + u)`;
* `a2_big`: the kernel on `vh = a/4`, `vl = 0`, `n = 3`, within `2u·log(2a)` of `log(2a)`;
* `a2_combine`: a kernel within `2u·L` of `L`, and `L` within `B·u·F` of `F`, `B ≤ 2 - 2^-12`,
  give `4u·F`, hence `2^2` ulp (`a2_ulp`); `a2_odd`: the same through the sign of `x`.
-/
module

public import Mathri.Asinh.F32.P2.Fn
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Directed
import Mathri.Asinh.F32.P2.Ops
import Mathri.Asinh.F32.P2.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem one32 : Fin32 (d32 wOne32) ∧ val (d32 wOne32) = 1 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem quarter32 : Fin32 (d32 wQuarter32) ∧ val (d32 wQuarter32) = 1 / 4 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := wQuarter32) (q := 1 / 4) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem half32 : Fin32 (d32 wHalf32) ∧ val (d32 wHalf32) = 1 / 2 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := wHalf32) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem zero32 : Fin32 (d32 wZero32) ∧ val (d32 wZero32) = 0 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := wZero32) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `RN(1 + u)` for `u ≥ 0` is at least `1`. -/
theorem one_le_rn {X : ℝ} (h : 1 ≤ X) : 1 ≤ Model.roundAt fmt X :=
  calc (1 : ℝ) = Model.roundAt fmt 1 := by simp
    _ ≤ _ := Model.roundAt_mono fmt h

/-- A rounding of `X ≥ 1` is within `2^-23` of itself, relatively. -/
theorem rn_lo {X : ℝ} (h : 1 ≤ X) :
    |X - Model.roundAt fmt X| ≤ Model.roundAt fmt X / 2 ^ 23 := by
  have e := round_err X
  rw [uη32, abs_of_nonneg (a := X) (by linarith only [h])] at e
  rw [abs_sub_comm]
  obtain ⟨e1, e2⟩ := abs_le.1 e
  rw [abs_le]; constructor <;> nlinarith only [e1, e2, h]

/-- **`1 + u`**: the kernel on `RN(1 + u)` and `u - (RN(1 + u) - 1)`, for `2^-13 ≤ u < 2^24`. -/
theorem a2_one_plus {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {uu : Binary32} (fu : Fin32 uu)
    (hu1 : 1 / 2 ^ 13 ≤ val uu) (hu2 : val uu ≤ 2 ^ 24 - 1) :
    Fin32 (a2Ker P (a2Vh uu) (a2Vl uu) 0#32) ∧
      |val (a2Ker P (a2Vh uu) (a2Vl uu) 0#32) - Real.log (1 + val uu)| ≤
        2 * (1 / 2 ^ 24) * Real.log (1 + val uu) := by
  obtain ⟨fo, vo⟩ := one32
  have fv : Fin32 (a2Vh uu) := add_fin fo fu (by
    rw [vo, abs_of_nonneg (by linarith only [hu1])]
    exact le_trans (by linarith only [hu2]) (by norm_num : (2 ^ 24 : ℝ) ≤ 2 ^ (127 : ℤ)))
  have vv : val (a2Vh uu) = Model.roundAt fmt (1 + val uu) := by
    unfold a2Vh; rw [add_val fv, vo]
  have h24 : val (a2Vh uu) ≤ 2 ^ 24 := by
    rw [vv]
    calc Model.roundAt fmt (1 + val uu) ≤ Model.roundAt fmt (2 ^ 24) :=
          Model.roundAt_mono fmt (by linarith only [hu2])
      _ = 2 ^ 24 := roundAt_of_onGrid (by
          rw [show (2 : ℝ) ^ 24 = ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (1 : ℤ) by norm_num]
          exact onGrid_of_int _ _ (by norm_num) (by norm_num))
  obtain ⟨-, -, fl, vl⟩ := f2s1 fu fv fo vo vv (by linarith only [hu1]) h24
  have e : a2Vl uu = uu - (a2Vh uu - d32 wOne32) := rfl
  rw [← e] at fl vl
  have hX : (val (a2Vh uu) + val (a2Vl uu)) * 2 ^ 0 = 1 + val uu := by rw [vl]; ring
  have h1 : 1 ≤ val (a2Vh uu) := by rw [vv]; exact one_le_rn (by linarith only [hu1])
  have k := a2Ker_spec hI (n := 0) (adj := 0#32) rfl (by norm_num) fv fl h1
    (by linarith only [h24, (by norm_num : (2 : ℝ) ^ 24 < 2 ^ (126 : ℤ))])
    (by rw [vl, show 1 + val uu - val (a2Vh uu) = (1 + val uu) - Model.roundAt fmt (1 + val uu)
          by rw [vv], vv]; exact rn_lo (by linarith only [hu1]))
    (by rw [hX]; linarith only [hu1])
  rw [hX] at k
  exact k

/-- `a·(1/4)` is `a/4` for a binary32 `a ≥ 2^12`. -/
theorem quarter_exact {a : Binary32} (fa : Fin32 a) (ha : 2 ^ 12 ≤ val a) :
    Fin32 (a * d32 wQuarter32) ∧ val (a * d32 wQuarter32) = val a / 4 := by
  obtain ⟨fq, vq⟩ := quarter32
  have hb : |val a * val (d32 wQuarter32)| ≤ 2 ^ (127 : ℤ) := by
    rw [vq]
    have := abs_val_le_max fa
    rw [maxR, posMax_eq] at this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have e : (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ (127 : ℤ) * 4 := by norm_num
    linarith only [this, abs_nonneg (val a), e]
  have f := mul_fin fa fq hb
  refine ⟨f, ?_⟩
  rw [mul_val f, vq, show val a * (1 / 4) = val a / 4 by ring]
  refine roundAt_of_onGrid ?_
  obtain ⟨m, e, hme, hm, he⟩ := onGrid_val fa
  have he' : -12 < e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hc
    have h2 : |(m : ℝ)| < 2 ^ 24 := by exact_mod_cast hm
    have : val a < 2 ^ 12 := by
      rw [hme]
      calc (m : ℝ) * 2 ^ e ≤ |(m : ℝ)| * 2 ^ e :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_pos (by norm_num) e).le
        _ ≤ |(m : ℝ)| * 2 ^ (-12 : ℤ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 24 * 2 ^ (-12 : ℤ) := mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
        _ = 2 ^ 12 := by norm_num
    linarith only [this, ha]
  refine ⟨m, e - 2, ?_, hm, by omega⟩
  rw [hme, zpow_sub₀ (by norm_num)]; norm_num; ring

/-- `r·(1/2)` is `r/2` for a binary32 `r ≥ 2^-100`. -/
theorem half_exact {r : Binary32} (fr : Fin32 r) (hr : 1 / 2 ^ 100 ≤ val r) :
    Fin32 (r * d32 wHalf32) ∧ val (r * d32 wHalf32) = val r / 2 := by
  obtain ⟨fq, vq⟩ := half32
  have hb : |val r * val (d32 wHalf32)| ≤ 2 ^ (127 : ℤ) := by
    rw [vq]
    have := abs_val_le_max fr
    rw [maxR, posMax_eq] at this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e : (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ (127 : ℤ) * 2 := by norm_num
    linarith only [this, abs_nonneg (val r), e]
  have f := mul_fin fr fq hb
  refine ⟨f, ?_⟩
  rw [mul_val f, vq, show val r * (1 / 2) = val r / 2 by ring]
  refine roundAt_of_onGrid ?_
  obtain ⟨m, e, hme, hm, he⟩ := onGrid_val fr
  have he' : -124 < e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-124 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hc
    have h2 : |(m : ℝ)| < 2 ^ 24 := by exact_mod_cast hm
    have : val r < 1 / 2 ^ 100 := by
      rw [hme]
      calc (m : ℝ) * 2 ^ e ≤ |(m : ℝ)| * 2 ^ e :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_pos (by norm_num) e).le
        _ ≤ |(m : ℝ)| * 2 ^ (-124 : ℤ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 24 * 2 ^ (-124 : ℤ) := mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
        _ = 1 / 2 ^ 100 := by norm_num
    linarith only [this, hr]
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [hme, zpow_sub₀ (by norm_num)]; norm_num; ring

/-- **The large arm**: the kernel on `a/4`, `0`, `n = 3`, for a binary32 `2^12 ≤ a`. -/
theorem a2_big {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {a : Binary32} (fa : Fin32 a)
    (ha : 2 ^ 12 ≤ val a) :
    Fin32 (a2Ker P (a * d32 wQuarter32) (d32 wZero32) 3#32) ∧
      |val (a2Ker P (a * d32 wQuarter32) (d32 wZero32) 3#32) - Real.log (2 * val a)| ≤
        2 * (1 / 2 ^ 24) * Real.log (2 * val a) := by
  obtain ⟨fq, vq⟩ := quarter_exact fa ha
  obtain ⟨fz, vz⟩ := zero32
  have hmax := abs_val_le_max fa
  rw [maxR, posMax_eq, abs_of_pos (by linarith only [ha])] at hmax
  have hX : (val (a * d32 wQuarter32) + val (d32 wZero32)) * 2 ^ 3 = 2 * val a := by
    rw [vq, vz]; ring
  have k := a2Ker_spec hI (n := 3) (adj := 3#32) rfl (by norm_num) fq fz
    (by rw [vq]; linarith only [ha])
    (by
      rw [vq]
      have e : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ (126 : ℤ) * 4 := by norm_num
      linarith only [hmax, e])
    (by rw [vz, vq, abs_zero]; linarith only [ha])
    (by rw [hX]; linarith only [ha])
  rw [hX] at k
  exact k

/-- **Combining**: `r` within `2u·L` of `L`, `L` within `B·u·F` of `F ≥ 0`, `B ≤ 2 - 2^-12`. -/
theorem a2_combine {r L F B : ℝ} (hF : 0 ≤ F) (hk : |r - L| ≤ 2 * (1 / 2 ^ 24) * L)
    (hL : |L - F| ≤ B * (1 / 2 ^ 24) * F) (hB : B ≤ 2 - 1 / 2 ^ 12) :
    |r - F| ≤ 4 * (1 / 2 ^ 24) * F := by
  have hLF : L ≤ F + B * (1 / 2 ^ 24) * F := by linarith only [(abs_le.1 hL).2]
  have h1 := abs_sub_le r L F
  have h2 : B * (1 / 2 ^ 24) * F ≤ (2 - 1 / 2 ^ 12) * (1 / 2 ^ 24) * F :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by norm_num)) hF
  have h3 : 2 * (1 / 2 ^ 24) * (B * (1 / 2 ^ 24) * F) ≤
      2 * (1 / 2 ^ 24) * ((2 - 1 / 2 ^ 12) * (1 / 2 ^ 24) * F) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left hLF (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 24))
  nlinarith only [h1, hk, hL, h2, h3, h4, hF]

/-- `4u·|F|` is at most `2^2` ulp. -/
theorem a2_ulp {r F : ℝ} (h : |r - F| ≤ 4 * (1 / 2 ^ 24) * |F|) : |r - F| ≤ 2 ^ (2 : ℤ) * ulp F := by
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [h, this]

/-- **The sign**: an odd `g`, `r` within `4u·g(|x|)` of `g(|x|) ≥ 0`. -/
theorem a2_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} (hx : Fin32 x)
    (hr : Fin32 r) (hg0 : 0 ≤ g (|val x|)) (h : |val r - g (|val x|)| ≤ 4 * (1 / 2 ^ 24) * g (|val x|)) :
    Fin32 (sgnOr r (wordOf x)) ∧
      |val (sgnOr r (wordOf x)) - g (val x)| ≤ 2 ^ (2 : ℤ) * ulp (g (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rw [sgnOr_eq]
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)] at h hg0
    exact ⟨hr, a2_ulp (by rwa [abs_of_nonneg hg0])⟩
  · rw [abs_of_nonpos (hs1 (by omega)), hodd] at h hg0
    refine ⟨F32.neg_fin hr, a2_ulp ?_⟩
    rw [F32.val_neg hr, abs_of_nonpos (by linarith only [hg0] : g (val x) ≤ 0)]
    rw [show -val r - g (val x) = -(val r - -g (val x)) by ring, abs_neg]
    linarith only [h]

end Mathri.Asinh
