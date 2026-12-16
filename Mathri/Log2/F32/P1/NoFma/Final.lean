/-
The last steps of the FMA-free binary32 `log2f_p1` and `logf_p1`, common to both bases: from `s`,
`lo` and the tail `t`, the result `RN(s + t)` within `2u·|log_b x|`, hence `2` ulp (`lqn32_final`).

* near `1` with `k = 0`: `s = lo = 0`, `w = w*`, and the result is `t` (`Mathri.Log2.lqn_one_real`);
* otherwise `|log x|` is at least `1/58`, `|w|` and `|w*|` at most `0.2002·|log x|`, the sum is
  within `0.99u·|log_b x|` (`Mathri.Log2.lqn_gen_real`), and the result within `2u·|log_b x|`
  (`Mathri.Log2.p1_round`).
-/
module

public import Mathri.Log2.F32.P1.Kernel
import Mathri.F32.EFT
import Mathri.Log2.F32.P1.Err
import Mathri.Log2.F32.P1.NoFma.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|log x|` against `k` and `w`, off the intervals near `1` or with `k ≠ 0`. -/
private theorem lqn32_far {k : ℤ} {z w ws G : ℝ} (cen : Prop) (hz0 : 0 < z) (hz7 : 7 / 10 ≤ z)
    (hz141 : z ≤ 141 / 100)
    (hG : G = |(k : ℝ) * Real.log 2 + Real.log z|) (hsp : ¬(k = 0 ∧ cen))
    (hoth : ¬cen → (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) ∧ |ws| ≤ |Real.log z| / 5 ∧ |ws| ≤ 1 / 256)
    (hw : |w - ws| ≤ 2001 / 1000 * (1 / 2 ^ 24) * |ws| + 1 / 2 ^ 150) (hwb : |w| ≤ 5 / 256)
    (hwsb : |ws| ≤ 5 / 256) :
    1 / 58 ≤ G ∧ 26 / 100 * |(k : ℝ)| ≤ G ∧ |w| ≤ 2002 / 10000 * G ∧ |ws| ≤ 2002 / 10000 * G := by
  have hlz := abs_log_le hz7 hz141
  have hl2 := Real.log_two_gt_d9
  by_cases hk0 : k = 0
  · have hc : ¬cen := fun h => hsp ⟨hk0, h⟩
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    obtain ⟨hfar, hws5, hws256⟩ := hoth hc
    have hGz : G = |Real.log z| := by rw [hG, hk0', zero_mul, zero_add]
    have h58 := abs_log_far32 hz0 hfar
    have hw' : |w| ≤ |ws| + 2001 / 1000 * (1 / 2 ^ 24) * |ws| + 1 / 2 ^ 150 := by
      have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw]
    rw [hGz, hk0', abs_zero]
    have h0 := abs_nonneg ws
    exact ⟨h58, by linarith only [h58], by linarith only [hw', hws5, h58, h0],
      by linarith only [hws5, h58, h0]⟩
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
    rw [abs_neg, sub_neg_eq_add, abs_mul,
      abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2), ← hG] at h
    have := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (k : ℝ))
    exact ⟨by linarith only [h, this, hk1, hlz], by linarith only [h, this, hk1, hlz],
      by linarith only [h, this, hk1, hlz, hwb], by linarith only [h, this, hk1, hlz, hwsb]⟩

set_option maxHeartbeats 1000000 in
/-- **The last steps**: from `s = k·CH + Lh`, `lo ≈ k·CL + Ll` and the tail `t`, the result is
within `2` ulp of `log_b x`. `cen` says that `z` lies in the intervals near `1`, where `c = 1`. -/
theorem lqn32_final {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) (cen : Prop) {x s t w : Binary32} {k : ℤ}
    {z r lh ll lo εA κ Elo : ℝ}
    (hzx : z * 2 ^ k = val x) (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100) (hkb : |(k : ℝ)| ≤ 128)
    (hr0 : 0 < r) (hlam : |lh + ll - (-Real.log r / baseL b2)| ≤ 1 / 2 ^ 40)
    (hw : |val w - (z * r - 1)| ≤ 2001 / 1000 * (1 / 2 ^ 24) * |z * r - 1| + 1 / 2 ^ 150)
    (hwm1 : -(9 / 512) ≤ val w) (hwm2 : val w ≤ 5 / 256) (hwsb : |z * r - 1| ≤ 5 / 256)
    (hcen : cen → lh = 0 ∧ ll = 0 ∧ r = 1 ∧ val w = z - 1 ∧
      ∃ n : ℤ, z - 1 = n * 2 ^ (-24 : ℤ) ∧ |n| ≤ 2 ^ 19)
    (hoth : ¬cen → (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) ∧ |z * r - 1| ≤ |Real.log z| / 5 ∧
      |z * r - 1| ≤ 1 / 256)
    (fs : Fin32 s) (vs : val s = k * ch + lh)
    (hlo : |lo - (k * cl + ll)| ≤ Elo) (hElo : Elo ≤ 1 / 2 ^ 24 * (|(k : ℝ)| / 2 ^ 14 + 1 / 2 ^ 15))
    (hlob : |lo| ≤ |(k : ℝ)| / 2 ^ 15 + 1 / 2 ^ 16)
    (hcen0 : cen → k = 0 → lo = 0 ∧ εA = 0)
    (ft : Fin32 t) (ht0 : val w = 0 → lo = 0 → val t = 0)
    (ht : |val t - (val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) + lo)| ≤
      1 / 2 ^ 24 * |val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) + lo| +
        1001 / 1000 * εA + 6 * (1 / 2 ^ 24) * (val w * val w) + 1 / 2 ^ 24 / 32 * |val w| +
        3 * (1 / 2 ^ 24) * |lo| + 10 * (1 / 2 ^ 150))
    (hεA : εA ≤ κ * (1 / 2 ^ 24) * |val w| + 1 / 2 ^ 150) (hκ : κ * baseL b2 ≤ 1) :
    Fin32 (s + t) ∧
      |val (s + t) - Real.log (val x) / baseL b2| ≤ 2 * ulp (Real.log (val x) / baseL b2) := by
  obtain ⟨-, hch0, hch1, hcl, hCL⟩ := lq32Base_spec hI.base
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  set ws := z * r - 1 with hwsd
  have hwm : val w ∈ Set.Icc (-(9 / 512) : ℝ) (5 / 256) := ⟨hwm1, hwm2⟩
  have hwb : |val w| ≤ 5 / 256 := abs_le.2 ⟨by linarith only [hwm1], hwm2⟩
  set cs := ([c0, c1, c2, c3] : List ℚ).map (fun q : ℚ => (q : ℝ))
  -- the approximation
  have hφ := p1Approx hL0 hI.poly (w := val w) hwm hwb (by norm_num : (5 : ℝ) / 256 < 1)
  set φ := 3 / 2 ^ 27 + (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * L) with hφd
  have hφ1 : φ ≤ 1 / 2 ^ 25 := by
    have : (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * L) ≤
        (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * (69 / 100)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left hL1' (by norm_num))
    have h2 : (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * (69 / 100)) ≤ 1 / 2 ^ 27 := by norm_num
    rw [hφd]; linarith only [this, h2]
  -- `log_b x`
  have hdec := lq_decomp (L := L) hz0 hr0 (k := k) hzx
  set Y := Real.log (val x) / L with hYd
  have hsum := p1_sumE (Lb := Real.log 2 / L) (k := k) (CH := ch) (CL := cl) (Lh := lh) (Ll := ll)
    (lam := -Real.log r / L) (εC := |(k : ℝ)| / 2 ^ 40) (εT := 1 / 2 ^ 40) hL0
    (by norm_num : (5 : ℝ) / 256 < 1) hw hwb hwsb hφ hlo ht
    (by rw [abs_mul, show (ch : ℝ) + cl - Real.log 2 / L = ch + cl - Real.log 2 / baseL b2 from rfl]
        have := mul_le_mul_of_nonneg_left hCL (abs_nonneg (k : ℝ))
        linarith only [this])
    hlam
  rw [← hdec, ← vs] at hsum
  -- `|log x|`
  have hlz := abs_log_le hz7 hz141
  have hlx : Real.log (val x) = k * Real.log 2 + Real.log z := by
    rw [← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set G := |Real.log (val x)| with hGd
  have hYG : |Y| = G / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hG0 : 0 ≤ G := abs_nonneg _
  have hGY : G ≤ |Y| := by
    rw [hYG, le_div_iff₀ hL0]; exact mul_le_of_le_one_right hG0 hL2'
  have hGmax : G ≤ 90 := by
    rw [hGd, hlx]
    have := abs_add_le ((k : ℝ) * Real.log 2) (Real.log z)
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at this
    have h2 := mul_le_mul_of_nonneg_right hkb (by linarith only [hl2] : (0 : ℝ) ≤ Real.log 2)
    linarith only [this, h2, hlz, hl2']
  have hYmax : |Y| ≤ 131 := by
    rw [hYG, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1' (by norm_num : (0 : ℝ) ≤ 131)
    linarith only [this, hGmax]
  have hfinal : |val (s + t) - Y| ≤ 2 * (1 / 2 ^ 24) * |Y| → |val (s + t) - Y| ≤ 2 * ulp Y := by
    intro h; have := ulp_ge Y
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this; linarith only [h, this]
  by_cases hsp : k = 0 ∧ cen
  · -- near `1`, `k = 0`
    obtain ⟨hk0, hc⟩ := hsp
    obtain ⟨hlh0, -, hr1, vw, n, hn, -⟩ := hcen hc
    obtain ⟨hlo0, hεA0⟩ := hcen0 hc hk0
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have vs0 : val s = 0 := by rw [vs, hk0', hlh0]; ring
    rw [hlo0, hεA0] at ht
    have hxz : val x = z := by rw [← hzx, hk0]; simp
    have hYw : Y = Real.log (1 + val w) / L := by
      rw [hYd, hxz, vw]; ring_nf
    have hsum0 : ∀ {B : ℝ}, |val t| ≤ B → B ≤ 2000 → Fin32 (s + t) ∧ val (s + t) = val t := by
      intro B hB hB1
      have f := add_fin fs ft (big32 (by rw [vs0, zero_add]; linarith only [hB, hB1]))
      refine ⟨f, ?_⟩
      rw [add_val f, vs0, zero_add]; exact roundAt_of_onGrid (onGrid_val ft)
    by_cases hz1 : z = 1
    · have hw0 : val w = 0 := by rw [vw, hz1, sub_self]
      have hY0 : Y = 0 := by rw [hYw, hw0]; simp
      have vt := ht0 hw0 hlo0
      obtain ⟨f, hv⟩ := hsum0 (B := 1) (by rw [vt, abs_zero]; norm_num) (by norm_num)
      refine ⟨f, ?_⟩
      rw [hv, hY0, vt, sub_zero, abs_zero]
      have := ulp_ge (0 : ℝ)
      exact mul_nonneg (by norm_num) ((mul_nonneg (by positivity) (abs_nonneg _)).trans this)
    · have h24 : 1 / 2 ^ 24 ≤ |val w| := by
        have hn0 : n ≠ 0 := by
          rintro rfl; apply hz1; simp at hn; linarith only [hn]
        rw [vw, hn, abs_mul, ← Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)),
          show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
        have : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by have := Int.one_le_abs hn0; exact_mod_cast this
        linarith only [mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)]
      have ht' := lqn_one_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) rfl (by norm_num) hL1' hL2'
        hwb h24 hφ1 hφ (abs_log_one_add_ge32 hwb) ht
      rw [← hYw] at ht'
      obtain ⟨f, hv⟩ := hsum0 (B := 132) (by
        have h1 := abs_sub_abs_le_abs_sub (val t) Y
        have h2 := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 24))
        linarith only [h1, h2, ht']) (by norm_num)
      exact ⟨f, hfinal (by rw [hv]; exact ht')⟩
  · -- elsewhere
    have hGx : G = |(k : ℝ) * Real.log 2 + Real.log z| := by rw [hGd, hlx]
    obtain ⟨hG58, hGk, hwG, hwsG⟩ := lqn32_far cen hz0 hz7 hz141 hGx hsp hoth hw hwb hwsb
    have hdivL : ∀ {a : ℝ}, a ≤ 2002 / 10000 * G → a / L ≤ 2002 / 10000 * |Y| := fun h => by
      rw [hYG, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h hL0.le
    have hE := lqn_gen_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) (L := L) (Y := Y)
      (w := val w) (ws := ws) (lo := lo) (εC := |(k : ℝ)| / 2 ^ 40) (εT := 1 / 2 ^ 40)
      (P0 := hornR cs (val w)) (Elo := Elo) (εA := εA) (κ := κ) rfl (by norm_num) (by norm_num)
      hL1' hL2' (by linarith only [hG58, hGY]) (hdivL hwG) (hdivL hwsG) hwb
      (by linarith only [hlob, hGk, hG58, hGY]) (by linarith only [hElo, hGk, hG58, hGY])
      (by linarith only [hGk, hGY, hG58]) (by linarith only [hG58, hGY]) hφ1 hφ
      (abs_log_one_add_le32 hwb) hκ hεA
    have hb : |val s + val t| ≤ 132 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y
      have h2 := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 99 / 100 * (1 / 2 ^ 24))
      linarith only [this, hsum, hE, hYmax, h2]
    have f := add_fin fs ft (big32 (by linarith only [hb]))
    have e := (ExecFloat.Binary.abs_toReal_add_sub_le f).trans (halfUlp_le _)
    rw [uη32] at e
    exact ⟨f, hfinal (p1_round (by norm_num) (by norm_num) (by norm_num) hsum e
      (by linarith only [hE]))⟩

end Mathri.Log2
