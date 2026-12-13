/-
The binary32 `asinh` below the regions of `Mathri.Asinh.F32.CR.Cert`: for `0 ≤ y ≤ 2^-13`,
`arsinh y ± 16·2^-53·arsinh y` round to `y`, since `y - y³/4 ≤ arsinh y ≤ y` (`arsinh_near`).
-/
module

public import Mathri.Asinh.F32.CR.TMDCell
public import Mathri.Sinh.F32.CR.TMDNear

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F32.CR (hyp_taylor)

/-- `v - v³/4 ≤ arsinh v ≤ v` for `0 ≤ v ≤ 1`. -/
private theorem arsinh_near {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v - v ^ 3 / 4 ≤ Real.arsinh v ∧ Real.arsinh v ≤ v := by
  have hv3 : v ^ 3 ≤ v := by
    have : v ^ 2 ≤ 1 := by nlinarith only [h0, h1]
    calc v ^ 3 = v * v ^ 2 := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left this h0
      _ = v := mul_one v
  have hv30 : 0 ≤ v ^ 3 := by positivity
  constructor
  · set t := v - v ^ 3 / 4
    have ht0 : 0 ≤ t := by simp only [t]; linarith only [hv3, h0]
    have ht1 : t ≤ v := by simp only [t]; linarith only [hv30]
    obtain ⟨hs, -⟩ := hyp_taylor (v := t) (by rw [abs_of_nonneg ht0]; linarith only [ht1, h1])
    rw [abs_of_nonneg ht0] at hs
    have ht3 : t ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ ht0 ht1 3
    have htd : t = v - v ^ 3 / 4 := rfl
    have : Real.sinh t ≤ v := by have := (abs_le.1 hs).2; linarith only [this, ht3, htd]
    calc t = Real.arsinh (Real.sinh t) := (Real.arsinh_sinh t).symm
      _ ≤ _ := Real.arsinh_le_arsinh.2 this
  · calc Real.arsinh v ≤ Real.arsinh (Real.sinh v) := Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 h0)
      _ = v := Real.arsinh_sinh v

/-- A normal binary32 `v = M·s ≤ 2^-13`, `2^23 ≤ M < 2^24`: `arsinh v ± b` round to `v`. -/
private theorem asinh_small_normal {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24)
    {KB : ℤ} (hKB : -126 ≤ KB) (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13) :
    Good false (M * 2 ^ ulpE KB) := by
  set s : ℝ := 2 ^ ulpE KB with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hU : ulpE KB = KB - 23 := by unfold ulpE; omega
  have hKs : (2 : ℝ) ^ KB = 2 ^ 23 * s := by
    rw [hs, hU, zpow_sub₀ (by norm_num)]; field_simp
  have hK1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * s := by
    rw [zpow_add_one₀ (by norm_num), hKs]; ring
  have hMr1 : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
  have hMr2 : (M : ℝ) + 1 ≤ 2 ^ 24 := by
    have : M + 1 ≤ 2 ^ 24 := hM2
    exact_mod_cast this
  set v := (M : ℝ) * s with hvdef
  have hv0 : 0 < v := by positivity
  have hvK : 2 ^ 23 * s ≤ v := by simp only [v]; nlinarith only [hMr1, hs0]
  have hvb : v ≤ 2 ^ 24 * s - s := by simp only [v]; nlinarith only [hMr2, hs0]
  obtain ⟨a1, a2⟩ := arsinh_near hv0.le (by linarith only [hv])
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : v ^ 3 / 4 ≤ v / 2 ^ 28 := by
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hv2, hv0]
  have hvs : v / 2 ^ 28 < s / 16 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hvb, hs0]
  set F := Real.arsinh v
  have hF0 : 0 < F := by
    have : v / 2 ^ 28 < v := by linarith only [hv0]
    linarith only [a1, hv3, this]
  have hb : 16 / 2 ^ 53 * F ≤ s / 2 ^ 20 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [a2, hvb, hs0]
  have hb0 : 0 ≤ 16 / 2 ^ 53 * F := by positivity
  have hb30 : 16 / 2 ^ 53 * F ≤ F / 2 ^ 30 := by linarith only [hF0]
  have hs20 : s / 2 ^ 20 < s / 16 := by linarith only [hs0]
  unfold Good finv; simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_pos hF0]
  by_cases hFK : (2 : ℝ) ^ KB ≤ F
  · refine good_of_near (KB := KB) (by omega) hFK (by rw [hK1]; linarith only [a2, hvb, hs0])
      hb0 hb30 (N := M) ?_
    intro z hz
    rw [← hs, ← hvdef, abs_lt]
    rcases hz with rfl | rfl <;> constructor <;> linarith only [a1, a2, hv3, hvs, hb, hb0, hs20, hs0]
  · push Not at hFK
    obtain ⟨d, hd⟩ : ∃ d : ℕ, s = 2 ^ d * 2 ^ ulpE (KB - 1) := by
      refine ⟨(ulpE KB - ulpE (KB - 1)).toNat, ?_⟩
      rw [hs, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; unfold ulpE; omega
    have hu : s / 2 ≤ 2 ^ ulpE (KB - 1) := by
      have : (2 : ℝ) ^ (ulpE KB - 1) ≤ 2 ^ ulpE (KB - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by unfold ulpE; omega)
      rw [zpow_sub_one₀ (by norm_num), ← hs] at this; linarith only [this]
    have hK0 : (2 : ℝ) ^ (KB - 1) = 2 ^ 22 * s := by
      rw [zpow_sub_one₀ (by norm_num), hKs]; ring
    refine good_of_near (KB := KB - 1) (by omega) ?_ (by rw [show KB - 1 + 1 = KB by ring]; exact hFK)
      hb0 hb30 (N := M * 2 ^ d) ?_
    · rw [hK0]
      have : v / 2 ^ 28 ≤ v / 2 := by linarith only [hv0]
      linarith only [a1, hv3, hvK, this]
    · intro z hz
      have e : ((M * 2 ^ d : ℕ) : ℝ) * 2 ^ ulpE (KB - 1) = v := by
        rw [hvdef, hd]; push_cast; ring
      rw [e, abs_lt]
      rcases hz with rfl | rfl <;> constructor <;>
        linarith only [a1, a2, hv3, hvs, hb, hb0, hs20, hs0, hu]

/-- A subnormal binary32 `v = F·2^-149`: `arsinh v ± b` round to `v`. -/
private theorem asinh_small_sub {F : ℕ} (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    Good false (F * 2 ^ K) := by
  set s : ℝ := 2 ^ K with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hs1 : s ≤ 1 / 2 ^ 43 := by
    have : (2 : ℝ) ^ K ≤ 2 ^ (-(43 : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_neg, zpow_natCast] at this
    simpa using this
  have hFr : (F : ℝ) + 1 ≤ 2 ^ 23 := by
    have : F + 1 ≤ 2 ^ 23 := hF
    exact_mod_cast this
  set v := (F : ℝ) * s
  have hv0 : 0 ≤ v := by positivity
  have hvs : v ≤ 2 ^ 23 * s := by simp only [v]; nlinarith only [hFr, hs0]
  have hv1 : v ≤ 1 / 2 ^ 20 := by
    calc v ≤ 2 ^ 23 * s := hvs
      _ ≤ 2 ^ 23 * (1 / 2 ^ 43) := by gcongr
      _ = _ := by norm_num
  obtain ⟨a1, a2⟩ := arsinh_near hv0 (by linarith only [hv1])
  have hv3 : v ^ 3 / 4 ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hA0 : 0 ≤ Real.arsinh v := Real.arsinh_nonneg_iff.2 hv0
  have hb : 16 / 2 ^ 53 * Real.arsinh v ≤ s / 2 ^ 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [a2, hvs, hs0]
  have hb0 : 0 ≤ 16 / 2 ^ 53 * Real.arsinh v := by positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold Good finv; simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_nonneg hA0]
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;> linarith only [a1, a2, hv3, hb, hb0, hs0]

/-- A word up to `0x39000000`: `0 ≤ x ≤ 2^-13`, a subnormal `F·2^-149` or a normal `M·2^ulp`. -/
theorem small_word (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x ≤ 114 * 2 ^ 23) :
    (∃ F : ℕ, F < 2 ^ 23 ∧ ∃ K : ℤ, K = -149 ∧ val x = F * 2 ^ K) ∨
      ∃ M : ℕ, ∃ KB : ℤ, 2 ^ 23 ≤ M ∧ M < 2 ^ 24 ∧ -126 ≤ KB ∧
        (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13 ∧ val x = M * 2 ^ ulpE KB := by
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · left
    refine ⟨ExecFloat.Binary.toNatBits x % 2 ^ 23, Nat.mod_lt _ (Nat.two_pow_pos 23), -149, rfl, ?_⟩
    rw [val_of_word_sub x hE0]; simp only [hS, ↓reduceIte, one_mul]
  · right
    have hv := val_of_word x hx hE0
    simp only [hS, ↓reduceIte, one_mul] at hv
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv
    refine ⟨2 ^ 23 + w % 2 ^ 23, ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 127, by omega, by omega,
      by omega, ?_, ?_⟩
    · have hu : ulpE (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 127) = ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 := by
        unfold ulpE; omega
      rw [hu]
      by_cases h114 : w / 2 ^ 23 % 256 = 114
      · have hm : w % 2 ^ 23 = 0 := by omega
        rw [hm, h114]; norm_num
      · have hM : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
          have : 2 ^ 23 + w % 2 ^ 23 ≤ 2 ^ 24 := by omega
          exact_mod_cast this
        have hq : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 2 ^ (-37 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 : ℝ) ^ 24 * 2 ^ (-37 : ℤ) := mul_le_mul hM hq (by positivity) (by positivity)
          _ = _ := by norm_num
    · rw [hv]; congr 2; unfold ulpE; omega

/-- **`0 ≤ x ≤ 2^-13`**: `arsinh x ± b` round to `x`. -/
theorem good_small (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x ≤ 114 * 2 ^ 23) : Good false (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]; exact asinh_small_sub hF hK
  · rw [hv]; exact asinh_small_normal hM1 hM2 hKB hle

end Mathri.Asinh.F32.CR
