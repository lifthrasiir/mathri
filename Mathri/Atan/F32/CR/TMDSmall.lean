/-
The binary32 `asin` below the regions of `Mathri.Atan.F32.CR.Cert`: for `0 ≤ x ≤ 2^-12`,
`arcsin x ± 12·2^-53·arcsin x` round to `x`, since `x ≤ arcsin x ≤ x + x³/4` (`arcsin_near`).
-/
module

public import Mathri.Atan.F32.CR.TMDCell
import Mathri.F32.RoundNear
public import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `v ≤ arcsin v ≤ v + v³/4` for `0 ≤ v ≤ 2^-12`. -/
theorem arcsin_near {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2 ^ 12) :
    v ≤ arcsin v ∧ arcsin v ≤ v + v ^ 3 / 4 := by
  set t := arcsin v with htd
  have hv1 : v ≤ 1 := h1.trans (by norm_num)
  have hst : sin t = v := sin_arcsin (by linarith only [h0]) hv1
  have ht0 : 0 ≤ t := arcsin_nonneg.2 h0
  have htp : t ≤ π / 2 := arcsin_le_pi_div_two v
  have hvt : v ≤ t := hst ▸ sin_le ht0
  -- `t ≤ (π/2)·v ≤ 2v`
  have hj := mul_le_sin ht0 htp
  rw [hst] at hj
  have hpi := pi_pos
  have hp4 := pi_le_four
  have ht2v : t ≤ 2 * v := by
    have : t ≤ π / 2 * v := by
      have e : π / 2 * (2 / π * t) = t := by field_simp
      calc t = π / 2 * (2 / π * t) := e.symm
        _ ≤ π / 2 * v := mul_le_mul_of_nonneg_left hj (by positivity)
    nlinarith only [this, h0, hp4]
  -- `t - v ≤ t³/6`
  have hc := abs_sub_sin_le t
  rw [hst, abs_of_nonneg ht0] at hc
  have h3 : t - v ≤ t ^ 3 / 6 := (le_abs_self _).trans hc
  -- `t² ≤ 2^-22`, so `t ≤ v·(1 + 2^-23)`
  have hsq : t ^ 2 ≤ 1 / 2 ^ 22 := by
    have : t ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ ht0 ht2v 2
    have : (2 * v) ^ 2 ≤ (2 * (1 / 2 ^ 12)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    norm_num at this ⊢; linarith
  have ht3 : t ^ 3 / 6 ≤ t / 2 ^ 24 := by
    have e : t ^ 3 / 6 = t * t ^ 2 / 6 := by ring
    rw [e, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hsq, ht0]
  have htv : t ≤ v * (1 + 1 / 2 ^ 23) := by
    have h4 : t * (1 - 1 / 2 ^ 24) ≤ v := by linarith only [h3, ht3]
    have h5 : t ≤ t * (1 - 1 / 2 ^ 24) * (1 + 1 / 2 ^ 23) := by nlinarith only [ht0]
    nlinarith only [h4, h5, ht0, h0]
  have hc3 : t ^ 3 ≤ (v * (1 + 1 / 2 ^ 23)) ^ 3 := pow_le_pow_left₀ ht0 htv 3
  have hv3 : (v * (1 + 1 / 2 ^ 23)) ^ 3 ≤ 3 / 2 * v ^ 3 := by
    rw [mul_pow]
    have : (1 + 1 / 2 ^ 23 : ℝ) ^ 3 ≤ 3 / 2 := by norm_num
    nlinarith only [this, pow_nonneg h0 3]
  exact ⟨hvt, by linarith only [h3, hc3, hv3]⟩

/-- A normal binary32 `v = M·s ≤ 2^-12`, `2^23 ≤ M < 2^24`: `arcsin v ± b` round to `v`. -/
private theorem asin_small_normal {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24)
    {KB : ℤ} (hKB : -126 ≤ KB) (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 12) :
    Good (M * 2 ^ ulpE KB) := by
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
  obtain ⟨a1, a2⟩ := arcsin_near hv0.le hv
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 24 := by
    calc v ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : v ^ 3 / 4 ≤ v / 2 ^ 26 := by
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hv2, hv0]
  have hvs : v / 2 ^ 26 < s / 4 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hvb, hs0]
  set F := arcsin v
  have hF0 : 0 < F := lt_of_lt_of_le hv0 a1
  have hFs : F ≤ 2 ^ 24 * s := by linarith only [a2, hv3, hvs, hvb, hs0]
  have hb : atanfB F ≤ s / 2 ^ 20 := by
    unfold atanfB; rw [abs_of_pos hF0, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hFs, hs0]
  have hb0 : 0 ≤ atanfB F := by unfold atanfB; positivity
  have hb30 : atanfB F ≤ F / 2 ^ 30 := by
    unfold atanfB; rw [abs_of_pos hF0]; linarith only [hF0]
  have hs20 : s / 2 ^ 20 < s / 4 := by linarith only [hs0]
  unfold Good
  refine good_of_near (KB := KB) (by omega) (by rw [hKs]; linarith only [a1, hvK])
    (by rw [hK1]; linarith only [a2, hv3, hvs, hvb, hs0]) hb0 hb30 (N := M) ?_
  intro z hz
  rw [← hs, ← hvdef, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> linarith only [a1, a2, hv3, hvs, hb, hb0, hs20, hs0]

/-- A subnormal binary32 `v = F·2^-149`: `arcsin v ± b` round to `v`. -/
private theorem asin_small_sub {F : ℕ} (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    Good (F * 2 ^ K) := by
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
  obtain ⟨a1, a2⟩ := arcsin_near hv0 (by linarith only [hv1])
  have hv3 : v ^ 3 / 4 ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hA0 : 0 ≤ arcsin v := le_trans hv0 a1
  have hb : atanfB (arcsin v) ≤ s / 2 ^ 8 := by
    unfold atanfB
    rw [abs_of_nonneg hA0, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [a2, hv3, hvs, hs0]
  have hb0 : 0 ≤ atanfB (arcsin v) := by unfold atanfB; positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold Good
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;> linarith only [a1, a2, hv3, hb, hb0, hs0]

/-- A word up to `0x39800000`: `0 ≤ x ≤ 2^-12`, a subnormal `F·2^-149` or a normal `M·2^ulp`. -/
theorem small_word (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x ≤ 115 * 2 ^ 23) :
    (∃ F : ℕ, F < 2 ^ 23 ∧ ∃ K : ℤ, K = -149 ∧ val x = F * 2 ^ K) ∨
      ∃ M : ℕ, ∃ KB : ℤ, 2 ^ 23 ≤ M ∧ M < 2 ^ 24 ∧ -126 ≤ KB ∧
        (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 12 ∧ val x = M * 2 ^ ulpE KB := by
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
      by_cases h115 : w / 2 ^ 23 % 256 = 115
      · have hm : w % 2 ^ 23 = 0 := by omega
        rw [hm, h115]; norm_num
      · have hM : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
          have : 2 ^ 23 + w % 2 ^ 23 ≤ 2 ^ 24 := by omega
          exact_mod_cast this
        have hq : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 2 ^ (-36 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 : ℝ) ^ 24 * 2 ^ (-36 : ℤ) := mul_le_mul hM hq (by positivity) (by positivity)
          _ = _ := by norm_num
    · rw [hv]; congr 2; unfold ulpE; omega

/-- **`0 ≤ x ≤ 2^-12`**: `arcsin x ± b` round to `x`. -/
theorem good_small (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x ≤ 115 * 2 ^ 23) : Good (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]; exact asin_small_sub hF hK
  · rw [hv]; exact asin_small_normal hM1 hM2 hKB hle

end Mathri.Atan.F32.CR
