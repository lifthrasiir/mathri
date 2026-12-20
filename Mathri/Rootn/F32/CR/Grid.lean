/-
The binary32 grid around a nonnegative word `c`, for the decoding step of `rootnf_cr`: the values
of `c` and `c + 1` are `k·2^s` and `(k + 1)·2^s` (`wordVal_eq`, `wordVal_succ`), with the midpoint
`midW c` between them. Every grid point above `c`'s value is at least that of `c + 1`
(`next_grid`); a real below the midpoint rounds to at most `c`'s value (`rn_le_lo`), one above it to
at least `c + 1`'s (`rn_ge_hi`); and the next value is within `2^-23` (relative) of a normal one
(`wordVal_succ_le`).
-/
module

public import Mathri.F32.Interval
public import Mathri.Pow.Spec
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Rootn

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The integer significand of a nonnegative word. -/
def kW (w : ℕ) : ℕ := if w < 2 ^ 23 then w else 2 ^ 23 + w % 2 ^ 23

/-- The exponent of the last place of a nonnegative word. -/
def sW (w : ℕ) : ℤ := if w < 2 ^ 23 then -149 else ((w / 2 ^ 23 : ℕ) : ℤ) - 150

/-- The midpoint between the values of `c` and `c + 1`. -/
noncomputable def midW (c : ℕ) : ℝ := (wordVal c + wordVal (c + 1)) / 2

theorem kW_lt (w : ℕ) : kW w < 2 ^ 24 := by unfold kW; split_ifs <;> omega

theorem sW_ge (w : ℕ) : -149 ≤ sW w := by
  unfold sW; split_ifs with h
  · exact le_rfl
  · have : 1 ≤ w / 2 ^ 23 := by omega
    omega

theorem wordVal_eq (w : ℕ) : wordVal w = (kW w : ℝ) * 2 ^ sW w := by
  unfold wordVal kW sW wordAbs32
  split_ifs <;> rfl

theorem wordVal_succ (w : ℕ) : wordVal (w + 1) = ((kW w : ℝ) + 1) * 2 ^ sW w := by
  rw [wordVal_eq]
  by_cases h1 : w + 1 < 2 ^ 23
  · have h2 : w < 2 ^ 23 := by omega
    simp only [kW, sW, h1, h2, ite_true]
    push_cast; ring
  by_cases h2 : w < 2 ^ 23
  · have : w = 2 ^ 23 - 1 := by omega
    subst this
    simp only [kW, sW, h1, h2, ite_true, ite_false]
    norm_num
  simp only [kW, sW, h1, h2, ite_false]
  by_cases h3 : w % 2 ^ 23 + 1 < 2 ^ 23
  · have e1 : (w + 1) % 2 ^ 23 = w % 2 ^ 23 + 1 := by omega
    have e2 : (w + 1) / 2 ^ 23 = w / 2 ^ 23 := by omega
    rw [e1, e2]; push_cast; ring
  · have e1 : (w + 1) % 2 ^ 23 = 0 := by omega
    have e2 : (w + 1) / 2 ^ 23 = w / 2 ^ 23 + 1 := by omega
    have e3 : w % 2 ^ 23 = 2 ^ 23 - 1 := by omega
    have hk : (((w / 2 ^ 23 + 1 : ℕ) : ℤ) - 150) = (((w / 2 ^ 23 : ℕ) : ℤ) - 150) + 1 := by
      push_cast; ring
    rw [e1, e2, e3, hk, zpow_add_one₀ (by norm_num)]
    generalize (2 : ℝ) ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 150) = P
    norm_num
    ring

theorem onGrid_wordVal (w : ℕ) : OnGrid (wordVal w) := by
  rw [wordVal_eq]
  have := kW_lt w
  exact_mod_cast onGrid_of_int (kW w) (sW w) (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast this) (sW_ge w)

theorem wordVal_nonneg (w : ℕ) : 0 ≤ wordVal w := by
  rw [wordVal_eq]; positivity

theorem wordVal_lt_succ (w : ℕ) : wordVal w < wordVal (w + 1) := by
  rw [wordVal_eq, wordVal_succ]
  have := two_zpow_pos (sW w)
  nlinarith

theorem midW_eq (c : ℕ) : midW c = (2 * (kW c : ℝ) + 1) * 2 ^ sW c / 2 := by
  unfold midW; rw [wordVal_eq, wordVal_succ]; ring

theorem midW_gt (c : ℕ) : wordVal c < midW c := by
  have := wordVal_lt_succ c; unfold midW; linarith

theorem midW_lt (c : ℕ) : midW c < wordVal (c + 1) := by
  have := wordVal_lt_succ c; unfold midW; linarith

/-- **The next grid point**: a grid point above `c`'s value is at least `c + 1`'s. -/
theorem next_grid (c : ℕ) {g : ℝ} (hg : OnGrid g) (h : wordVal c < g) : wordVal (c + 1) ≤ g := by
  rw [wordVal_eq] at h
  rw [wordVal_succ]
  have hp := two_zpow_pos (sW c)
  have hk0 : (0 : ℝ) ≤ kW c := by positivity
  -- `g` is an integer multiple of `2^s`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, g = n * 2 ^ sW c := by
    unfold sW at h ⊢
    split_ifs with hc
    · obtain ⟨m, e, rfl, -, he⟩ := hg
      refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 2; omega
    · rw [ite_eq_right hc] at h
      have hk : (2 : ℝ) ^ 23 ≤ kW c := by
        unfold kW; rw [ite_eq_right hc]; push_cast
        have : (0 : ℝ) ≤ (c % 2 ^ 23 : ℕ) := by positivity
        linarith
      have := exists_int_of_le hg (((c / 2 ^ 23 : ℕ) : ℤ) - 127) (by
        rw [abs_of_pos (lt_of_le_of_lt (by positivity) h)]
        refine le_trans ?_ h.le
        rw [show (((c / 2 ^ 23 : ℕ) : ℤ) - 127) = 23 + (((c / 2 ^ 23 : ℕ) : ℤ) - 150) by ring,
          zpow_add₀ (by norm_num)]
        unfold kW at hk
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (two_zpow_pos _).le)
      obtain ⟨n, hn⟩ := this
      exact ⟨n, by rw [hn]; congr 2; ring⟩
  rw [hn] at h ⊢
  have hlt : (kW c : ℝ) < n := lt_of_mul_lt_mul_right h hp.le
  have : (kW c : ℤ) + 1 ≤ n := by exact_mod_cast hlt
  have : (kW c : ℝ) + 1 ≤ n := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this hp.le

/-- **Below the midpoint**, a real rounds to at most `c`'s value. -/
theorem rn_le_lo (c : ℕ) {x : ℝ} (hx : x < midW c) : Model.roundAt fmt x ≤ wordVal c := by
  by_contra hc
  rw [not_le] at hc
  have hb := next_grid c (onGrid_roundAt x) hc
  rcases lt_or_ge x (wordVal c) with h | h
  · have := Model.roundAt_mono fmt h.le
    rw [roundAt_of_onGrid (onGrid_wordVal c)] at this
    linarith
  · have hn := round_nearest (onGrid_wordVal c) x
    have hm := midW_lt c
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hn
    unfold midW at hx
    linarith

/-- **Above the midpoint**, a real rounds to at least `c + 1`'s value. -/
theorem rn_ge_hi (c : ℕ) {x : ℝ} (hx : midW c < x) : wordVal (c + 1) ≤ Model.roundAt fmt x := by
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt (wordVal (c + 1)) x with h | h
  · have := Model.roundAt_mono fmt h
    rw [roundAt_of_onGrid (onGrid_wordVal (c + 1))] at this
    linarith
  · -- `RN(x)` is at most `c`'s value, which is farther from `x` than `c + 1`'s
    have hle : Model.roundAt fmt x ≤ wordVal c := by
      by_contra h'
      exact absurd (next_grid c (onGrid_roundAt x) (not_le.1 h')) (not_le.2 hc)
    have hn := round_nearest (onGrid_wordVal (c + 1)) x
    have hm := midW_gt c
    rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)] at hn
    unfold midW at hx
    linarith

/-- The next value is within `2^-23` of a normal one. -/
theorem wordVal_succ_le {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    wordVal (c + 1) ≤ wordVal c * (1 + 1 / 2 ^ 23) := by
  rw [wordVal_succ, wordVal_eq]
  have hk : (2 : ℝ) ^ 23 ≤ kW c := by
    unfold kW; rw [ite_eq_right (by omega)]; push_cast
    have : (0 : ℝ) ≤ (c % 2 ^ 23 : ℕ) := by positivity
    linarith
  have hp := two_zpow_pos (sW c)
  have : (kW c : ℝ) + 1 ≤ kW c * (1 + 1 / 2 ^ 23) := by nlinarith
  nlinarith

theorem midW_mono {c c' : ℕ} (h : c ≤ c') : midW c ≤ midW c' := by
  unfold midW
  have := wordVal_le h
  have := wordVal_le (Nat.succ_le_succ h)
  linarith

/-- The midpoint above the largest finite value is the overflow threshold. -/
theorem midW_max : midW 0x7f7fffff = Mathri.Pow.ovf32 := by
  rw [midW_eq, Mathri.Pow.ovf32_def]
  unfold kW sW
  norm_num

/-- A word below that of `+∞`: a finite binary32 of value `wordVal c`. -/
theorem ofNat_val {c : ℕ} (hc : c < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits c : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits c : Binary32) = wordVal c := by
  have hf := fin_of_word hc
  have hb := bits_lt32 c (by omega)
  refine ⟨hf, ?_⟩
  rw [val_eq_wordVal hf (by rw [hb]; omega), hb]

/-- **No midpoint near a far point**: when everything within `δ` of `R` rounds one way, no midpoint
lies strictly within `δ` of `R`. -/
theorem not_near_mid (c : ℕ) {R δ : ℝ}
    (h : Model.roundAt fmt (R - δ) = Model.roundAt fmt (R + δ)) :
    ¬(R - δ < midW c ∧ midW c < R + δ) := by
  rintro ⟨h1, h2⟩
  have a := rn_le_lo c h1
  have b := rn_ge_hi c h2
  have := wordVal_lt_succ c
  rw [h] at a
  linarith

/-- **The bracket.** For `R > 0` and `p ≤ R` within `2^-38·R` of it, with `c` the word of `RN(p)`
below that of `+∞`: `RN(R)` is `c` below the midpoint and `c + 1` above it, and the midpoint is
close to `R` once `R ≥ 2^-100`. -/
theorem bracket {c : ℕ} (hc : c < 0x7f800000) {p R : ℝ} (hR0 : 0 < R) (hp1 : p ≤ R)
    (hp2 : R * (1 - 1 / 2 ^ 38) ≤ p) (hcp : wordVal c = Model.roundAt fmt p) :
    (R < midW c → Mathri.Pow.RN32 (ExecFloat.Binary.ofNatBits c) R) ∧
      (midW c < R → Mathri.Pow.RN32 (ExecFloat.Binary.ofNatBits (c + 1)) R) ∧
      (2 ^ (-100 : ℤ) ≤ R → 2 ^ 23 + 1 ≤ c ∧ R * (1 - 1 / 2 ^ 38) ≤ midW c ∧
        midW c ≤ R * (1 + 1 / 2 ^ 23) ^ 2) := by
  have hmax : midW c ≤ Mathri.Pow.ovf32 := by rw [← midW_max]; exact midW_mono (by omega)
  -- `p` lies below the midpoint
  have hpm : p ≤ midW c := by
    by_contra h
    have := rn_ge_hi c (not_le.1 h)
    rw [← hcp] at this
    exact absurd this (not_le.2 (wordVal_lt_succ c))
  have hlo : wordVal c ≤ Model.roundAt fmt R := by
    rw [hcp]; exact Model.roundAt_mono fmt hp1
  -- above the midpoint, `R` is below the next midpoint
  have habove : midW c < R → R < midW (c + 1) := by
    intro hm
    by_contra hn
    rw [not_lt] at hn
    have hb0 : 0 < wordVal (c + 1) := lt_of_le_of_lt (wordVal_nonneg c) (wordVal_lt_succ c)
    have hg := gap (onGrid_wordVal (c + 1)) (onGrid_wordVal (c + 1 + 1)) hb0 (wordVal_lt_succ _)
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hg
    have h1 := midW_lt c
    unfold midW at hn hpm h1
    have hc0 := wordVal_nonneg c
    nlinarith
  refine ⟨fun hm => ⟨fun _ => ?_, fun ho => ?_⟩, fun hm => ?_, fun h100 => ?_⟩
  · obtain ⟨f, v⟩ := ofNat_val hc
    exact ⟨f, by rw [v]; exact le_antisymm hlo (rn_le_lo c hm)⟩
  · rw [abs_of_pos hR0] at ho; linarith
  · have hR2 := habove hm
    by_cases hcm : c = 0x7f7fffff
    · refine ⟨fun ho => ?_, fun _ => ?_⟩
      · rw [abs_of_pos hR0] at ho; rw [hcm, midW_max] at hm; linarith
      · unfold Mathri.Pow.infOf32; rw [ite_eq_right (not_lt.2 hR0.le), hcm]
    · have hc1 : c + 1 < 0x7f800000 := by omega
      have hm2 : midW (c + 1) ≤ Mathri.Pow.ovf32 := by rw [← midW_max]; exact midW_mono (by omega)
      refine ⟨fun _ => ?_, fun ho => ?_⟩
      · obtain ⟨f, v⟩ := ofNat_val hc1
        exact ⟨f, by rw [v]; exact le_antisymm (rn_ge_hi c hm) (rn_le_lo (c + 1) hR2)⟩
      · rw [abs_of_pos hR0] at ho; linarith
  · -- `c` is normal, with its predecessor
    have hp100 : (2 : ℝ) ^ (-101 : ℤ) ≤ p := by
      have k := mul_le_mul_of_nonneg_right h100 (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 38 by norm_num)
      have k2 : (2 : ℝ) ^ (-101 : ℤ) ≤ 2 ^ (-100 : ℤ) * (1 - 1 / 2 ^ 38) := by norm_num
      exact k2.trans (k.trans hp2)
    have hcv : (2 : ℝ) ^ (-101 : ℤ) ≤ wordVal c := by
      rw [hcp]
      have := Model.roundAt_mono fmt hp100
      rwa [roundAt_of_onGrid (⟨2 ^ 23, -124, by norm_num, by norm_num, by norm_num⟩ :
        OnGrid ((2 : ℝ) ^ (-101 : ℤ)))] at this
    have hc23 : 2 ^ 23 + 1 ≤ c := by
      by_contra h
      have h1 := wordVal_le (show c ≤ 2 ^ 23 by omega)
      have h2 : wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) := by
        rw [wordVal_eq]; simp only [kW, sW]; norm_num
      have h3 : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-101 : ℤ) := by norm_num
      linarith
    -- `c - 1`'s midpoint is below `p`
    have hpre : midW (c - 1) ≤ p := by
      by_contra h
      have := rn_le_lo (c - 1) (not_le.1 h)
      rw [← hcp] at this
      have h2 := wordVal_lt_succ (c - 1)
      rw [show c - 1 + 1 = c by omega] at h2
      linarith
    have hs1 := wordVal_succ_le (c := c - 1) (by omega)
    rw [show c - 1 + 1 = c by omega] at hs1
    have hs2 := wordVal_succ_le (c := c) (by omega)
    have hm1 := midW_gt (c - 1)
    have hm2 := midW_lt c
    have hw0 := wordVal_nonneg (c - 1)
    refine ⟨hc23, by linarith, ?_⟩
    have e1 : wordVal (c - 1) ≤ R := by linarith
    have e2 : wordVal c ≤ R * (1 + 1 / 2 ^ 23) :=
      hs1.trans (mul_le_mul_of_nonneg_right e1 (by norm_num))
    have e3 : wordVal (c + 1) ≤ R * (1 + 1 / 2 ^ 23) * (1 + 1 / 2 ^ 23) :=
      hs2.trans (mul_le_mul_of_nonneg_right e2 (by norm_num))
    nlinarith

end Mathri.Rootn
