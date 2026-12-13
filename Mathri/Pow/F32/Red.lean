/-
The reduction of `powf`'s exponential, the one of `exp2f` (`Mathri.Exp2.e2_red`) on a binary64
`t` with `-151 ≤ t < 128`:

    s = t + SH  is  SH + k/64  with  |t - k/64| ≤ 1/128  (`SH = 1.5·2^46`, round to nearest)
    r = t - (s - SH)  is exactly  t - k/64

and the word of `s` holds `k` in its low bits, as `exp2f`'s core (`Mathri.Exp2.e2Core_spec`)
reads it.
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Exp2.F32.Kernel
public import Mathri.Exp.F32.Red
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
private theorem pw_red {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    ∃ k : ℤ, -9664 ≤ k ∧ k ≤ 8192 ∧
      Fin64 (t - (t + f64w wSH - f64w wSH)) ∧
      val (t - (t + f64w wSH - f64w wSH)) = val t - k / 64 ∧
      |val t - k / 64| ≤ 1 / 128 ∧
      (ExecFloat.Binary.toNatBits (t + f64w wSH) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set T := val t with hTd
  obtain ⟨hSf, hSv⟩ := wSH_spec
  set SH : ℝ := 105553116266496 with hSHd
  -- s
  have hsf : Fin64 (t + f64w wSH) := add_fin htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (t + f64w wSH) = Model.roundAt fmt (T + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/64
  set k0 : ℤ := ⌊64 * T + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T + 1 / 2 := Int.floor_le _
  have hk0b : 64 * T + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9665 < k0 := by
    have : (-9665 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8193 := by
    have : (k0 : ℝ) < 8193 := by linarith
    exact_mod_cast this
  have hg : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (T + SH)
  have hgz : |SH + k0 / 64 - (T + SH)| ≤ 1 / 128 := by
    rw [show SH + k0 / 64 - (T + SH) = k0 / 64 - T by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (t + f64w wSH) - (T + SH)| ≤ 1 / 128 := hnear.trans hgz
  -- `s` is a multiple of `1/64`
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val (t + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    rw [h46, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (T + SH)) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hn
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (t + f64w wSH) = SH + k / 64 := by
    rw [hn, h64, hkd, hSHd]; push_cast; ring
  have hkX : |T - k / 64| ≤ 1 / 128 := by
    rw [hsk, show SH + k / 64 - (T + SH) = -(T - k / 64) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -9664 ≤ k := by
    have : (-9665 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-9665 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8192 := by
    have : (k : ℝ) < 8193 := by have := (abs_le.1 hkX).1; linarith
    have : k < (8193 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (t + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 64 - SH = (k : ℝ) / 64 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9664 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8192 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (t + f64w wSH - f64w wSH) = k / 64 := by
    have : val (t + f64w wSH) - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- r = t - kd, exactly
  have hrg : OnGrid (T - k / 64) := Mathri.Exp.onGrid_sub_k64 (onGrid_val htf) k hkX
  have hrf : Fin64 (t - (t + f64w wSH - f64w wSH)) := sub_fin htf hkdf (by
    rw [hkdv]
    refine hkX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (t - (t + f64w wSH - f64w wSH)) = T - k / 64 := by
    rw [sub_exact hrf (by rw [hkdv]; exact hrg), hkdv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (t + f64w wSH) hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨k, hk1, hk2, hrf, hrv, hkX, ?_⟩
  rw [hbits]; ring

/-- **The exponential** of `powf`: `E` within `3·2^-53·2^t` of `2^t` for `-151 ≤ t < 128`. -/
theorem pwE_spec {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst E c1 c2 c3 c4 c5)
    {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    Fin64 (pwE E t) ∧ |val (pwE E t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk1, hk2, hrf, hrv, hkX, hbits⟩ := pw_red htf hlo hhi
  have hT : val t = (k : ℝ) / 64 + val (t - (t + f64w wSH - f64w wSH)) := by rw [hrv]; ring
  have h := e2Core_spec hI (toNatBits_lt64 _) (by omega) (hk2.trans (by norm_num)) hbits hrf
    (by rw [hrv]; exact hkX.trans (by norm_num))
  rw [← hT] at h
  exact h

end Mathri.Pow
