/-
The reduction of the binary32 `atan` core (`Mathri.Atan.atKF`): for a finite binary64 `q` in
`[0, 1]`,

    s = q·64 + SH  is  SH + i  with  i = round(64q), 0 ≤ i ≤ 64   (`SH = 1.5·2^52`)
    t = (s - SH)·2^-6  is exactly  i/64,   q - t  is exact

and the low bits of the word of `s` are `i`. Also `i = 0` or `q ≥ 1/128`.
-/
module

public import Mathri.Atan.F32.Kernel
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem wSH_spec : Fin64 (f64w wSH) ∧ val (f64w wSH) = 6755399441055744 := by
  have := of_decodes (w := wSH) (q := 6755399441055744) (by decide +kernel)
  exact_mod_cast this

theorem w64_spec : Fin64 (f64w w64) ∧ val (f64w w64) = 64 := by
  have := of_decodes (w := w64) (q := 64) (by decide +kernel)
  exact_mod_cast this

theorem wI64_spec : Fin64 (f64w wI64) ∧ val (f64w wI64) = 1 / 64 := by
  have := of_decodes (w := wI64) (q := 1 / 64) (by decide +kernel)
  push_cast at this; exact this

theorem wOne_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact_mod_cast this

theorem big1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast

/-- `64·q` is exact. -/
private theorem at_mul64 {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    Fin64 (q * f64w w64) ∧ val (q * f64w w64) = 64 * val q := by
  obtain ⟨h64f, h64v⟩ := w64_spec
  have hf : Fin64 (q * f64w w64) := mul_fin hq h64f (by
    rw [h64v, abs_of_nonneg (by linarith), big1023]; norm_num; linarith)
  refine ⟨hf, ?_⟩
  rw [mul_exact hf ?_, h64v, mul_comm]
  obtain ⟨m, e, hX, hm, he⟩ := onGrid_val hq
  refine ⟨m, e + 6, ?_, hm, by omega⟩
  rw [h64v, hX, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem at_red {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    ∃ i : ℕ, i ≤ 64 ∧
      Fin64 ((q * f64w w64 + f64w wSH - f64w wSH) * f64w wI64) ∧
      val ((q * f64w w64 + f64w wSH - f64w wSH) * f64w wI64) = i / 64 ∧
      |val q - i / 64| ≤ 1 / 128 ∧ (i = 0 ∨ 1 / 128 ≤ val q) ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (q * f64w w64 + f64w wSH))).setWidth 32).toNat
        % 128 = i := by
  set X := val q with hXd
  obtain ⟨hmf, hmv⟩ := at_mul64 hq h0 h1
  obtain ⟨hSf, hSv⟩ := wSH_spec
  obtain ⟨hIf, hIv⟩ := wI64_spec
  set SH : ℝ := 6755399441055744 with hSHd
  -- s
  have hsf : Fin64 (q * f64w w64 + f64w wSH) := add_fin hmf hSf (by
    rw [hmv, hSv, abs_of_nonneg (by rw [hSHd]; linarith), big1023, hSHd]; norm_num; linarith)
  have hsv : val (q * f64w w64 + f64w wSH) = Model.roundAt fmt (64 * X + SH) := by
    rw [add_val hsf, hmv, hSv]
  -- the nearest integer
  set k0 : ℤ := ⌊64 * X + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X + 1 / 2 := Int.floor_le _
  have hk0b : 64 * X + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : 0 ≤ k0 := by
    have : (-1 : ℝ) < k0 := by linarith
    have : (-1 : ℤ) < k0 := by exact_mod_cast this
    omega
  have hk0hi : k0 ≤ 64 := by
    have : (k0 : ℝ) < 65 := by linarith
    have : k0 < (65 : ℤ) := by exact_mod_cast this
    omega
  have hg : OnGrid (SH + k0) := by
    refine ⟨6755399441055744 + k0, 0, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (64 * X + SH)
  have hgz : |SH + k0 - (64 * X + SH)| ≤ 1 / 2 := by
    rw [show SH + k0 - (64 * X + SH) = k0 - 64 * X by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (q * f64w w64 + f64w wSH) - (64 * X + SH)| ≤ 1 / 2 := hnear.trans hgz
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (q * f64w w64 + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (64 * X + SH)) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (q * f64w w64 + f64w wSH) = SH + k := by
    rw [hn, hkd, hSHd]; push_cast; ring
  have hkX : |64 * X - k| ≤ 1 / 2 := by
    rw [hsk, show SH + k - (64 * X + SH) = -(64 * X - k) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 64 := by
    have : (k : ℝ) < 65 := by have := (abs_le.1 hkX).1; linarith
    have : k < (65 : ℤ) := by exact_mod_cast this
    omega
  -- s - SH = k, exactly
  have hkdf : Fin64 (q * f64w w64 + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k - SH = (k : ℝ) by rw [hSHd]; ring, big1023, abs_le]
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ 64 := by exact_mod_cast hk2
    constructor <;> norm_num <;> linarith)
  have hkdv : val (q * f64w w64 + f64w wSH - f64w wSH) = k := by
    have e : val (q * f64w w64 + f64w wSH) - val (f64w wSH) = k := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega)), e]
  -- t = k/64, exactly
  have htf : Fin64 ((q * f64w w64 + f64w wSH - f64w wSH) * f64w wI64) := mul_fin hkdf hIf (by
    rw [hkdv, hIv, big1023]
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ 64 := by exact_mod_cast hk2
    rw [abs_of_nonneg (by positivity)]; norm_num; linarith)
  have htv : val ((q * f64w w64 + f64w wSH - f64w wSH) * f64w wI64) = k / 64 := by
    rw [mul_exact htf (by
      rw [hkdv, hIv]
      exact ⟨k, -6, by norm_num, by rw [abs_lt]; constructor <;> omega, by norm_num⟩),
      hkdv, hIv]; ring
  -- the low bits of s
  have hbits := toNatBits_mod_normal (q * f64w w64 + f64w wSH) hsf (6755399441055744 + k) 0
    (by rw [hsk, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  have hw : ExecFloat.Binary.toNatBits (q * f64w w64 + f64w wSH) < 2 ^ 64 :=
    (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
  refine ⟨k.toNat, by omega, htf, ?_, ?_, ?_, ?_⟩
  · rw [htv]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk1).symm
  · have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk1
    rw [e, show X - k / 64 = (64 * X - k) / 64 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  · by_cases hk : k = 0
    · left; omega
    · right
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have := (abs_le.1 hkX).1
      linarith
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 128 ∣ 2 ^ 32)]
    omega

end Mathri.Atan
