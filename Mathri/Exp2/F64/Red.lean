/-
The reduction of the binary64 `exp2` kernel (`Mathri.Exp2.e64Ker`): for a finite binary64 `x` with
`-1075 < x < 1024`,

    s = x + SH  is  SH + k/4096  with  |x - k/4096| ≤ 2^-13  (`SH = 1.5·2^40`, round to nearest)
    z = x - (s - SH)  is exactly  x - k/4096

and the word of `s` holds `k` in its low bits (`e64_red`): `k = 4096·ie + 64·i0 + i1`, with the
table indices `i1 = k mod 64`, `i0 = ⌊k/64⌋ mod 64` and `ie·2^52` modulo `2^64` read off the word
(`e64_bits`).
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wSH64_spec : Fin64 (d64 wSH64) ∧ val (d64 wSH64) = 1649267441664 := by
  have := of_decodes (w := wSH64) (q := 1649267441664) (by decide +kernel)
  exact_mod_cast this

/-- `x - k/4096` is a binary64 value when it is at most `2^-13` (then `x` is a multiple of
`2^-65` unless `k = 0`). -/
private theorem e64_red_onGrid {X : ℝ} (hX : OnGrid X) (k : ℤ) (hkX : |X - k / 4096| ≤ 1 / 8192) :
    OnGrid (X - k / 4096) := by
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [Int.cast_zero, zero_div, sub_zero]; exact hX
  obtain ⟨m, e, hXm, hm, he⟩ := hX
  have hXa : 1 / 8192 ≤ |X| := by
    have hk1' : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have := abs_sub_abs_le_abs_sub (k / 4096 : ℝ) X
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096), abs_sub_comm] at this
    linarith
  have he65 : -65 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : |X| < 2 ^ 53 * 2 ^ e := by
      rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [← Int.cast_abs]; exact_mod_cast hm
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-66 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 53 * 2 ^ (-66 : ℤ) = 1 / 8192 := by norm_num
    have h3 : (2 : ℝ) ^ 53 * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-66 : ℤ) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    exact absurd (lt_of_lt_of_le h1 (h3.trans this.le)) (not_lt.2 hXa)
  set N : ℤ := m * 2 ^ (e + 65).toNat - k * 2 ^ 53 with hN
  have hXN : X - k / 4096 = N * 2 ^ (-65 : ℤ) := by
    have hz : (2 : ℝ) ^ e = 2 ^ ((e + 65).toNat : ℕ) * 2 ^ (-65 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hXm, hz, hN]; push_cast
    rw [show (2 : ℝ) ^ (-65 : ℤ) = 1 / 2 ^ 65 by norm_num]; ring
  refine ⟨N, -65, hXN, ?_, by norm_num⟩
  have : |(N : ℝ)| ≤ 2 ^ 52 := by
    have h1 : |(N : ℝ)| * 2 ^ (-65 : ℤ) ≤ 1 / 8192 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-65 : ℤ)), ← abs_mul, ← hXN]
      exact hkX
    rw [show (2 : ℝ) ^ (-65 : ℤ) = 1 / 2 ^ 65 by norm_num] at h1
    norm_num at h1 ⊢; linarith
  have : |N| ≤ 2 ^ 52 := by
    have h := this; rw [← Int.cast_abs] at h; exact_mod_cast h
  omega

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem e64_red {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024 + 1 / 8192) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      Fin64 (x - (x + d64 wSH64 - d64 wSH64)) ∧
      val (x - (x + d64 wSH64 - d64 wSH64)) = val x - k / 4096 ∧
      |val x - k / 4096| ≤ 1 / 8192 ∧
      (ExecFloat.Binary.toNatBits (x + d64 wSH64) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := val x with hXd
  obtain ⟨hSf, hSv⟩ := wSH64_spec
  set SH : ℝ := 1649267441664 with hSHd
  -- s
  have hsf : Fin64 (x + d64 wSH64) := add_fin hx hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (x + d64 wSH64) = Model.roundAt fmt (X + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/4096
  set k0 : ℤ := ⌊4096 * X + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 4096 * X + 1 / 2 := Int.floor_le _
  have hk0b : 4096 * X + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -4403201 < k0 := by
    have : (-4403201 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 4194305 := by
    have : (k0 : ℝ) < 4194305 := by linarith
    exact_mod_cast this
  have h12 : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
  have hg : OnGrid (SH + k0 / 4096) := by
    refine ⟨6755399441055744 + k0, -12, ?_, ?_, by norm_num⟩
    · rw [hSHd, h12]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (X + SH)
  have hgz : |SH + k0 / 4096 - (X + SH)| ≤ 1 / 8192 := by
    rw [show SH + k0 / 4096 - (X + SH) = k0 / 4096 - X by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (x + d64 wSH64) - (X + SH)| ≤ 1 / 8192 := hnear.trans hgz
  -- `s` is a multiple of `1/4096`
  have hsbig : (2 : ℝ) ^ (40 : ℤ) ≤ |val (x + d64 wSH64)| := by
    have := (abs_le.1 hs1).1
    have h40 : (2 : ℝ) ^ (40 : ℤ) = 1099511627776 := by norm_num
    rw [h40, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (X + SH)) 40 hsbig
  rw [show (40 : ℤ) - 52 = -12 by norm_num] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (x + d64 wSH64) = SH + k / 4096 := by
    rw [hn, h12, hkd, hSHd]; push_cast; ring
  have hkX : |X - k / 4096| ≤ 1 / 8192 := by
    rw [hsk, show SH + k / 4096 - (X + SH) = -(X - k / 4096) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -4403200 ≤ k := by
    have : (-4403201 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-4403201 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) < 4194305 := by have := (abs_le.1 hkX).1; linarith
    have : k < (4194305 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/4096, exactly
  have hkg : OnGrid ((k : ℝ) / 4096) :=
    ⟨k, -12, by rw [h12]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (x + d64 wSH64 - d64 wSH64) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 4096 - SH = (k : ℝ) / 4096 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-4403200 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 4194304 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (x + d64 wSH64 - d64 wSH64) = k / 4096 := by
    have : val (x + d64 wSH64) - val (d64 wSH64) = k / 4096 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- z = x - kd, exactly
  have hrg : OnGrid (X - k / 4096) := e64_red_onGrid (onGrid_val hx) k hkX
  have hrf : Fin64 (x - (x + d64 wSH64 - d64 wSH64)) := sub_fin hx hkdf (by
    rw [hkdv]
    refine hkX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (x - (x + d64 wSH64 - d64 wSH64)) = X - k / 4096 := by
    rw [sub_exact hrf (by rw [hkdv]; exact hrg), hkdv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (x + d64 wSH64) hsf (6755399441055744 + k) (-12)
    (by rw [hsk, h12, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨k, hk1, hk2, hrf, hrv, hkX, ?_⟩
  rw [hbits]; ring

/-- The indices and the power of two read off the word `w` of `s`: `k = 4096·ie + 64·i0 + i1`. -/
theorem e64_bits (w : ℕ) (hw : w < 2 ^ 64) (k : ℤ) (hk1 : -4403200 ≤ k) (hk2 : k ≤ 4194304)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + k) :
    ∃ ie : ℤ, ∃ i0 i1 : ℕ, i0 < 64 ∧ i1 < 64 ∧ k = 4096 * ie + 64 * i0 + i1 ∧
      (((BitVec.ofNat 64 w) >>> 6).setWidth 32).toNat % 64 = i0 ∧
      ((BitVec.ofNat 64 w).setWidth 32).toNat % 64 = i1 ∧
      ((BitVec.ofNat 64 w) >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) := by
  have h0 : (((BitVec.ofNat 64 w) >>> 6).setWidth 32).toNat % 64 = w / 64 % 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 32)]
  have h1 : ((BitVec.ofNat 64 w).setWidth 32).toNat % 64 = w % 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 32)]
  have ha : (((BitVec.ofNat 64 w) >>> 12) <<< 52).toNat = (w / 4096 % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  refine ⟨(k - 64 * (w / 64 % 64 : ℕ) - (w % 64 : ℕ)) / 4096, w / 64 % 64, w % 64,
    Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), by omega, h0, h1, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_ofInt]
  push_cast
  omega

end Mathri.Exp2
