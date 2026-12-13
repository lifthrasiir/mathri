/-
The reduction of the binary64 `exp2_p1` (`Mathri.Exp2.p1Fast`): for a finite binary64 `x` with
`|x| < 1012`,

    s = x + SH  is  SH + n/256  with  |x - n/256| ≤ 2^-9  (`SH = 1.5·2^44`, round to nearest)
    r = x - (s - SH)  is exactly  x - n/256

and the word of `s` holds `n` in its low bits (`p1_red`): `n = 256·k + j`, with the table index
`j = n mod 256` and `k·2^52` modulo `2^64` read off the word (`p1_bits`).
-/
module

public import Mathri.Exp2.F64.P1.Fn
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wSH44_spec : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 26388279066624 := by
  have := of_decodes (w := wSH44) (q := 26388279066624) (by decide +kernel)
  exact_mod_cast this

/-- `x - n/256` is a binary64 value when it is at most `2^-9` (then `x` is a multiple of `2^-61`
unless `n = 0`). -/
private theorem p1_red_onGrid {X : ℝ} (hX : OnGrid X) (n : ℤ) (hnX : |X - n / 256| ≤ 1 / 512) :
    OnGrid (X - n / 256) := by
  by_cases hn0 : n = 0
  · rw [hn0]; simp only [Int.cast_zero, zero_div, sub_zero]; exact hX
  obtain ⟨m, e, hXm, hm, he⟩ := hX
  have hXa : 1 / 512 ≤ |X| := by
    have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 := abs_sub_abs_le_abs_sub (n / 256 : ℝ) X
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), abs_sub_comm] at h1
    linarith only [h1, hn1', hnX]
  have he61 : -61 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : |X| < 2 ^ 53 * 2 ^ e := by
      rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [← Int.cast_abs]; exact_mod_cast hm
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-62 : ℤ) = 1 / 512 := by norm_num
    have h3 : (2 : ℝ) ^ 53 * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-62 : ℤ) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    exact absurd (lt_of_lt_of_le h1 (h3.trans h4.le)) (not_lt.2 hXa)
  set N : ℤ := m * 2 ^ (e + 61).toNat - n * 2 ^ 53 with hN
  have hXN : X - n / 256 = N * 2 ^ (-61 : ℤ) := by
    have hz : (2 : ℝ) ^ e = 2 ^ ((e + 61).toNat : ℕ) * 2 ^ (-61 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hXm, hz, hN]; push_cast
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]; ring
  refine ⟨N, -61, hXN, ?_, by norm_num⟩
  have hNr : |(N : ℝ)| ≤ 2 ^ 52 := by
    have h1 : |(N : ℝ)| * 2 ^ (-61 : ℤ) ≤ 1 / 512 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-61 : ℤ)), ← abs_mul, ← hXN]
      exact hnX
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num] at h1
    norm_num at h1 ⊢; linarith only [h1]
  have : |N| ≤ 2 ^ 52 := by
    have h := hNr; rw [← Int.cast_abs] at h; exact_mod_cast h
  omega

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem p1_red {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    ∃ n : ℤ, -259072 ≤ n ∧ n ≤ 259072 ∧
      Fin64 (x - (x + d64 wSH44 - d64 wSH44)) ∧
      val (x - (x + d64 wSH44 - d64 wSH44)) = val x - n / 256 ∧
      |val x - n / 256| ≤ 1 / 512 ∧
      (ExecFloat.Binary.toNatBits (x + d64 wSH44) : ℤ) % 4503599627370496 =
        2251799813685248 + n := by
  set X := val x with hXd
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hxa
  obtain ⟨hSf, hSv⟩ := wSH44_spec
  set SH : ℝ := 26388279066624 with hSHd
  -- s
  have hsf : Fin64 (x + d64 wSH44) := add_fin hx hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith only [hX1]
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith only [hX2])
  have hsv : val (x + d64 wSH44) = Model.roundAt fmt (X + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/256
  set n0 : ℤ := ⌊256 * X + 1 / 2⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ 256 * X + 1 / 2 := Int.floor_le _
  have hn0b : 256 * X + 1 / 2 < n0 + 1 := Int.lt_floor_add_one _
  have hn0lo : -259073 < n0 := by
    have : (-259073 : ℝ) < n0 := by linarith only [hn0b, hX1]
    exact_mod_cast this
  have hn0hi : n0 < 259073 := by
    have : (n0 : ℝ) < 259073 := by linarith only [hn0a, hX2]
    exact_mod_cast this
  have h8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have hg : OnGrid (SH + n0 / 256) := by
    refine ⟨6755399441055744 + n0, -8, ?_, ?_, by norm_num⟩
    · rw [hSHd, h8]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (X + SH)
  have hgz : |SH + n0 / 256 - (X + SH)| ≤ 1 / 512 := by
    rw [show SH + n0 / 256 - (X + SH) = n0 / 256 - X by ring, abs_le]
    constructor <;> linarith only [hn0a, hn0b]
  rw [← hsv] at hnear
  have hs1 : |val (x + d64 wSH44) - (X + SH)| ≤ 1 / 512 := hnear.trans hgz
  -- `s` is a multiple of `1/256`
  have hsbig : (2 : ℝ) ^ (44 : ℤ) ≤ |val (x + d64 wSH44)| := by
    have h1 := (abs_le.1 hs1).1
    have h44 : (2 : ℝ) ^ (44 : ℤ) = 17592186044416 := by norm_num
    rw [h44, abs_of_nonneg (by rw [hSHd] at h1; linarith only [h1, hX1])]
    rw [hSHd] at h1; linarith only [h1, hX1]
  obtain ⟨m, hm⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (X + SH)) 44 hsbig
  rw [show (44 : ℤ) - 52 = -8 by norm_num] at hm
  set n : ℤ := m - 6755399441055744 with hnd
  have hsn : val (x + d64 wSH44) = SH + n / 256 := by
    rw [hm, h8, hnd, hSHd]; push_cast; ring
  have hnX : |X - n / 256| ≤ 1 / 512 := by
    rw [hsn, show SH + n / 256 - (X + SH) = -(X - n / 256) by ring, abs_neg] at hs1
    exact hs1
  have hn1 : -259072 ≤ n := by
    have : (-259073 : ℝ) < n := by have := (abs_le.1 hnX).2; linarith only [this, hX1]
    have : (-259073 : ℤ) < n := by exact_mod_cast this
    omega
  have hn2 : n ≤ 259072 := by
    have : (n : ℝ) < 259073 := by have := (abs_le.1 hnX).1; linarith only [this, hX2]
    have : n < (259073 : ℤ) := by exact_mod_cast this
    omega
  -- s - SH = n/256, exactly
  have hng : OnGrid ((n : ℝ) / 256) :=
    ⟨n, -8, by rw [h8]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hn1r : (-259072 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2r : (n : ℝ) ≤ 259072 := by exact_mod_cast hn2
  have hndf : Fin64 (x + d64 wSH44 - d64 wSH44) := sub_fin hsf hSf (by
    rw [hsn, hSv, show SH + n / 256 - SH = (n : ℝ) / 256 by rw [hSHd]; ring]
    have hb : (1013 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
      le_trans (by norm_num : (1013 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_le]
    constructor <;> linarith only [hn1r, hn2r, hb])
  have hndv : val (x + d64 wSH44 - d64 wSH44) = n / 256 := by
    have : val (x + d64 wSH44) - val (d64 wSH44) = n / 256 := by rw [hsn, hSv, hSHd]; ring
    rw [sub_exact hndf (by rw [this]; exact hng), this]
  -- r = x - (s - SH), exactly
  have hrg : OnGrid (X - n / 256) := p1_red_onGrid (onGrid_val hx) n hnX
  have hrf : Fin64 (x - (x + d64 wSH44 - d64 wSH44)) := sub_fin hx hndf (by
    rw [hndv]
    refine hnX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (x - (x + d64 wSH44 - d64 wSH44)) = X - n / 256 := by
    rw [sub_exact hrf (by rw [hndv]; exact hrg), hndv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (x + d64 wSH44) hsf (6755399441055744 + n) (-8)
    (by rw [hsn, h8, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨n, hn1, hn2, hrf, hrv, hnX, ?_⟩
  rw [hbits]; ring

/-- The index and the power of two read off the word `w` of `s`: `n = 256·k + j`. -/
theorem p1_bits (w : ℕ) (hw : w < 2 ^ 64) (n : ℤ)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, j < 256 ∧ n = 256 * k + j ∧
      ((BitVec.ofNat 64 w).setWidth 32).toNat % 256 = j ∧
      ((BitVec.ofNat 64 w) >>> 8) <<< 52 = BitVec.ofInt 64 (k * 2 ^ 52) := by
  have h1 : ((BitVec.ofNat 64 w).setWidth 32).toNat % 256 = w % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 32)]
  have ha : (((BitVec.ofNat 64 w) >>> 8) <<< 52).toNat = (w / 256 % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  refine ⟨(n - (w % 256 : ℕ)) / 256, w % 256, Nat.mod_lt _ (by norm_num), by omega, h1, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_ofInt]
  push_cast
  omega

end Mathri.Exp2
