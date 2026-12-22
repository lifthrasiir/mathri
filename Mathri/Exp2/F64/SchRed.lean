/-
The first step of Schraudolph's trick in binary64: `s = RN(RN(x·c) + SH)`, `SH = 1.5·2^52`, is
`SH + k` with `k` the integer nearest to `RN(x·c)` (`sch64_s`): `|x·C - k| ≤ 1/2 + 2^-26` for
`|x| ≤ 1012`, `|C| ≤ 217707` and `|x·C| ≤ 67·10^6`, and the low 52 bits of the word of `s` are
`2^51 + k`. (`c = 2^16·log2 e` and the like; for `c` a power of two the product is exact.)
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.5·2^52`: adding it to `|y| < 2^51` rounds `y` to an integer. -/
def wSchS : Nat := 0x4338000000000000

theorem wSchS_spec : Fin64 (d64 wSchS) ∧ val (d64 wSchS) = 6755399441055744 := by
  have := of_decodes (w := wSchS) (q := 6755399441055744) (by decide +kernel)
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- `s = RN(RN(x·c) + SH)` is `SH + k` with `k` the integer nearest to `RN(x·c)`. -/
theorem sch64_s {x c : Binary64} {X C : ℝ} (hx : Fin64 x) (hc : Fin64 (c)) (hXv : val x = X)
    (hCv : val c = C) (hX : |X| ≤ 1012) (hC : |C| ≤ 217707) (hXC : |X * C| ≤ 67000000) :
    ∃ k : ℤ, |(k : ℝ)| ≤ 67000002 ∧ |(k : ℝ) - X * C| ≤ 1 / 2 + 1 / 2 ^ 26 ∧
      Fin64 (x * c + d64 wSchS - d64 wSchS) ∧ val (x * c + d64 wSchS - d64 wSchS) = k ∧
      (ExecFloat.Binary.toNatBits (x * c + d64 wSchS) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨hSf, hSv⟩ := wSchS_spec
  obtain ⟨gp, ep, -⟩ := rn_mul hx hc (hXv ▸ hX) (hCv ▸ hC) (by norm_num)
  rw [hXv, hCv] at ep
  have ep' := weaken_η ep
  set p := val (x * c) with hpd
  have hp : |p - X * C| ≤ 1 / 2 ^ 26 := by
    have : 1 / 9007199254740992 * |X * C| ≤ 1 / 9007199254740992 * 67000000 :=
      mul_le_mul_of_nonneg_left hXC (by norm_num)
    linarith only [ep', this]
  have hpa : |p| ≤ 67000001 := by have := abs_le_of_sub hp; linarith only [this, hXC]
  set SH : ℝ := 6755399441055744 with hSHd
  have hsf : Fin64 (x * c + d64 wSchS) := add_fin gp hSf (by
    rw [hSv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744),
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    norm_num; linarith only [hpa])
  have hsv : val (x * c + d64 wSchS) = Model.roundAt fmt (p + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest integer
  set k0 : ℤ := ⌊p + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ p + 1 / 2 := Int.floor_le _
  have hk0b : p + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hpa' := abs_le.1 hpa
  have hk0lo : -67000002 < k0 := by
    have : (-67000002 : ℝ) < k0 := by linarith only [hk0b, hpa'.1]
    exact_mod_cast this
  have hk0hi : k0 < 67000002 := by
    have : (k0 : ℝ) < 67000002 := by linarith only [hk0a, hpa'.2]
    exact_mod_cast this
  have hg : OnGrid (SH + k0) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have hnear := round_nearest hg (p + SH)
  have hgz : |SH + k0 - (p + SH)| ≤ 1 / 2 := by
    rw [show SH + k0 - (p + SH) = k0 - p by ring, abs_le]
    constructor <;> linarith only [hk0a, hk0b]
  rw [← hsv] at hnear
  have hs1 : |val (x * c + d64 wSchS) - (p + SH)| ≤ 1 / 2 := hnear.trans hgz
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (x * c + d64 wSchS)| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at this; linarith only [this, hpa'.1])]
    rw [hSHd] at this; linarith only [this, hpa'.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (p + SH)) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (x * c + d64 wSchS) = SH + k := by rw [hn, hkd, hSHd]; push_cast; ring
  have hkp : |(k : ℝ) - p| ≤ 1 / 2 := by
    rw [hsk, show SH + k - (p + SH) = (k : ℝ) - p by ring] at hs1; exact hs1
  have hka : |(k : ℝ)| ≤ 67000002 := by
    have := abs_le_of_sub hkp; linarith only [this, hpa]
  have hk1 : -67000002 ≤ k := by
    have : (-67000002 : ℝ) ≤ k := (abs_le.1 hka).1
    exact_mod_cast this
  have hk2 : k ≤ 67000002 := by
    have : (k : ℝ) ≤ 67000002 := (abs_le.1 hka).2
    exact_mod_cast this
  -- kd = s - SH = k, exactly
  have hkdf : Fin64 (x * c + d64 wSchS - d64 wSchS) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k - 6755399441055744 = (k : ℝ) by rw [hSHd]; ring,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    refine hka.trans ?_; norm_num)
  have hkdv : val (x * c + d64 wSchS - d64 wSchS) = k := by
    have e : val (x * c + d64 wSchS) - val (d64 wSchS) = k := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega)), e]
  refine ⟨k, hka, ?_, hkdf, hkdv, ?_⟩
  · have e : (k : ℝ) - X * C = ((k : ℝ) - p) + (p - X * C) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkp, hp]
  · have := toNatBits_mod_normal (x * c + d64 wSchS) hsf n 0
      (by rw [hn, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    rw [this]; omega


end Mathri.Exp2
