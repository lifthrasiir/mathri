/-
The fast ends of `atan2f_in`: on the kernel value `r` within `atB G` of `G`, the ends from `r`
(`F32.tailF`) enclose `G` strictly when `r` lies more than `2^-46·r` from `c = RN32(r)`
(`a2fGate`, a test on words: `|r|` less `46·2^52` is the word of `2^-46·|r|`): every binary32 is
then at least that far from `r`, so farther than `atB G` from `G` (`gate_enclX`).
-/
module

public import Mathri.Atan.F32.Arc
import Mathri.Atan2.F32.Tiny
public import Mathri.F32.EndsEx
public import Mathri.F32.EndsX
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (k46 m63)
open Mathri.Atan (atB)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- Whether `r` lies more than `2^-46·|r|` from `RN32(r)`, on words. -/
def a2fGate (r : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) &&& m63) - k46).toNat <
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r - F64.extF (F64.rndF r))) &&& m63).toNat)

/-- A normal word less `46·2^52`: the value divided by `2^46`. -/
private theorem wordAbs_sub46 {a : ℕ} (ha : 47 * 2 ^ 52 ≤ a) :
    wordAbs (a - 46 * 2 ^ 52) = wordAbs a / 2 ^ 46 := by
  unfold wordAbs
  have h1 : (a - 46 * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 := by omega
  have h2 : (a - 46 * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 - 46 := by omega
  rw [h1, h2, show (((a / 2 ^ 52 - 46 : ℕ) : ℤ) - 1075) = (((a / 2 ^ 52 : ℕ) : ℤ) - 1075) - 46 by
    omega, zpow_sub₀ (by norm_num)]
  norm_num
  ring

/-- **The gate**: when it passes on a binary64 `r ≥ 2^-900`, `r` is more than `2^-46·r` from
`RN32(r)`. -/
private theorem gate_spec {r : Binary64} (rf : Fin64 r) (hr : (2 : ℝ) ^ (-900 : ℤ) ≤ val r)
    (hc : F32.Fin32 (rndF r)) (hcv : F32.val (rndF r) = Model.roundAt F32.fmt (val r))
    (hg : a2fGate r = true) : val r / 2 ^ 46 < |val r - F32.val (rndF r)| := by
  obtain ⟨hs, hE, hv⟩ := word_pos rf (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hr)
  set a := ExecFloat.Binary.toNatBits r with had
  -- the exponent field is at least `1023 - 900`
  have hE47 : 47 * 2 ^ 52 ≤ a := by
    by_contra h
    have hb := (wordAbs_bounds a).2
    rw [← hv] at hb
    have : (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-900 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (lt_of_le_of_lt hr (lt_of_lt_of_le hb this))
  obtain ⟨fe, ve⟩ := F32.sub_rn_exact rf hc hcv
  set e := r - F64.extF (rndF r) with hed
  have hk : (k46).toNat = 46 * 2 ^ 52 := rfl
  have ha64 : (BitVec.ofNat 64 a &&& m63).toNat = a := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 r), Nat.mod_eq_of_lt hs]
  have hW : ((BitVec.ofNat 64 a &&& m63) - k46).toNat = a - 46 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, ha64, hk]; omega
  have hEm : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) &&& m63).toNat =
      ExecFloat.Binary.toNatBits e % 2 ^ 63 := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 e)]
  unfold a2fGate at hg
  rw [decide_eq_true_eq, hW, hEm] at hg
  have hEn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits e % 2 ^ 63 := by omega
  have hve := val_word fe hEn
  have hae : |val e| = wordAbs (ExecFloat.Binary.toNatBits e % 2 ^ 63) := by
    rw [hve, abs_mul, abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp
  have hlt := wordAbs_lt (show 2 ^ 52 ≤ a - 46 * 2 ^ 52 by omega) hg
  rw [wordAbs_sub46 hE47, ← hv, ← hae, ve] at hlt
  exact hlt

/-- **The fast ends enclose `G` strictly** when the gate passes on `r` within `atB G` of `G`,
`2^-60 ≤ G ≤ 4`. -/
theorem gate_enclX {r : Binary64} {G : ℝ} (rf : Fin64 r) (re : |val r - G| ≤ atB G)
    (hG0 : 1 / 2 ^ 60 ≤ G) (hG1 : G ≤ 4) (hg : a2fGate r = true) :
    F32.EnclX (F32.tailF r).1 (F32.tailF r).2.1 G := by
  unfold atB at re
  have re' := abs_le.1 re
  have hr0 : G / 2 ≤ val r := by nlinarith only [re'.1, hG0]
  have hr4 : val r ≤ 5 := by nlinarith only [re'.2, hG1]
  obtain ⟨hc, hcv⟩ := rnd_spec rf (by
    rw [abs_of_pos (by nlinarith only [hr0, hG0])]
    exact hr4.trans (by norm_num))
  have hr900 : (2 : ℝ) ^ (-900 : ℤ) ≤ val r :=
    le_trans (by norm_num) (le_trans (by nlinarith only [hG0] : (1 : ℝ) / 2 ^ 61 ≤ G / 2) hr0)
  have hgap := gate_spec rf hr900 hc hcv hg
  have hs : ∀ y : Binary32, F32.Fin32 y → 12 / 2 ^ 53 * G < |F32.val y - G| := by
    intro y hy
    have hn := F32.round_nearest (F32.onGrid_val hy) (val r)
    rw [← hcv, abs_sub_comm] at hn
    -- `|y - G| ≥ |y - r| - |r - G| > r/2^46 - 12·2^-53·G`
    have t := abs_sub_abs_le_abs_sub (F32.val y - val r) (G - val r)
    rw [show F32.val y - val r - (G - val r) = F32.val y - G by ring, abs_sub_comm G] at t
    nlinarith only [t, hn, hgap, re, hr0, hG0]
  refine F32.tail_enclX rf hc hcv (.inr ?_) re hs
  rw [hcv]
  refine F32.rn_ne_zero ?_
  rw [abs_of_pos (by nlinarith only [hr0, hG0])]
  exact lt_of_lt_of_le (by norm_num) (le_trans (by nlinarith only [hG0] : (1 : ℝ) / 2 ^ 61 ≤ G / 2) hr0)

end Mathri.Atan2
