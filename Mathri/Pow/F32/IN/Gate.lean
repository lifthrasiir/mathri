/-
The fast ends of `powf_in`: on `E` within `2^-41·R` of `R = |x|^y`, the ends from `E`
(`F32.tailF`) enclose `R` strictly when `E` lies more than `2^-39·E` from `c = RN32(E)` (`pwGate`, a
test on words: `|E|` less `39·2^52` is the word of `2^-39·|E|`): every binary32 is then at least
that far from `E`, so farther than `2^-41·R` from `R` (`pw_gate_enclX`).
-/
module

public import Mathri.F32.EndsX
public import Mathri.F32.EndsEx
import Mathri.F64.Bits
import Mathri.Atan2.F32.Tiny

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (m63)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `39·2^52`: subtracting it from a normal word divides the value by `2^39`. -/
def k39 : BitVec 64 := 0x270000000000000#64

/-- Whether `r` lies more than `2^-39·|r|` from `RN32(r)`, on words. -/
def pwGate (r : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) &&& m63) - k39).toNat <
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r - F64.extF (F64.rndF r))) &&& m63).toNat)

/-- A normal word less `39·2^52`: the value divided by `2^39`. -/
private theorem wordAbs_sub39 {a : ℕ} (ha : 40 * 2 ^ 52 ≤ a) :
    wordAbs (a - 39 * 2 ^ 52) = wordAbs a / 2 ^ 39 := by
  unfold wordAbs
  have h1 : (a - 39 * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 := by omega
  have h2 : (a - 39 * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 - 39 := by omega
  rw [h1, h2, show (((a / 2 ^ 52 - 39 : ℕ) : ℤ) - 1075) = (((a / 2 ^ 52 : ℕ) : ℤ) - 1075) - 39 by
    omega, zpow_sub₀ (by norm_num)]
  norm_num
  ring

/-- **The gate**: when it passes on a binary64 `r ≥ 2^-900`, `r` is more than `2^-39·r` from
`RN32(r)`. -/
theorem pw_gate_spec {r : Binary64} (rf : Fin64 r) (hr : (2 : ℝ) ^ (-900 : ℤ) ≤ val r)
    (hc : F32.Fin32 (rndF r)) (hcv : F32.val (rndF r) = Model.roundAt F32.fmt (val r))
    (hg : pwGate r = true) : val r / 2 ^ 39 < |val r - F32.val (rndF r)| := by
  obtain ⟨hs, hE, hv⟩ := Mathri.Atan2.word_pos rf (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hr)
  set a := ExecFloat.Binary.toNatBits r with had
  have hE40 : 40 * 2 ^ 52 ≤ a := by
    by_contra h
    have hb := (wordAbs_bounds a).2
    rw [← hv] at hb
    have : (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-900 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (lt_of_le_of_lt hr (lt_of_lt_of_le hb this))
  obtain ⟨fe, ve⟩ := F32.sub_rn_exact rf hc hcv
  set e := r - F64.extF (rndF r) with hed
  have hk : (k39).toNat = 39 * 2 ^ 52 := rfl
  have ha64 : (BitVec.ofNat 64 a &&& m63).toNat = a := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 r), Nat.mod_eq_of_lt hs]
  have hW : ((BitVec.ofNat 64 a &&& m63) - k39).toNat = a - 39 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, ha64, hk]; omega
  have hEm : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) &&& m63).toNat =
      ExecFloat.Binary.toNatBits e % 2 ^ 63 := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 e)]
  unfold pwGate at hg
  rw [decide_eq_true_eq, hW, hEm] at hg
  have hEn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits e % 2 ^ 63 := by omega
  have hve := val_word fe hEn
  have hae : |val e| = wordAbs (ExecFloat.Binary.toNatBits e % 2 ^ 63) := by
    rw [hve, abs_mul, abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp
  have hlt := wordAbs_lt (show 2 ^ 52 ≤ a - 39 * 2 ^ 52 by omega) hg
  rw [wordAbs_sub39 hE40, ← hv, ← hae, ve] at hlt
  exact hlt

/-- **The fast ends enclose `R` strictly** when the gate passes on `E` within `2^-41·R` of `R`,
`2^-160 ≤ R`, with `RN32(E)` finite and nonzero. -/
theorem pw_gate_enclX {r : Binary64} {R : ℝ} (rf : Fin64 r) (re : |val r - R| ≤ 1 / 2 ^ 41 * R)
    (hR0 : 1 / 2 ^ 160 ≤ R) (hc : F32.Fin32 (rndF r))
    (hcv : F32.val (rndF r) = Model.roundAt F32.fmt (val r)) (hc0 : F32.val (rndF r) ≠ 0)
    (hg : pwGate r = true) :
    F32.EnclX (F32.tailF r).1 (F32.tailF r).2.1 R := by
  have re' := abs_le.1 re
  have hr0 : R / 2 ≤ val r := by nlinarith only [re'.1, hR0]
  have hr900 : (2 : ℝ) ^ (-900 : ℤ) ≤ val r :=
    le_trans (by norm_num) (le_trans (by nlinarith only [hR0] : (1 : ℝ) / 2 ^ 161 ≤ R / 2) hr0)
  have hgap := pw_gate_spec rf hr900 hc hcv hg
  have hs : ∀ y : Binary32, F32.Fin32 y → 1 / 2 ^ 41 * R < |F32.val y - R| := by
    intro y hy
    have hn := F32.round_nearest (F32.onGrid_val hy) (val r)
    rw [← hcv, abs_sub_comm] at hn
    have t := abs_sub_abs_le_abs_sub (F32.val y - val r) (R - val r)
    rw [show F32.val y - val r - (R - val r) = F32.val y - R by ring, abs_sub_comm R] at t
    have hrR : R * (1 - 1 / 2 ^ 41) ≤ val r := by linarith only [re'.1]
    nlinarith only [t, hn, hgap, re, hrR, hR0]
  exact F32.tail_enclX rf hc hcv (.inr hc0) re hs

end Mathri.Pow
