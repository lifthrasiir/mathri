/-
**The tiny branch of the correctly rounded binary64 `atan2pi`** (`a2pTinyCR` around
`a2tWIR gTOut D`), on finite `0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`:

* `a2pTinyCR_rn`, with no axiom: where the word is below `paUnd` (the branch does not fail), it
  is `RN(arctan(Q)/π)`;
* `a2pTinyCR_ne`: the word is below `paUnd` where `f ∓ |f|/2^224` round alike, `f = arctan(Q)/π`.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2TinySpec

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcM arcE)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF)
open Mathri.Pow (paOut paUnd IsMid64 RN64)

set_option exponentiation.threshold 2000

theorem a2tRr_lt7 (D : A2AccData) (wa wb s : ℕ) : a2tRr D wa wb s < 7 * 2 ^ 256 := by
  have : a2tRr D wa wb s < 2 ^ 256 := by
    unfold a2tRr; split_ifs <;> exact Nat.mod_lt _ (by positivity)
  omega

theorem a2tIE_lt (D : A2AccData) (wa wb s : ℕ) : a2tIE D wa wb s < 2 ^ 12 := by
  have : a2tIE D wa wb s ≤ arcE wa + 2047 := by unfold a2tIE; omega
  have h2 : arcE wa < 2048 := by unfold arcE; omega
  omega

section
variable (pool : Nat → Binary32) {D : A2AccData} (hD : A2AccInst D) (hL : A2LinOK D = true)
include hD hL

omit hD in
private theorem word_of {a1 b : Binary64} (fa1 : Fin64 a1) (fb : Fin64 b)
    (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a1) (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) {s : ℕ} (hs : s < 2)
    {sv : BitVec 64} (hsv : sv.toNat = s) (hQ : val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b ≤ 1 / 2 ^ 55) :
    ∃ wa wb s' : ℕ, 55 ≤ a2tD wa wb s' ∧
      a2tF wa wb s' = Real.arctan (val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b) / Real.pi ∧
      (a2WordF pool (a2tWIR gTOut D) (bits64 a1) (bits64 b) sv).toNat =
        paOut (a2tRr D wa wb s') (a2tIE D wa wb s') := by
  obtain ⟨hd, hQe⟩ := a2p_tinyQ fa1 fb ha1 hb hQ
  refine ⟨ExecFloat.Binary.toNatBits a1, ExecFloat.Binary.toNatBits b, s, hd, by unfold a2tF; rw [hQe], ?_⟩
  have hw := a2tWIR_eval pool gTOut_out hL (bits64 a1) (bits64 b) sv (by omega)
  rw [sp64_bits, sp64_bits, hsv] at hw
  rw [hw, a2tOut]
  exact ow_toNat (Mathri.Pow.paOut_lt64 (a2tRr_lt7 _ _ _ _) (a2tIE_lt _ _ _ _))

omit hD hL in
private theorem tinyW_eq (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) :
    a2pTinyW wF a b = wF (bits64 (if decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = true
      then a * d64 w2p64 else a)) (bits64 b)
      (if decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = true then 1#64 else 0#64) := rfl

omit hD in
/-- **The word of the tiny branch**: `paOut` on the model's `N - 2^256` and `ie'`, for the words of
`a1` and `b` and the flag `s`, with `d ≥ 55` and the model's `f` equal to `arctan(Q)/π`. -/
theorem a2pTiny_word {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55) :
    ∃ wa wb s : ℕ, 55 ≤ a2tD wa wb s ∧ a2tF wa wb s = Real.arctan (val a / val b) / Real.pi ∧
      (a2pTinyW (a2WordF pool (a2tWIR gTOut D)) a b).toNat = paOut (a2tRr D wa wb s) (a2tIE D wa wb s) := by
  have hb' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hb
  obtain ⟨fa1, ha1, va⟩ := a2p_a1 fa ha
  rw [tinyW_eq]
  revert fa1 ha1 va
  generalize decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = sub
  intro fa1 ha1 va
  rw [va] at hQ ⊢
  cases sub
  · exact word_of pool hL fa1 fb ha1 hb' (s := 0) (by norm_num) rfl hQ
  · exact word_of pool hL fa1 fb ha1 hb' (s := 1) (by norm_num) rfl hQ

/-- **Where the branch does not fail, it rounds to nearest.** -/
theorem a2pTinyCR_rn {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hne : (a2pTinyW (a2WordF pool (a2tWIR gTOut D)) a b).toNat < paUnd) :
    RN64 (a2pTinyCR (a2WordF pool (a2tWIR gTOut D)) a b) (Real.arctan (val a / val b) / Real.pi) := by
  obtain ⟨wa, wb, s, hd, hF, hW⟩ := a2pTiny_word pool hL fa fb ha hb hQ
  have hU : (BitVec.ofNat 64 paUnd).toNat = paUnd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paUnd; norm_num)]
  unfold a2pTinyCR
  rw [hU]
  simp only [decide_eq_true hne, ↓reduceIte]
  rw [hW, ← hF]
  rw [hW] at hne
  obtain ⟨hR, hpos, hzero⟩ := t_main hD wa wb s hd
  by_cases hIE : 0 < a2tIE D wa wb s
  · exact (Mathri.Pow.paOut_spec hR (hpos hIE) (by omega)).2
  · have h0 : a2tIE D wa wb s = 0 := by omega
    obtain ⟨f0, f1⟩ := hzero h0
    rw [h0, show paOut (a2tRr D wa wb s) 0 = 0 by unfold paOut; simp]
    exact rn64_zero_tiny f0 f1

/-- **The branch does not fail** where everything within `2^-224·f` of `f = arctan(Q)/π` rounds
alike. -/
theorem a2pTinyCR_ne {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hT : Model.roundAt fmt (Real.arctan (val a / val b) / Real.pi -
        |Real.arctan (val a / val b) / Real.pi| / 2 ^ 224) =
      Model.roundAt fmt (Real.arctan (val a / val b) / Real.pi +
        |Real.arctan (val a / val b) / Real.pi| / 2 ^ 224)) :
    (a2pTinyW (a2WordF pool (a2tWIR gTOut D)) a b).toNat < paUnd := by
  obtain ⟨wa, wb, s, hd, hF, hW⟩ := a2pTiny_word pool hL fa fb ha hb hQ
  rw [hW]
  obtain ⟨hR, hpos, hzero⟩ := t_main hD wa wb s hd
  have hlt : paOut (a2tRr D wa wb s) (a2tIE D wa wb s) < 2 ^ 64 := by
    rw [← hW]; exact BitVec.isLt _
  have hne : paOut (a2tRr D wa wb s) (a2tIE D wa wb s) ≠ paUnd := by
    intro hu
    by_cases hIE : 0 < a2tIE D wa wb s
    · obtain ⟨m, hm, hmf⟩ := Mathri.Pow.paOut_und hR (hpos hIE) hu
      have hf0 : 0 < a2tF wa wb s := by
        have := (abs_lt.1 (hpos hIE)).1
        have hc : (0 : ℝ) < 2 ^ ((a2tIE D wa wb s : ℤ) - 2304) := by positivity
        have hN : (2 : ℝ) ^ 256 ≤ ((2 ^ 256 + a2tRr D wa wb s : ℕ) : ℝ) := by push_cast; linarith only [show (0 : ℝ) ≤ a2tRr D wa wb s from Nat.cast_nonneg _]
        nlinarith only [this, hc, hN]
      rw [hF] at hf0 hmf
      exact mid_round_ne hm hf0 hmf hT
    · have h0 : a2tIE D wa wb s = 0 := by omega
      rw [h0, show paOut (a2tRr D wa wb s) 0 = 0 by unfold paOut; simp] at hu
      unfold paUnd at hu; omega
  unfold paUnd at hne hlt ⊢; omega

end

end Mathri.Atanpi
