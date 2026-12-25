/-
**The tiny branch of the correctly rounded binary64 `atan2pi`** (`a2pTinyCR` around
`a2tWIR gTOut D`), on finite `0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`:

* `a2pTinyCR_rn`, with no axiom: where the branch does not fail, it is `RN(arctan(Q)/π)`: by
  `Mathri.Atanpi.a2pFix_btw` where the fast branch decides (`fix_rn`), and by `a2pTinyAcc_rn` where
  the accurate path's word is below `paUnd`;
* `a2pTinyCR_nf`: it does not fail where `f ∓ |f|/2^224` round alike, `f = arctan(Q)/π`
  (`a2pTinyAcc_ne`).
-/
module

public import Mathri.Atanpi.F64.CR.Atan2TinySpec
import Mathri.Atanpi.F64.Atan2TinyFixSpec
import Mathri.Pow.F64.CR.AccOut
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcM arcE)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF)
open Mathri.Pow (paOut paUnd IsMid64)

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

/-- **Where the accurate path does not fail, it rounds to nearest.** -/
theorem a2pTinyAcc_rn {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hne : (a2pTinyW (a2WordF pool (a2tWIR gTOut D)) a b).toNat < paUnd) :
    RN64 (a2pTinyAcc (a2WordF pool (a2tWIR gTOut D)) a b) (Real.arctan (val a / val b) / Real.pi) := by
  obtain ⟨wa, wb, s, hd, hF, hW⟩ := a2pTiny_word pool hL fa fb ha hb hQ
  have hU : (BitVec.ofNat 64 paUnd).toNat = paUnd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paUnd; norm_num)]
  unfold a2pTinyAcc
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

/-- **The accurate path does not fail** where everything within `2^-224·f` of `f = arctan(Q)/π` rounds
alike. -/
theorem a2pTinyAcc_ne {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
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

omit hD hL in
private theorem paUnd_w : (BitVec.ofNat 64 paUnd).toNat = paUnd := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paUnd; norm_num)]

omit hD hL in
set_option maxRecDepth 8000 in
/-- **The fast branch rounds to nearest**: `f` between `t` and `t + 1` halves of `2^(K - 1074)`. -/
private theorem fix_rn {K t : ℕ} {f : ℝ} (hK : K ≤ 966) (ht : t < 2 ^ 54) (hKt : K = 0 ∨ 2 ^ 53 ≤ t)
    (h1 : (t : ℝ) * 2 ^ ((K : ℤ) - 1075) < f) (h2 : f < ((t : ℝ) + 1) * 2 ^ ((K : ℤ) - 1075)) :
    RN64 (d64 (K * 2 ^ 52 + (t + 1) / 2)) f := by
  have hu := two_zpow_pos ((K : ℤ) - 1075)
  have e : (2 : ℝ) ^ ((K : ℤ) - 1074) = 2 * 2 ^ ((K : ℤ) - 1075) := by
    rw [show (K : ℤ) - 1074 = 1 + ((K : ℤ) - 1075) by ring, zpow_add₀ (by norm_num), zpow_one]
  obtain ⟨r, hr⟩ : ∃ r, r = (t + 1) / 2 := ⟨_, rfl⟩
  have r1 : t ≤ 2 * r := by omega
  have r2 : 2 * r ≤ t + 1 := by omega
  have r1' : (t : ℝ) ≤ 2 * r := by exact_mod_cast r1
  have r2' : (2 : ℝ) * r ≤ t + 1 := by exact_mod_cast r2
  rw [← hr]
  obtain ⟨fr, vr⟩ := val_kt (K := K) (t := r) (by omega) (by omega) (hKt.imp id (by omega))
  have hf : |f| < ovf64 := by
    have g1 : (t : ℝ) + 1 ≤ 2 ^ 54 := by exact_mod_cast ht
    have g2 : (2 : ℝ) ^ ((K : ℤ) - 1075) ≤ 2 ^ (-109 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have g3 := mul_le_mul g1 g2 hu.le (by norm_num)
    have g4 : (2 : ℝ) ^ 54 * 2 ^ (-109 : ℤ) ≤ 1 := by norm_num
    have g5 : 0 ≤ (t : ℝ) * 2 ^ ((K : ℤ) - 1075) := by positivity
    rw [abs_of_pos (g5.trans_lt h1)]
    exact ((h2.trans_le g3).trans_le g4).trans (by rw [ovf64_def]; norm_num)
  refine ⟨fun _ => ⟨fr, ?_⟩, fun h => absurd h (not_le.2 hf)⟩
  rw [vr]
  have hstep : (K : ℤ) - 1074 = -1074 ∨ (2 : ℝ) ^ ((K : ℤ) - 1074 + 52) ≤ f := by
    rcases hKt with rfl | hKt
    · exact .inl (by norm_num)
    · right
      have g : (2 : ℝ) ^ 53 ≤ t := by exact_mod_cast hKt
      rw [show (K : ℤ) - 1074 + 52 = 53 + ((K : ℤ) - 1075) by ring, zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_cast]
      exact (mul_le_mul_of_nonneg_right g hu.le).trans h1.le
  have h := Mathri.Pow.roundAt_eq_of_near64 (z := f) (M := r) (K := (K : ℤ) - 1074)
    (Mathri.Exp2.roundAt_mul_of_step (by omega) hstep)
    (onGrid_of_int_le _ _ (by rw [abs_le]; omega) (by omega)) (by
      have g1 := mul_le_mul_of_nonneg_right r1' hu.le
      have g2 := mul_le_mul_of_nonneg_right r2' hu.le
      rw [e, abs_lt]; push_cast; constructor <;> linarith only [h1, h2, g1, g2])
  rw [h]; push_cast; rfl

set_option maxRecDepth 8000 in
/-- **Where the branch does not fail, it rounds to nearest.** -/
theorem a2pTinyCR_rn (fm : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hf : a2pTinyFails fm (a2WordF pool (a2tWIR gTOut D)) a b = false) :
    RN64 (a2pTinyCR fm (a2WordF pool (a2tWIR gTOut D)) a b)
      (Real.arctan (val a / val b) / Real.pi) := by
  unfold a2pTinyCR
  unfold a2pTinyFails a2pTinyAccFails at hf
  split_ifs with h
  · rw [h, Bool.true_and, paUnd_w] at hf
    exact a2pTinyAcc_rn pool hD hL fa fb ha hb hQ (by simpa using hf)
  obtain ⟨K, t, hK, ht, hK2, ht2, hKt, g1, g2⟩ :=
    a2pFix_btw fm (C := 1086#64) (d := 1) (by norm_num) (by rfl) fa fb ha hb hQ (by simpa using h)
  rw [Nat.cast_one, show (K : ℤ) - 1074 - 1 = K - 1075 by ring] at g1 g2
  rw [A2pFix.rn_word hK ht hK2 ht2]
  exact fix_rn hK2 ht2 hKt g1 g2

/-- **The branch does not fail** where everything within `2^-224·f` of `f = arctan(Q)/π` rounds
alike. -/
theorem a2pTinyCR_nf (fm : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hT : Model.roundAt fmt (Real.arctan (val a / val b) / Real.pi -
        |Real.arctan (val a / val b) / Real.pi| / 2 ^ 224) =
      Model.roundAt fmt (Real.arctan (val a / val b) / Real.pi +
        |Real.arctan (val a / val b) / Real.pi| / 2 ^ 224)) :
    a2pTinyFails fm (a2WordF pool (a2tWIR gTOut D)) a b = false := by
  have h := a2pTinyAcc_ne pool hD hL fa fb ha hb hQ hT
  unfold a2pTinyFails a2pTinyAccFails
  rw [paUnd_w, decide_eq_true h, Bool.not_true, Bool.and_false]

end

end Mathri.Atanpi
