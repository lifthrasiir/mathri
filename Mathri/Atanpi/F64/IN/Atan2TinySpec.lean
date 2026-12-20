/-
**The tiny branch of the binary64 `atan2pi_in` encloses strictly** (`a2pTinyIn_enclX`): on finite
`0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, where no binary64 lies within `2^-224·f` of
`f = arctan(Q)/π` (the strict `Mathri.TMD.atan2pi_in_tmd` on `x > 0`, `|y| < |x|`), the ends of the
word are strict. As `atan2pi_cr`'s tiny branch (`a2pTiny_word`, `t_main`) with `pow`'s interval
output: `ie' > 0` gives `InN64` by `Mathri.Pow.paOutIn_in`; `ie' = 0` gives the word `0` and
`f < 2^-1100` (`Mathri.Pow.inN_zero`).
-/
module

public import Mathri.Atanpi.F64.IN.Atan2TinyFn
public import Mathri.Atanpi.F64.Atan2TinyOut
public import Mathri.F64.Directed
import Mathri.Atanpi.F64.CR.Atan2TinyRN
import Mathri.Atanpi.F64.CR.Atan2TinySpec
import Mathri.Pow.F64.IN.AccOut
import Mathri.Pow.F64.IN.LinOut

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF)
open Mathri.Pow (paOutIn InN64 decLo64 decHi64 ofW64)

set_option exponentiation.threshold 2000

section
variable (pool : Nat → Binary32) {D : A2AccData} (hD : A2AccInst D) (hL : A2LinOK D = true)
include hD hL

omit hD in
private theorem word_ofIn {a1 b : Binary64} (fa1 : Fin64 a1) (fb : Fin64 b)
    (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a1) (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) {s : ℕ} (hs : s < 2)
    {sv : BitVec 64} (hsv : sv.toNat = s) (hQ : val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b ≤ 1 / 2 ^ 55) :
    ∃ wa wb s' : ℕ, 55 ≤ a2tD wa wb s' ∧
      a2tF wa wb s' = Real.arctan (val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b) / Real.pi ∧
      (a2WordF pool (a2tWIR gTOutIn D) (bits64 a1) (bits64 b) sv).toNat =
        paOutIn (a2tRr D wa wb s') (a2tIE D wa wb s') := by
  obtain ⟨hd, hQe⟩ := a2p_tinyQ fa1 fb ha1 hb hQ
  refine ⟨ExecFloat.Binary.toNatBits a1, ExecFloat.Binary.toNatBits b, s, hd, by unfold a2tF; rw [hQe], ?_⟩
  have hw := a2tWIR_eval pool gTOutIn_out hL (bits64 a1) (bits64 b) sv (by omega)
  rw [sp64_bits, sp64_bits, hsv] at hw
  rw [hw, a2tOut]
  exact ow_toNat (Mathri.Pow.paOutIn_lt64 (a2tRr_lt7 _ _ _ _) (a2tIE_lt _ _ _ _))

omit hD hL in
private theorem tinyW_eqIn (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) :
    a2pTinyW wF a b = wF (bits64 (if decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = true
      then a * d64 w2p64 else a)) (bits64 b)
      (if decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = true then 1#64 else 0#64) := rfl

omit hD in
/-- The word of the tiny branch: `paOutIn` on the model's `N - 2^256` and `ie'`. -/
theorem a2pTiny_wordIn {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55) :
    ∃ wa wb s : ℕ, 55 ≤ a2tD wa wb s ∧ a2tF wa wb s = Real.arctan (val a / val b) / Real.pi ∧
      (a2pTinyW (a2WordF pool (a2tWIR gTOutIn D)) a b).toNat =
        paOutIn (a2tRr D wa wb s) (a2tIE D wa wb s) := by
  have hb' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hb
  obtain ⟨fa1, ha1, va⟩ := a2p_a1 fa ha
  rw [tinyW_eqIn]
  revert fa1 ha1 va
  generalize decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = sub
  intro fa1 ha1 va
  rw [va] at hQ ⊢
  cases sub
  · exact word_ofIn pool hL fa1 fb ha1 hb' (s := 0) (by norm_num) rfl hQ
  · exact word_ofIn pool hL fa1 fb ha1 hb' (s := 1) (by norm_num) rfl hQ

/-- **The tiny branch of `atan2pi_in` encloses `arctan(Q)/π` strictly**, where no binary64 lies
within `2^-224` of it, relatively. -/
theorem a2pTinyIn_enclX {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hax : ∀ z : Binary64, Fin64 z →
      |Real.arctan (val a / val b) / Real.pi| / 2 ^ 224 <
        |val z - Real.arctan (val a / val b) / Real.pi|) :
    EnclX (a2pTinyIn (a2WordF pool (a2tWIR gTOutIn D)) a b).1
      (a2pTinyIn (a2WordF pool (a2tWIR gTOutIn D)) a b).2
      (Real.arctan (val a / val b) / Real.pi) := by
  obtain ⟨wa, wb, s, hd, hF, hW⟩ := a2pTiny_wordIn pool hL fa fb ha hb hQ
  obtain ⟨hR, hpos, hzero⟩ := t_main hD wa wb s hd
  refine Mathri.Pow.dec_enclX64 ?_
  rw [hW, ← hF]
  by_cases hIE : 0 < a2tIE D wa wb s
  · have hs := hpos hIE
    have hf0 : 0 < a2tF wa wb s := by
      have := (abs_lt.1 hs).1
      have hc : (0 : ℝ) < 2 ^ ((a2tIE D wa wb s : ℤ) - 2304) := by positivity
      have hN : (2 : ℝ) ^ 256 ≤ ((2 ^ 256 + a2tRr D wa wb s : ℕ) : ℝ) := by
        push_cast; linarith only [show (0 : ℝ) ≤ a2tRr D wa wb s from Nat.cast_nonneg _]
      nlinarith only [this, hc, hN]
    refine Mathri.Pow.paOutIn_in hR hs fun z fz hz => ?_
    exfalso
    have h1 := hax z fz
    rw [← hF, abs_of_pos hf0, abs_sub_comm] at h1
    have h2 : a2tF wa wb s / 2 ^ 248 ≤ a2tF wa wb s / 2 ^ 224 :=
      div_le_div_of_nonneg_left hf0.le (by positivity) (by norm_num)
    linarith only [h1, h2, hz]
  · have h0 : a2tIE D wa wb s = 0 := by omega
    obtain ⟨f0, f1⟩ := hzero h0
    rw [h0, show paOutIn (a2tRr D wa wb s) 0 = 0 by unfold paOutIn; simp]
    exact Mathri.Pow.inN_zero f0 (lt_trans f1 (by norm_num))

end

end Mathri.Atanpi
