/-
**The tiny branch of the binary64 `atan2pi_p0` is faithful** (`a2pTiny_faith`): on finite
`0 < a ≤ b`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, `a2pTiny` is within an ulp of `arctan(Q)/π`,
subnormal results and those below the least subnormal included.

`tiny_out`: on `A ∈ [1/4, 1/2)`, `B ∈ [1/2, 1)` and the exponent field `f` of `2^(e + 1074)`,
`Q = (A/B)·2^e`, the double-double quotient and its product by `1/π` give `w` within
`(2^-67 + 30·2^-60)` relative of `(A/B)/π`, `z = RN(w)`, and `r = (z·2^(e+1074))·2^-1074`:

* when `z·2^(e+1074)` is normal, the first product is exact and `r = RN(RN(w)·2^e)`, within an ulp
  of `arctan(Q)/π` (`Mathri.Atanpi.tiny_dbl`, with `atan_tiny100`);
* otherwise `2^e < 2^-1074`, and `r` and `arctan(Q)/π` both lie in `[0, 2^-1074]`.

`a2pTiny_faith` reads `A`, `B` and `f` off the words (`Mathri.Atan2.w64_norm`), after `a·2^64` for a
subnormal `a`.
-/
module

public import Mathri.Atanpi.F64.Atan2Tiny
import Mathri.Atanpi.F64.Atan2TinyErr
import Mathri.Atan2.F64.Word
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.Comb
import Mathri.F64.Ops
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan2 (a2Norm w64_norm w64_pos_word w64_val_normal w64_fin_of)

set_option exponentiation.threshold 2000

/-- The double-double `RN(RN(A/B)/π)` of the tiny branch. -/
def a2pZ (fm : Bool) (A B : Binary64) : Binary64 :=
  a64Sum (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2))

theorem a2pPow_grid (k : ℤ) (hk : -1074 ≤ k) : OnGrid ((2 : ℝ) ^ k) := by
  simpa using onGrid_of_int 1 k (by norm_num) hk

/-- The value of the word `f·2^52`, `1 ≤ f ≤ 2046`: `2^(f - 1023)`. -/
theorem a2pPow_word {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 2046) :
    Fin64 (d64 (f * 2 ^ 52)) ∧ val (d64 (f * 2 ^ 52)) = 2 ^ ((f : ℤ) - 1023) := by
  refine ⟨w64_fin_of (by omega), ?_⟩
  rw [w64_val_normal (by omega) (by omega)]
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero]
  push_cast
  rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- **The output stage**: on `A ∈ [1/4, 1/2)`, `B ∈ [1/2, 1)`, `Q = (A/B)·2^(f - 2097) ≤ 2^-55`. -/
theorem tiny_out (fm : Bool) {A B : Binary64} {f : ℕ} {Q : ℝ} (fA : Fin64 A) (fB : Fin64 B)
    (hA1 : 1 / 4 ≤ val A) (hA2 : val A < 1 / 2) (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1)
    (hf1 : 1 ≤ f) (hQd : Q = val A / val B * 2 ^ ((f : ℤ) - 2097)) (hQ : Q ≤ 1 / 2 ^ 55) :
    Fin64 ((a2pZ fm A B * d64 (f * 2 ^ 52 % 2 ^ 64)) * d64 1) ∧
      |val ((a2pZ fm A B * d64 (f * 2 ^ 52 % 2 ^ 64)) * d64 1) - Real.arctan Q / Real.pi| ≤
        ulp (Real.arctan Q / Real.pi) := by
  have hBp : 0 < val B := by linarith only [hB1]
  set T := val A / val B with hTd
  have hT1 : 1 / 4 < T := by
    rw [hTd, lt_div_iff₀ hBp]; nlinarith only [hA1, hB2]
  have hT2 : T < 1 := by rw [hTd, div_lt_one hBp]; linarith only [hA2, hB1]
  set e : ℤ := (f : ℤ) - 2097 with hed
  have hep := two_zpow_pos e
  -- `e ≤ -54`
  have he : e ≤ -54 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-53 : ℤ) = 4 / 2 ^ 55 := by norm_num
    rw [h2] at h1
    have : 1 / 4 * (4 / 2 ^ 55) < T * 2 ^ e := mul_lt_mul hT1 h1 (by norm_num) (by linarith only [hT1])
    rw [hQd] at hQ; linarith only [this, hQ]
  have hf2 : f ≤ 2043 := by omega
  rw [show f * 2 ^ 52 % 2 ^ 64 = f * 2 ^ 52 from Nat.mod_eq_of_lt (by omega)]
  -- the double-double quotient
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  obtain ⟨fq1, fq2, hq1a, hq1b, hq2, hqe⟩ := a64DivS_spec67 (fm := fm) fA fz0 fB
    (by linarith only [hA2]) (by rw [vz0, abs_zero]; linarith only [hA1]) hB1
    (by linarith only [hB2]) (by rw [← hTd]; linarith only [hT1]) (by linarith only [hA2, hB1])
  rw [vz0, add_zero, ← hTd] at hqe
  have hqe' := abs_le.1 hqe
  -- its product by `1/π`
  obtain ⟨fp, fs, hM, hb⟩ := ap64MulS_spec fm (k := ((a64DivS fm A (d64 wZero64) B).1,
      (a64DivS fm A (d64 wZero64) B).2)) (T := T) (ε := 1 / 2 ^ 67) fq1 fq2
    (by linarith only [hT1]) (by linarith only [hT2]) (by linarith only [hq1a])
    (by linarith only [hq1b])
    (by have := abs_le.1 hq2; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hqe'.2, hT1])
    (by norm_num) (by norm_num) (by rw [show 1 / 2 ^ 67 * T = T / 2 ^ 67 by ring]; exact hqe)
  obtain ⟨fz, vz⟩ := a64Sum_spec fp fs hb
  set w := val (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1,
    (a64DivS fm A (d64 wZero64) B).2)).1 + val (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1,
    (a64DivS fm A (d64 wZero64) B).2)).2 with hwd
  set V := T * (1 / Real.pi) with hVd
  have hip1 : 1 / 4 < 1 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_lt_four]
  have hip2 : 1 / Real.pi < 1 / 3 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith only [Real.pi_gt_three]
  have hV1 : 1 / 16 < V := by
    have := mul_lt_mul'' hT1 hip1 (by norm_num) (by norm_num); linarith only [this]
  have hV2 : V < 1 / 3 := by
    have := mul_lt_mul'' hT2 hip2 (by linarith only [hT1]) (by positivity); linarith only [this]
  have hM' := abs_le.1 hM
  have hw1 : 1 / 32 ≤ w := by nlinarith only [hM'.1, hV1]
  have hw2 : w ≤ 1 / 2 := by nlinarith only [hM'.2, hV2, hV1]
  -- `z = RN(w)` in `[1/32, 1]`
  have fz' : Fin64 (a2pZ fm A B) := fz
  have vz' : val (a2pZ fm A B) = Model.roundAt fmt w := vz
  clear fz vz
  set z := a2pZ fm A B with hzd
  have g32 : OnGrid (1 / 32 : ℝ) := by
    have h := a2pPow_grid (-5) (by norm_num)
    rwa [show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num] at h
  have hz1 : 1 / 32 ≤ val z := by
    rw [vz']; exact rn_ge g32 hw1
  have hz2 : val z ≤ 1 := by
    rw [vz']; exact rn_le (by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num))
      (by linarith only [hw2])
  -- the scale `2^(e + 1074)` and `2^-1074`
  obtain ⟨fS, vS⟩ := a2pPow_word (f := f) hf1 (by omega)
  rw [show (f : ℤ) - 1023 = e + 1074 by omega] at vS
  obtain ⟨f1, v1⟩ := val_sub_word (n := 1) (by norm_num)
  rw [Nat.cast_one, one_mul] at v1
  have hk1 : (2 : ℝ) ^ (e + 1074) ≤ 2 ^ (1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hk0 := two_zpow_pos (e + 1074)
  have hzS : |val z * val (d64 (f * 2 ^ 52))| ≤ 2 ^ (1020 : ℤ) := by
    rw [vS, abs_of_nonneg (by positivity)]
    calc val z * 2 ^ (e + 1074) ≤ 1 * 2 ^ (1020 : ℤ) := mul_le_mul hz2 hk1 hk0.le (by norm_num)
      _ = _ := one_mul _
  have fz1 := mul_fin fz' fS (hzS.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vz1 := mul_val fz1
  rw [vS] at vz1 hzS
  set z1 := z * d64 (f * 2 ^ 52) with hz1d
  have hz1n : 0 ≤ val z1 := by rw [vz1]; exact roundAt_nonneg (by positivity)
  have hz1b : val z1 ≤ 2 ^ (1020 : ℤ) := by
    rw [vz1]; exact rn_le (a2pPow_grid _ (by norm_num)) ((le_abs_self _).trans hzS)
  have fr : Fin64 (z1 * d64 1) := by
    refine mul_fin fz1 f1 ?_
    rw [v1, abs_of_nonneg (mul_nonneg hz1n (two_zpow_pos _).le)]
    calc val z1 * 2 ^ (-1074 : ℤ) ≤ 2 ^ (1020 : ℤ) * 1 :=
          mul_le_mul hz1b (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
            (two_zpow_pos _).le
      _ ≤ _ := by rw [mul_one]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have vr := mul_val fr
  rw [v1] at vr
  refine ⟨fr, ?_⟩
  -- the target
  have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
  have hat0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have ht0 : 0 ≤ Real.arctan Q / Real.pi := div_nonneg hat0 Real.pi_pos.le
  rw [vr]
  by_cases hN : (2 : ℝ) ^ (-1022 : ℤ) ≤ val z * 2 ^ (e + 1074)
  · -- the first product is exact
    have hz0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
      rw [abs_of_pos (by linarith only [hz1])]
      exact le_trans (by norm_num) hz1
    have h := roundAt_mul_two_zpow (e + 1074) hz0 (by rwa [abs_of_pos (by positivity)])
    rw [roundAt_of_onGrid (onGrid_val fz')] at h
    rw [vz1, h, mul_assoc, ← zpow_add₀ (by norm_num), show e + 1074 + -1074 = e by ring, vz']
    apply tiny_dbl (by omega) (le_trans (by norm_num) hw1) ht0
    -- `w·2^e` within `2^-55` relative of `arctan(Q)/π`
    have hA := atan_tiny100 hQ0 hQ
    have hQV : Q / Real.pi = V * 2 ^ e := by rw [hQd, hVd]; ring
    have h1 : |w * 2 ^ e - Q / Real.pi| ≤ (1 / 2 ^ 67 + 30 / 2 ^ 60) * (Q / Real.pi) := by
      rw [hQV, ← sub_mul, abs_mul, abs_of_pos hep, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM hep.le
    have h2 : |Q / Real.pi - Real.arctan Q / Real.pi| ≤ Real.arctan Q / Real.pi / 2 ^ 100 := by
      rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_div, mul_comm (Real.pi), ← div_div]
      exact div_le_div_of_nonneg_right hA Real.pi_pos.le
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, ht0]
  · -- `2^e < 2^-1074`: both lie in `[0, 2^-1074]`
    rw [not_le] at hN
    have hk : (2 : ℝ) ^ (e + 1074) < 1 := by
      have : 1 / 32 * 2 ^ (e + 1074) ≤ val z * 2 ^ (e + 1074) :=
        mul_le_mul_of_nonneg_right hz1 hk0.le
      have h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 32 := le_trans (by norm_num) (le_refl _)
      generalize (2 : ℝ) ^ (-1022 : ℤ) = c at hN h1022
      linarith only [this, hN, h1022]
    have he2 : (2 : ℝ) ^ e < 2 ^ (-1074 : ℤ) := by
      rw [zpow_add₀ (by norm_num)] at hk
      have h0 := two_zpow_pos (1074 : ℤ)
      have h1 : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (1074 : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      exact lt_of_mul_lt_mul_right (hk.trans_eq h1.symm) h0.le
    have hz1c : val z1 ≤ 1 := by
      rw [vz1]; exact rn_le (by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num))
        (le_trans hN.le (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
    have hr1 : Model.roundAt fmt (val z1 * 2 ^ (-1074 : ℤ)) ≤ 2 ^ (-1074 : ℤ) :=
      rn_le (a2pPow_grid _ (le_refl _)) (mul_le_of_le_one_left (two_zpow_pos _).le hz1c)
    have hr0 : 0 ≤ Model.roundAt fmt (val z1 * 2 ^ (-1074 : ℤ)) :=
      roundAt_nonneg (mul_nonneg hz1n (two_zpow_pos _).le)
    have ht1 : Real.arctan Q / Real.pi ≤ 2 ^ (-1074 : ℤ) := by
      have a1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0
      have a2 : Real.arctan Q / Real.pi ≤ Real.arctan Q :=
        div_le_self hat0 (by linarith only [Real.pi_gt_three])
      have a3 : Q ≤ 2 ^ e := by
        rw [hQd]; exact mul_le_of_le_one_left hep.le (by linarith only [hT2])
      generalize (2 : ℝ) ^ (-1074 : ℤ) = G at he2 ⊢
      linarith only [a1, a2, a3, he2]
    have hu := ulp64_ge_min (Real.arctan Q / Real.pi)
    generalize (2 : ℝ) ^ (-1074 : ℤ) = G at hr0 hr1 hu ht1 ⊢
    rw [abs_le]; constructor <;> linarith only [hr0, hr1, ht0, ht1, hu]

end Mathri.Atanpi
