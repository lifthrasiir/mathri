/-
The last step of the binary64 powers: `Y·2^ie` from the rounded kernel result `Y = RN(th' + fl')`,
near `T = 2^(X - ie)`, in one of three ways chosen by `th` (`pd_normal`, `pd_top`, `pd_sub`). Each
holds over a range of `ie`, wider than `th` alone gives, since `X = th + tl + δ` and `ie` is only
known within one of `th`:

    normal   -1021 ≤ ie ≤ 1023     the word of Y plus ie·2^52                      exact
    top       1022 ≤ ie ≤ 1024     the word of Y plus (ie-1)·2^52, then ·2          exact, or +∞
    sub      -1075 ≤ ie ≤ -1020    the word of Y plus (ie+64)·2^52, then ·2^-64     rounded once

Each result is within one ulp of `r = T·2^ie` (`+∞` only beyond the largest finite value), given
`1/2 ≤ Y < 2` and `|Y - T| ≤ ulp T`.
-/
module

public import Mathri.Exp2.F64.Spec
import Mathri.F64.Ovf
import Mathri.F64.FastSum
public import Mathri.Pow.Spec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2` in binary64. -/
def wTwo64 : Nat := 0x4000000000000000

set_option maxRecDepth 100000 in
private theorem wTwo64_spec : Fin64 (d64 wTwo64) ∧ val (d64 wTwo64) = 2 := by
  have := of_decodes (w := wTwo64) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem max64_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [max64_def, posMax_eq, show (971 : ℤ) = ((971 : ℕ) : ℤ) from rfl, zpow_natCast,
    show 1024 = 53 + 971 from rfl, pow_add]
  generalize (2 : ℝ) ^ 971 = c
  norm_num; ring

/-- The word of `Y·2^k`, for `Y` in `[1/2, 2)` and `-1021 ≤ k ≤ 1023`. -/
private theorem pd_word {Y : Binary64} (fY : Fin64 Y) (hY1 : 1 / 2 ≤ val Y) (hY2 : val Y < 2) {k : ℤ}
    (hk1 : -1021 ≤ k) (hk2 : k ≤ 1023) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) = val Y * 2 ^ k := by
  have hP := two_zpow_pos k
  have hm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := le_trans m1022_le (by norm_num)
  refine scale_word fY k (hm.trans hY1) ?_ ?_
  · calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ (-1021 : ℤ) := by
          rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ val Y * 2 ^ k :=
          mul_le_mul hY1 (zpow_le_zpow_right₀ (by norm_num) hk1) (by positivity) (by linarith only [hY1])
  · calc val Y * 2 ^ k < 2 * 2 ^ k := mul_lt_mul_of_pos_right hY2 hP
      _ ≤ 2 * 2 ^ (1023 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hk2) (by norm_num)
      _ = 2 ^ (1024 : ℤ) := by rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring

/-- `ulp(T·2^k) = ulp(T)·2^k` for `T ≥ 1/2`, `k ≥ -1021`. -/
private theorem pd_ulp {T : ℝ} (hT1 : 1 / 2 ≤ T) {k : ℤ} (hk : -1021 ≤ k) : ulp (T * 2 ^ k) = ulp T * 2 ^ k := by
  have hm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := le_trans m1022_le (by norm_num)
  refine ulp_mul_two_zpow k (by rw [abs_of_pos (show (0 : ℝ) < T by linarith only [hT1])]; exact hm.trans hT1) ?_
  rw [abs_of_pos (mul_pos (by linarith only [hT1]) (two_zpow_pos k))]
  calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ (-1021 : ℤ) := by
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ T * 2 ^ k := mul_le_mul hT1 (zpow_le_zpow_right₀ (by norm_num) hk) (by positivity) (by linarith only [hT1])

/-- The error of `Y·2^k`, an exact result: `|Y - T|·2^k ≤ ulp(T·2^k)`. -/
private theorem pd_err {Y T : ℝ} (hT1 : 1 / 2 ≤ T) (hYT : |Y - T| ≤ ulp T) {k : ℤ} (hk : -1021 ≤ k) :
    |Y * 2 ^ k - T * 2 ^ k| ≤ ulp (T * 2 ^ k) := by
  rw [pd_ulp hT1 hk, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos k)]
  exact mul_le_mul_of_nonneg_right hYT (two_zpow_pos k).le

/-- **The normal case**: the word of `Y·2^ie`, exact. -/
theorem pd_normal {Y : Binary64} (fY : Fin64 Y) (hY1 : 1 / 2 ≤ val Y) (hY2 : val Y < 2) {T : ℝ}
    (hT1 : 1 / 2 ≤ T) (hYT : |val Y - T| ≤ ulp T) {ie : ℤ} (hie1 : -1021 ≤ ie) (hie2 : ie ≤ 1023) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) - T * 2 ^ ie| ≤ ulp (T * 2 ^ ie) := by
  obtain ⟨f, v⟩ := pd_word fY hY1 hY2 hie1 hie2
  exact ⟨f, by rw [v]; exact pd_err hT1 hYT hie1⟩

set_option maxRecDepth 100000 in
/-- **The top case**: the word of `Y·2^(ie-1)`, then `·2`: `Y·2^ie` exactly, or `+∞` when it is
beyond the largest finite value. -/
theorem pd_top {Y : Binary64} (fY : Fin64 Y) (hY1 : 1 / 2 ≤ val Y) (hY2 : val Y < 2) {T : ℝ}
    (hT1 : 1 / 2 ≤ T) (hYT : |val Y - T| ≤ ulp T) {ie : ℤ} (hie1 : 1022 ≤ ie) (hie2 : ie ≤ 1024) :
    Close64 ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0xfff0000000000000#64).toNat : Binary64) * d64 wTwo64)
      (T * 2 ^ ie) 0 := by
  have hw : BitVec.ofInt 64 (ie * 2 ^ 52) + 0xfff0000000000000#64 = BitVec.ofInt 64 ((ie - 1) * 2 ^ 52) := by
    rw [show (0xfff0000000000000#64) = BitVec.ofInt 64 (-2 ^ 52) from rfl, ← BitVec.ofInt_add]
    congr 1; ring
  rw [BitVec.add_assoc, hw]
  obtain ⟨fw, vw⟩ := pd_word fY hY1 hY2 (k := ie - 1) (by omega) (by omega)
  obtain ⟨f2, v2⟩ := wTwo64_spec
  set w : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
    BitVec.ofInt 64 ((ie - 1) * 2 ^ 52)).toNat
  have hprod : val w * val (d64 wTwo64) = val Y * 2 ^ ie := by
    rw [vw, v2, mul_assoc, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
  have hpos : 0 < val w * val (d64 wTwo64) := by
    rw [hprod]; exact mul_pos (by linarith only [hY1]) (two_zpow_pos ie)
  have he := pd_err hT1 hYT (k := ie) (by omega)
  have hr0 : 0 < T * 2 ^ ie := mul_pos (by linarith only [hT1]) (two_zpow_pos ie)
  rcases mul_ovf fw f2 hpos with ⟨f, v⟩ | ⟨e, gt⟩
  · left
    refine ⟨f, ?_⟩
    rw [v, hprod, roundAt_of_onGrid ?_, zpow_zero, one_mul]
    · exact he
    · rw [← hprod, v2, mul_comm]; exact onGrid_two_mul (onGrid_val fw)
  · right
    refine ⟨?_, ?_⟩
    · rw [e]; unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]
    · rw [max64_eq, abs_of_pos hr0, zpow_zero, one_mul]
      rw [hprod] at gt
      have := (abs_le.1 he).2
      linarith only [gt, this]

set_option maxRecDepth 100000 in
/-- **The subnormal case**: the word of `Y·2^(ie+64)`, then `·2^-64`, rounded once. -/
theorem pd_sub {Y : Binary64} (fY : Fin64 Y) (hY1 : 1 / 2 ≤ val Y) (hY2 : val Y < 2) {T : ℝ}
    (hT1 : 1 / 2 ≤ T) (hT2 : T < 2) (hYT : |val Y - T| ≤ ulp T) (hYT1 : 1 ≤ T → 1 ≤ val Y) {ie : ℤ}
    (hie1 : -1075 ≤ ie) (hie2 : ie ≤ -1020) :
    Fin64 ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) ∧
      |val ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
        BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64).toNat : Binary64) * d64 wM64) -
          T * 2 ^ ie| ≤ ulp (T * 2 ^ ie) := by
  have hw : BitVec.ofInt 64 (ie * 2 ^ 52) + 0x0400000000000000#64 =
      BitVec.ofInt 64 ((ie + 64) * 2 ^ 52) := by
    rw [show (0x0400000000000000#64) = BitVec.ofInt 64 (64 * 2 ^ 52) from rfl, ← BitVec.ofInt_add]
    congr 1; ring
  rw [BitVec.add_assoc, hw]
  obtain ⟨fw, vw⟩ := pd_word fY hY1 hY2 (k := ie + 64) (by omega) (by omega)
  obtain ⟨fm, vm⟩ := wM64_spec
  set w : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y) +
    BitVec.ofInt 64 ((ie + 64) * 2 ^ 52)).toNat
  have hprod : val w * val (d64 wM64) = val Y * 2 ^ ie := by
    rw [vw, vm, mul_assoc]
    congr 1
    rw [zpow_add₀ (by norm_num), mul_assoc]
    norm_num
  have hP := two_zpow_pos ie
  have fp : Fin64 (w * d64 wM64) := mul_fin fw fm (by
    rw [hprod]
    have hp : (2 : ℝ) ^ ie ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have := mul_le_mul hY2.le hp hP.le (by norm_num)
    exact le_2_1023 (by rw [abs_of_pos (mul_pos (by linarith only [hY1]) hP)]; linarith only [this]))
  refine ⟨fp, ?_⟩
  rw [mul_val fp, hprod]
  -- exact when `Y·2^ie` is normal
  by_cases hx : -1021 ≤ ie ∨ (ie = -1022 ∧ 1 ≤ T)
  · have hk : -1022 ≤ ie := by omega
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val Y * 2 ^ ie := by
      rcases hx with h | ⟨h, hT⟩
      · calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ (-1021 : ℤ) := by
              rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
          _ ≤ val Y * 2 ^ ie :=
              mul_le_mul hY1 (zpow_le_zpow_right₀ (by norm_num) h) (by positivity) (by linarith only [hY1])
      · rw [h]; have := hYT1 hT
        have h0 := two_zpow_pos (-1022)
        nlinarith
    have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ T * 2 ^ ie := by
      rcases hx with h | ⟨h, hT⟩
      · calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ (-1021 : ℤ) := by
              rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
          _ ≤ T * 2 ^ ie :=
              mul_le_mul hT1 (zpow_le_zpow_right₀ (by norm_num) h) (by positivity) (by linarith only [hT1])
      · rw [h]; have h0 := two_zpow_pos (-1022); nlinarith
    obtain ⟨fs, vs⟩ := scale_word fY ie (le_trans m1022_le (by linarith only [hY1])) hn
      (by
        have hp : (2 : ℝ) ^ ie ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have := mul_le_mul hY2.le hp hP.le (by norm_num)
        have h4 : (2 : ℝ) < 2 ^ (1024 : ℤ) := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4)
          (le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
        linarith only [this, h4])
    rw [roundAt_of_onGrid (by rw [← vs]; exact onGrid_val fs)]
    have hu : ulp (T * 2 ^ ie) = ulp T * 2 ^ ie :=
      ulp_mul_two_zpow ie (by rw [abs_of_pos (show (0 : ℝ) < T by linarith only [hT1])]; exact le_trans m1022_le (by linarith only [hT1]))
        (by rw [abs_of_pos (mul_pos (by linarith only [hT1]) hP)]; exact hT0)
    rw [hu, ← sub_mul, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_right hYT hP.le
  · -- `|Y - T|·2^ie ≤ 2^-1075`, half the smallest ulp
    apply faithful
    have hmin := ulp64_ge_min (T * 2 ^ ie)
    have key : |val Y * 2 ^ ie - T * 2 ^ ie| ≤ 2 ^ (-1075 : ℤ) := by
      rw [← sub_mul, abs_mul, abs_of_pos hP]
      have hT0 : T ≠ 0 := by intro h; rw [h] at hT1; norm_num at hT1
      have hie3 : ie ≤ -1022 := by by_contra h; exact hx (Or.inl (by omega))
      rcases lt_or_ge T 1 with hT | hT
      · -- `ulp T ≤ 2^-53`, `ie ≤ -1022`
        have hu := ulp_le_of_lt (E := 0) hT0 (by norm_num) (by rw [abs_of_pos (by linarith only [hT1])]; simpa using hT)
        have hp : (2 : ℝ) ^ ie ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 : ℝ) ^ (0 - 53 : ℤ) * 2 ^ (-1022 : ℤ) := mul_le_mul (hYT.trans hu) hp hP.le (by positivity)
          _ = 2 ^ (-1075 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      · -- `ulp T ≤ 2^-52`, `ie ≤ -1023`
        have hie4 : ie ≤ -1023 := by
          by_contra h; exact hx (Or.inr ⟨by omega, hT⟩)
        have hu := ulp_le_of_lt (E := 1) hT0 (by norm_num) (by rw [abs_of_pos (by linarith only [hT1])]; simpa using hT2)
        have hp : (2 : ℝ) ^ ie ≤ 2 ^ (-1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 : ℝ) ^ (1 - 53 : ℤ) * 2 ^ (-1023 : ℤ) := mul_le_mul (hYT.trans hu) hp hP.le (by positivity)
          _ = 2 ^ (-1075 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have e : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) / 2 := by
      rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [e] at key
    exact key.trans (div_le_div_of_nonneg_right hmin (by norm_num))

end Mathri.Pow
