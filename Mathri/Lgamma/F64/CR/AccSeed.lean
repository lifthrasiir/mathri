/-
The seed of Newton's reciprocal in Stirling's path of the accurate path of `lgamma` and
`tgamma`: the word `r` of `RN(1/|x|)`, `|x| ≥ 32`, scaled by `lgRho` is within `2^194` of
`2^244/M`, relative to it (`lgSeed_spec`, the field `stir` of `LgIn`).
-/
module

public import Mathri.Lgamma.F64.CR.LinEngBase
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The value of a positive finite word. -/
private theorem val_eq_wM {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∧
      val x = (wM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((wE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  have hw : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
    have := (fin_iff_word64 x).1 hx
    omega
  refine ⟨hw, ?_⟩
  rw [val_eq_wordVal hx h, ← wval_eq_wordVal hw]
  unfold wval
  rw [wME_eq, Nat.mod_eq_of_lt h]

/-- **Newton's seed**: for the word `a` of `|x| ≥ 32` and `r` of `RN(1/|x|)`. -/
theorem lgSeed_spec {o : Binary64} (ho : Fin64 o) (ho1 : val o = 1) {a : ℕ}
    (a0 : 0x4040000000000000 ≤ a) (a1 : a < 0x7ff0000000000000) :
    ExecFloat.Binary.toNatBits (o / (ExecFloat.Binary.ofNatBits a : Binary64)) < 2 ^ 63 ∧
      |((wM a : ℤ) * lgRho a (ExecFloat.Binary.toNatBits
          (o / (ExecFloat.Binary.ofNatBits a : Binary64)))) - 2 ^ 244| ≤ 2 ^ 194 := by
  set b : Binary64 := ExecFloat.Binary.ofNatBits a with hbd
  have hb : Fin64 b := fin_of_word a1
  have hbits : ExecFloat.Binary.toNatBits b = a := bits_lt64 a (by omega)
  have hbv := (val_eq_wM hb (by rw [hbits]; omega)).2
  rw [hbits] at hbv
  have hM : wM a < 2 ^ 53 := wM_lt a
  have hM0 : 2 ^ 52 ≤ wM a := by
    unfold wM; rw [ite_eq_right (show a / 2 ^ 52 ≠ 0 by omega)]; omega
  have hE : 1028 ≤ wE a ∧ wE a < 2047 := by unfold wE; omega
  set X := val b with hXd
  have hMR : (2 : ℝ) ^ 52 ≤ wM a := by exact_mod_cast hM0
  have hMR' : (wM a : ℝ) < 2 ^ 53 := by exact_mod_cast hM
  have hX32 : 32 ≤ X := by
    have h1 : (2 : ℝ) ^ (-47 : ℤ) ≤ 2 ^ ((wE a : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hMR h1 (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-47 : ℤ) = 32 := by norm_num
    linarith only [h2, h3, hbv]
  have hX : X ≤ 2 ^ 1024 := by
    have h1 : (2 : ℝ) ^ ((wE a : ℤ) - 1075) ≤ 2 ^ (971 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hMR'.le h1 (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (971 : ℤ) = 2 ^ 1024 := by
      rw [show (971 : ℤ) = (971 : ℕ) by norm_num, zpow_natCast, ← pow_add]
    linarith only [h2, h3, hbv]
  have hX0 : 0 < X := by linarith only [hX32]
  have hq : |val o / X| ≤ 2 ^ (1023 : ℤ) := by
    rw [ho1, abs_of_pos (div_pos one_pos hX0)]
    refine le_trans ((div_le_one hX0).2 (by linarith only [hX32])) ?_
    exact one_le_zpow₀ (by norm_num) (by norm_num)
  have hf : Fin64 (o / b) := div_fin ho hb hX0.ne' hq
  set y := val (o / b) with hyd
  -- the relative error of `RN(1/X)`, subnormal results included
  have herr : |X * y - 1| ≤ 1 / 2 ^ 50 := by
    have h1 : |y - 1 / X| ≤ u * |1 / X| + η := by
      rw [hyd, div_val hb hf, ho1]; exact roundAt_err _
    rw [abs_of_pos (div_pos one_pos hX0)] at h1
    have h2 : X * y - 1 = X * (y - 1 / X) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hX0.le
    have h4 : X * (u * (1 / X) + η) = u + X * η := by field_simp
    have hη : (0 : ℝ) ≤ η := by unfold η; positivity
    have h5 := mul_le_mul_of_nonneg_right hX hη
    have h6 : u + 2 ^ 1024 * η ≤ 1 / 2 ^ 50 := by
      have e : (2 : ℝ) ^ 1024 * η = 1 / 2 ^ 51 := by
        unfold η
        rw [show (-1075 : ℤ) = -(1075 : ℕ) by norm_num, zpow_neg, zpow_natCast,
          show 1075 = 1024 + 51 by norm_num, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, one_div]
      rw [e, u_val]; norm_num
    rw [h2, abs_mul, abs_of_pos hX0]
    exact (h3.trans_eq h4).trans ((add_le_add le_rfl h5).trans h6)
  obtain ⟨e1, e2⟩ := abs_le.1 herr
  have hXy : 1 / 2 ≤ X * y := by
    have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 := by norm_num
    linarith only [e1, this]
  have hy0 : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le one_half_pos hXy) hX0.le
  set r := ExecFloat.Binary.toNatBits (o / b) with hrd
  have hr63 : r < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign (o / b) hf).2.1 (by omega)
    exact absurd hy0 (not_lt.2 this)
  refine ⟨hr63, ?_⟩
  have hyv : y = (wM r : ℝ) * 2 ^ ((wE r : ℤ) - 1075) := (val_eq_wM hf hr63).2
  have hMr : wM r < 2 ^ 53 := wM_lt r
  have hMrR : (wM r : ℝ) < 2 ^ 53 := by exact_mod_cast hMr
  -- the exponents add up
  have hprod : X * y = ((wM a : ℝ) * wM r) *
      2 ^ (((wE a : ℤ) - 1075) + ((wE r : ℤ) - 1075)) := by
    rw [hbv, hyv, zpow_add₀ (by norm_num)]; ring
  have hsum : 2043 ≤ wE a + wE r := by
    by_contra h
    have h1 : (2 : ℝ) ^ (((wE a : ℤ) - 1075) + ((wE r : ℤ) - 1075)) ≤ 2 ^ (-108 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hMR'.le hMrR.le (Nat.cast_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ 53 * 2 ^ 53 * 2 ^ (-108 : ℤ) = 1 / 4 := by norm_num
    have h5 := (hXy.trans_eq hprod).trans (h3.trans_eq h4)
    exact absurd h5 (by norm_num)
  set k := wE r + wE a - 1906 with hk
  have key : (((wM a : ℤ) * lgRho a r : ℤ) : ℝ) = 2 ^ 244 * (X * y) := by
    have hkz : ((k : ℕ) : ℤ) =
        ((244 : ℕ) : ℤ) + (((wE a : ℤ) - 1075) + ((wE r : ℤ) - 1075)) := by omega
    have h1 : (2 : ℝ) ^ k =
        2 ^ 244 * 2 ^ (((wE a : ℤ) - 1075) + ((wE r : ℤ) - 1075)) := by
      rw [← zpow_natCast (2 : ℝ) k, hkz, zpow_add₀ two_ne_zero, zpow_natCast]
    unfold lgRho
    rw [← hk, hprod]
    push_cast
    rw [h1]; ring
  have hfin : |(((wM a : ℤ) * lgRho a r : ℤ) : ℝ) - 2 ^ 244| ≤ 2 ^ 194 := by
    have e : (2 : ℝ) ^ 244 * (X * y) - 2 ^ 244 = 2 ^ 244 * (X * y - 1) := by ring
    rw [key, e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 244)]
    refine (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq ?_
    rw [show (244 : ℕ) = 194 + 50 by norm_num, pow_add]
    field_simp
  exact_mod_cast hfin

end Mathri.Lgamma
