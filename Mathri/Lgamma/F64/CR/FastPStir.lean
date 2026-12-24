/-
Stirling's path of the lgamma fast model (`lgFastStir`, `8.5 ≤ x`): `stirDD` below `2^52`,
`lgFastBig` above, `lgFastStir_spec`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastPStirBig
import Mathri.Lgamma.F64.CR.FastPStirOps
import Mathri.Lgamma.F64.CR.FastLn
import Mathri.Lgamma.F64.CR.FastStirK
import Mathri.Lgamma.F64.CR.AccLow
import Mathri.F64.Interval
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Log2 (ln2H3 ln2_mem3)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

private theorem fw0'' : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  have := val_sub_word (n := 0) (by norm_num)
  exact ⟨this.1, by rw [fw, this.2]; simp⟩

/-- `8.5 ≤ x`: `log Γ(x) ≥ 1`. -/
private theorem one_le_lg {x : ℝ} (hx : 17 / 2 ≤ x) : 1 ≤ Real.log (Real.Gamma x) := by
  have h8 : (8 : ℝ) ≤ x := by linarith only [hx]
  have e8 : Real.Gamma 8 = 5040 := by
    rw [show (8 : ℝ) = ((7 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have m : Real.Gamma 8 ≤ Real.Gamma x :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2 : ℝ) ≤ 8)
      (by linarith only [h8] : (2 : ℝ) ≤ x) h8
  rw [e8] at m
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) m)]
  have := Real.exp_one_lt_d9
  linarith only [this, m]

/-- **Stirling's path**: within `2^-66·L`. -/
theorem lgFastStir_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : 17 / 2 ≤ val x)
    (hx1 : val x ≤ Mathri.TMD.lgammaTop) :
    Fin64 (lgFastStir nf x).1 ∧ Fin64 (lgFastStir nf x).2 ∧
      |val (lgFastStir nf x).1 + val (lgFastStir nf x).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by norm_num) hx
  have L1 := one_le_lg hx
  set X := val x with hX
  set L := Real.log (Real.Gamma X) with hL
  have eL : lgam X = L := by
    unfold lgam
    rw [abs_of_pos (Real.Gamma_pos_of_pos x0)]
  have aL : |L| = L := abs_of_nonneg (le_trans zero_le_one L1)
  rw [eL, aL]
  obtain ⟨fz, vz⟩ := fw0''
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
    refine le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) ?_
    rw [← hX]; linarith only [hx]
  obtain ⟨g1, g2, g3, g4⟩ := lnDD_spec nf (a := (x, fw 0)) fx fz low (by
    rw [vz, abs_zero]; exact div_nonneg x0.le (by positivity))
  simp only [vz, add_zero, ← hX] at g3 g4
  have xtop : X ≤ 2 ^ 1015 := by
    refine hx1.trans ?_
    show (6567216112423335 : ℝ) * 2 ^ 962 ≤ 2 ^ 1015
    rw [show (2 : ℝ) ^ 1015 = 2 ^ 53 * 2 ^ 962 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have lx : |Real.log X| ≤ 704 := by
    have a := Real.log_nonneg (show 1 ≤ X by linarith only [hx])
    have b := Real.log_le_log x0 xtop
    rw [Real.log_pow] at b
    have l2 := Real.log_two_lt_d9
    push_cast at b
    rw [abs_of_nonneg a]; linarith only [b, l2]
  have l2 : |val (lnDD nf (x, fw 0)).2| ≤ 1 / 2 ^ 40 := by
    refine g4.trans ?_
    have n : (1 + 704 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 := by norm_num
    exact (div_le_div_of_nonneg_right (add_le_add le_rfl lx) (by positivity)).trans n
  have W := two52
  have s63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 :=
    lt_of_lt_of_le (word_pos fx x0).2 (by norm_num)
  have wW : ExecFloat.Binary.toNatBits (fw 0x4330000000000000) = 0x4330000000000000 :=
    bits_lt64 _ (by norm_num)
  have vW : wordVal 0x4330000000000000 = 2 ^ 52 := by
    have := val_eq_wordVal W.1 (by rw [wW]; norm_num)
    rw [wW, W.2] at this
    exact this.symm
  have vx : X = wordVal (ExecFloat.Binary.toNatBits x) := val_eq_wordVal fx s63
  have e : lgFastStir nf x =
      if ExecFloat.Binary.toNatBits x < 0x4330000000000000 then
        stirDD nf x (lnDD nf (x, fw 0)) else lgFastBig nf x (lnDD nf (x, fw 0)) := rfl
  rw [e]
  split_ifs with h
  · have small : X < 2 ^ 52 := by
      rw [vx, ← vW]; exact wordVal_lt h
    have lx' : |Real.log X| ≤ 37 := by
      have a := Real.log_nonneg (show 1 ≤ X by linarith only [hx])
      have b := Real.log_le_log x0 small.le
      rw [Real.log_pow] at b
      have l2 := Real.log_two_lt_d9
      push_cast at b
      rw [abs_of_nonneg a]; linarith only [b, l2]
    have l2' : |val (lnDD nf (x, fw 0)).2| ≤ 1 / 2 ^ 44 := by
      refine g4.trans ?_
      have n : (1 + 37 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 44 := by norm_num
      exact (div_le_div_of_nonneg_right (add_le_add le_rfl lx') (by positivity)).trans n
    obtain ⟨s1, s2, s3, -⟩ := stirDD_spec nf (y := x) (ly := lnDD nf (x, fw 0)) fx g1 g2 hx
      small l2' (ε := 1 / 2 ^ 78) (by
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))) g3
    rw [← hX, ← hL] at s3
    refine ⟨s1, s2, s3.trans ?_⟩
    have a : X / 2 ^ 90 + X * (1 / 2 ^ 78) ≤ X * (1 / 2 ^ 77) := by
      have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 78 ≤ 1 / 2 ^ 77 := by norm_num
      have c := mul_le_mul_of_nonneg_left n x0.le
      linarith only [c]
    rcases le_total 32 X with big | little
    · have LX : X ≤ L := by
        have := lgam_ge_self big
        rwa [eL] at this
      have n : (1 : ℝ) / 2 ^ 67 / 32 + 1 / 2 ^ 77 ≤ 1 / 2 ^ 66 := by norm_num
      have c := mul_le_mul_of_nonneg_left n x0.le
      have d : (1 : ℝ) / 2 ^ 67 ≤ X * (1 / 2 ^ 67 / 32) := by
        have m := mul_le_mul_of_nonneg_right big (show (0 : ℝ) ≤ 1 / 2 ^ 67 / 32 by positivity)
        refine le_trans (le_of_eq ?_) m
        ring
      have f := div_le_div_of_nonneg_right LX (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
      linarith only [a, c, d, f]
    · have n : (1 : ℝ) / 2 ^ 67 + 32 * (1 / 2 ^ 77) ≤ 1 / 2 ^ 66 := by norm_num
      have c := mul_le_mul_of_nonneg_right little (show (0 : ℝ) ≤ 1 / 2 ^ 77 by positivity)
      have f := div_le_div_of_nonneg_right L1 (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
      linarith only [a, c, n, f]
  · have large : 2 ^ 52 ≤ X := by
      rw [vx, ← vW]; exact wordVal_le (not_lt.1 h)
    exact big_spec nf fx large hx1 g1 g2 g3 l2

end Mathri.Lgamma
