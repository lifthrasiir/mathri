/-
`fma(a, b, -RM(a·b))` is the error of the product in any mode, exactly, for factors of at least
`2^-400` (`twoProd400`; `Mathri.F64.twoProdM` asks for `2^-60`), the exact product of the FMA
variants of `erf` and `erfc`.
-/
module

public import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big1000' : (2 : ℝ) ^ (1000 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1000 : ℤ) * 2 ^ (23 : ℤ) by
    rw [← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le

set_option maxRecDepth 8000 in
/-- **TwoProd in any mode**: `fma(a, b, -RM(a·b))` is the error of the product, exactly, for a
product of at most `2^1000`, zero or with both factors at least `2^-400`. -/
theorem twoProd400 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ))
    (h0 : val a * val b = 0 ∨ (1 / 2 ^ 400 ≤ |val a| ∧ 1 / 2 ^ 400 ≤ |val b|)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      Fin64 (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) ∧
      val (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := by
  have hbig := big1000'
  have hP : (0 : ℝ) < 2 ^ (1000 : ℤ) := two_zpow_pos _
  have h1 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hab' := hab
  obtain ⟨hf, hv⟩ := mulM_spec m fa fb (by linarith only [hab', hbig, hP])
  set p := ExecFloat.Binary.mul a b m
  have hn := val_neg hf
  have herr := roundAtM_err m (val a * val b)
  rw [← hv] at herr
  have hR : |val p| ≤ 2 * 2 ^ (1000 : ℤ) + 1 := by
    have h3 := abs_sub_abs_le_abs_sub (val p) (val a * val b)
    have h4 : 2 * u * |val a * val b| + 2 * η ≤ 2 ^ (1000 : ℤ) + 1 := by
      have := η_le; rw [u_eq]; nlinarith [abs_nonneg (val a * val b)]
    linarith only [h3, h4, herr, hab']
  have hg : OnGrid (val a * val b + val (-p)) := by
    rw [hn, hv, ← sub_eq_add_neg]
    rcases h0 with h0 | ⟨ha, hb⟩
    · rw [h0, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    · have := mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) (Ea := -400) (Eb := -400)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact ha)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact hb) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
  obtain ⟨hff, hfv⟩ := fmaM_val m fa fb (neg_fin hf) (by
    rw [hn, ← sub_eq_add_neg]
    have := abs_sub (val a * val b) (val p)
    linarith only [hab', hR, this, hbig, h1])
  refine ⟨hf, hff, ?_⟩
  rw [hfv, roundAtM_of_onGrid m hg, hn]; ring

end Mathri.Erf
