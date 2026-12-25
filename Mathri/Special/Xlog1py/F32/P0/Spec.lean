/-
A binary64 `log1p` within one ulp is what the program of `xlog1pyf` needs (`isLog`), so `xlog1pyf` is
faithful (`xlog1py_spec`).
-/
module

public import Mathri.Special.Xlog1py.Spec
public import Mathri.Special.F32.XLogSpec
public import Mathri.Log1p.Spec
import Mathri.Special.F64.UlpRel
import Mathri.F32.EFT
import Mathri.F32.Directed
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Xlog1py.F32

open Mathri.F32 Mathri.F32.XLog Mathri.Log1p FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem isLog {l : Binary64 → Binary64} (h : Log1pSpec64 l 0) : IsLog l lg (-1) := by
  intro y fy hy
  obtain ⟨fe, ve⟩ := F64.ext_spec fy
  obtain ⟨fl, hl⟩ := h.1 (F64.extF y) fe (by rw [ve]; exact hy)
  rw [ve, zpow_zero, one_mul] at hl
  refine ⟨fl, ?_, ?_⟩
  · -- `2^-24 ≤ 1 + y ≤ 2^129`
    have h1 : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 + val y := by
      rcases le_or_gt (-(1 / 2)) (val y) with h2 | h2
      · have : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 / 2 := by norm_num
        exact this.trans (by linarith only [h2])
      · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (-1)
          (by rw [abs_of_neg (by linarith only [h2])]; norm_num; linarith only [h2])
        rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hn
        have p : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
        have e : (2 : ℝ) ^ 24 * 2 ^ (-24 : ℤ) = 1 := by norm_num
        have e2 : 1 + val y = ((n + 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
          rw [hn, Int.cast_add, add_mul, show (((2 : ℤ) ^ 24 : ℤ) : ℝ) = 2 ^ 24 by norm_num, e]; ring
        have h3 : 0 < ((n + 2 ^ 24 : ℤ) : ℝ) := by
          by_contra hc
          have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) p.le
          rw [← e2] at this; linarith only [this, hy]
        have h4 : (1 : ℝ) ≤ ((n + 2 ^ 24 : ℤ) : ℝ) := by
          have : 0 < n + 2 ^ 24 := by exact_mod_cast h3
          exact_mod_cast this
        rw [e2]
        have := mul_le_mul_of_nonneg_right h4 p.le
        linarith only [this]
    have h2 : 1 + val y ≤ (2 : ℝ) ^ (129 : ℤ) := by
      have h3 : val y ≤ 2 ^ (128 : ℤ) := by
        refine (le_abs_self _).trans ((abs_val_le_max fy).trans ?_)
        rw [maxR, posMax_eq]; norm_num
      have h4 : (1 : ℝ) + 2 ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) := by norm_num
      linarith only [h3, h4]
    have l1 := Real.log_le_log (by positivity) h1
    have l2 := Real.log_le_log (by linarith only [hy]) h2
    rw [Real.log_zpow] at l1 l2
    push_cast at l1 l2
    have L := Real.log_two_lt_d9
    unfold lg
    rw [abs_le]; constructor <;> linarith only [l1, l2, L]
  · have := F64.ulp_le_add (lg (val y))
    have t : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 400 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    change |F64.val (l (F64.extF y)) - lg (val y)| ≤ F64.ulp (lg (val y)) at hl
    linarith only [hl, this, t, abs_nonneg (lg (val y))]

/-- **`xlog1pyf` is faithful**, around a binary64 `log1p` within one ulp. -/
theorem xlog1py_spec (sfx : String) {l : IR.Fn1D} (h : Log1pSpec64 l.run 0) (name : String) :
    Xlog1pySpec32 (xlFn "xlog1pyf" sfx 0xbf800000 0 l name).run 0 :=
  xlFn_spec _ _
    (by have := of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (isLog h) _

end Mathri.Special.Xlog1py.F32
