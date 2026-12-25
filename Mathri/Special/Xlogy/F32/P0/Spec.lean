/-
A binary64 `log` within one ulp is what the program of `xlogyf` needs (`isLog`), so `xlogyf` is
faithful (`xlogy_spec`).
-/
module

public import Mathri.Special.Xlogy.Spec
public import Mathri.Special.F32.XLogSpec
public import Mathri.Log.Spec
import Mathri.Special.F64.UlpRel
import Mathri.F32.EFT
import Mathri.F32.Directed
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Xlogy.F32

open Mathri.F32 Mathri.F32.XLog Mathri.Log FloatLib.Floats

set_option exponentiation.threshold 2000

theorem isLog {l : Binary64 → Binary64} (h : LogSpec64 l 0) : IsLog l lg 0 := by
  intro y fy hy
  obtain ⟨fe, ve⟩ := F64.ext_spec fy
  obtain ⟨fl, hl⟩ := h.1 (F64.extF y) fe (by rw [ve]; exact hy)
  rw [ve, zpow_zero, one_mul] at hl
  refine ⟨fl, ?_, ?_⟩
  · -- `2^-149 ≤ y ≤ 2^128`
    have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ val y := by
      obtain ⟨n, e, hn, -, he⟩ := onGrid_val fy
      have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
      have hn0 : 0 < (n : ℝ) := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) p.le
        rw [hn] at hy; linarith only [this, hy]
      have hn1 : (1 : ℝ) ≤ n := by
        have : 0 < n := by exact_mod_cast hn0
        exact_mod_cast this
      rw [hn]
      refine (zpow_le_zpow_right₀ (by norm_num) he).trans ?_
      have := mul_le_mul_of_nonneg_right hn1 p.le
      linarith only [this]
    have h2 : val y ≤ (2 : ℝ) ^ (128 : ℤ) := by
      refine (le_abs_self _).trans ((abs_val_le_max fy).trans ?_)
      rw [maxR, posMax_eq]; norm_num
    have l1 := Real.log_le_log (by positivity) h1
    have l2 := Real.log_le_log hy h2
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

/-- **`xlogyf` is faithful**, around a binary64 `log` within one ulp. -/
theorem xlogy_spec (sfx : String) {l : IR.Fn1D} (h : LogSpec64 l.run 0) (name : String) :
    XlogySpec32 (xlFn "xlogyf" sfx 0 0x3f800000 l name).run 0 :=
  xlFn_spec _ _ (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (isLog h) _

end Mathri.Special.Xlogy.F32
