/-
The binary64 `exp10_p49` (`Mathri.Exp10.e10sFn`) against its promise: within `2^49` ulp.

On `|x| < 304` the fast path is within `1/16` of `10^x` relatively (`e2sFast64_exp10`), so within
`2^49` ulp (`Mathri.Exp10.e10P1Shell_spec` for the test on the word and the slow path `p0`).
-/
module

public import Mathri.Exp10.F64.P49.Fn
public import Mathri.Exp10.F64.P1.Spec
public import Mathri.Exp2.F64.P49.Spec
import Mathri.Exp10.F32.PnRed
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The fast path of `exp10_p49`**: within `2^49` ulp. -/
theorem e2sFast64_exp10 {x : Binary64} (hx : Fin64 x) (h : |val x| < 304) :
    Fin64 (e2sFast64 (d64 wSchAT) x) ∧
      |val (e2sFast64 (d64 wSchAT) x) - (10 : ℝ) ^ val x| ≤
        2 ^ (49 : ℤ) * ulp ((10 : ℝ) ^ val x) := by
  have ha : Fin64 (d64 wSchAT) ∧ val (d64 wSchAT) = 7480317065143153 / 34359738368 := by
    have h := of_decodes (w := wSchAT) (q := 7480317065143153 / 34359738368) (by decide +kernel)
    push_cast at h; exact h
  obtain ⟨hc1, hc2⟩ := lg2_lohi
  set c : ℝ := Real.log 2 / Real.log 10 with hcd
  have hc0 : 0 < c := by linarith only [hc1]
  have hXC : |val x * (7480317065143153 / 34359738368)| ≤ 66800000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7480317065143153 / 34359738368)]
    calc |val x| * (7480317065143153 / 34359738368)
        ≤ 304 * (7480317065143153 / 34359738368) :=
          mul_le_mul_of_nonneg_right h.le (by norm_num)
      _ ≤ 66800000 := by norm_num
  -- `A/2^16` against `1/c`
  have hinv : |7480317065143153 / 2251799813685248 - 1 / c| ≤ 2 / 100000 := by
    have h1 : 1 / (301030 / 1000000 : ℝ) ≤ 1 / c := one_div_le_one_div_of_le hc0 hc2
    have h2 : 1 / c ≤ 1 / (301029 / 1000000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hc1
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]
  have hlog : |val x * (7480317065143153 / 34359738368) / 65536 - val x / c| ≤ 7 / 1000 := by
    have e : val x * (7480317065143153 / 34359738368) / 65536 - val x / c =
        val x * (7480317065143153 / 2251799813685248 - 1 / c) := by
      field_simp; ring
    rw [e, abs_mul]
    have := mul_le_mul h.le hinv (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hpow : (10 : ℝ) ^ val x = (2 : ℝ) ^ (val x / c) := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl10 := log10_pos
    rw [Mathri.Real.two_rpow_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), hcd]
    congr 1
    field_simp
  obtain ⟨hf, hb⟩ := e2sFast64_ratio hx ha.1 ha.2 (by linarith only [h]) (by
      rw [abs_of_pos (by norm_num)]; norm_num) hXC (z := val x / c) (by
      rw [abs_le] at hlog ⊢; constructor <;> linarith only [hlog.1, hlog.2])
  refine ⟨hf, ?_⟩
  rw [hpow]
  refine hb.trans ?_
  have hT : 0 < (2 : ℝ) ^ (val x / c) := Real.rpow_pos_of_pos (by norm_num) _
  have hu := ulp_ge ((2 : ℝ) ^ (val x / c))
  rw [abs_of_pos hT] at hu
  have h1 : 1 / 16 * (2 : ℝ) ^ (val x / c) =
      2 ^ (49 : ℤ) * (2 ^ (-53 : ℤ) * (2 : ℝ) ^ (val x / c)) := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- **Within `2^49` ulp**, with no axiom, around a faithful `slow`. -/
theorem e10sFn_spec {slow : Mathri.IR.Fn1D} (hs : Exp10Spec64 slow.run 0) (name : String) :
    Exp10Spec64 (e10sFn slow wSchAT name).run 49 := by
  rw [show (e10sFn slow wSchAT name).run = e10sF slow.run (d64 wSchAT) from
    funext (e10sFn_run slow wSchAT name)]
  exact e10P1Shell_spec (fast := e2sFast64 (d64 wSchAT)) (slow := slow.run) (by norm_num)
    (fun x hx h => e2sFast64_exp10 hx h) hs

end Mathri.Exp10
