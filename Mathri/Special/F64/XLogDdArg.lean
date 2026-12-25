/-
**The far arguments of the faithful `x·g(y)`** (`lnY_spec`, `lnY1_spec`): `log y` and `log(1 + y)`
as pairs, by
`lnFar`, off the points where they are 0; and `tOf y ≈ y - 1`, exact near 1.
-/
module

public import Mathri.Special.F64.XLogDdLog
public import Mathri.Log2.F64.Dd.Data
public import Mathri.Log2.F64.Data
import Mathri.Log2.F64.Inst
import Mathri.Log2.F64.Dd.Cert
import Mathri.Rootn.F64.CR.AccMidErr
import Mathri.Log1p.F64.CR.FastArg
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Ovf
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (w1024 w1076 w2p52)

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `y - 1`, and `y` itself from 2 on. -/
def tOf (y : Binary64) : Binary64 := if decide (y < d64 0x4000000000000000)
    then y - d64 wOne64 else y

/-- `log y`; a subnormal `y` is scaled by `2^52`. -/
noncomputable def lnY (y : Binary64) : Binary64 × Binary64 :=
  if decide (y < d64 0x0010000000000000) then
    lnFar Log2.F64.Data.W Log2.F64.Dd.Data.Q (y * d64 w2p52) (d64 0) (d64 w1076)
  else lnFar Log2.F64.Data.W Log2.F64.Dd.Data.Q y (d64 0) (d64 w1024)

/-- `log(1 + y)`; `1 + y` is `y` from `2^100` on. -/
noncomputable def lnY1 (y : Binary64) : Binary64 × Binary64 :=
  if decide (y < d64 0x4630000000000000) then
    lnFar Log2.F64.Data.W Log2.F64.Dd.Data.Q (t2s (d64 wOne64) y).1 (t2s (d64 wOne64)
        y).2 (d64 w1024)
  else lnFar Log2.F64.Data.W Log2.F64.Dd.Data.Q y (d64 0) (d64 w1024)

/-! ## The values -/

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num)
    h

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
private theorem v1024 : val (d64 w1024) = 1024 := by
  have := (of_decodes (w := w1024) (q := 1024) (by decide +kernel)).2; exact_mod_cast this
private theorem v1076 : val (d64 w1076) = 1076 := by
  have := (of_decodes (w := w1076) (q := 1076) (by decide +kernel)).2; exact_mod_cast this
private theorem minN : Fin64 (d64 0x0010000000000000) ∧ val (d64 0x0010000000000000) = 2 ^ (-1022 :
    ℤ) := by
  have := of_decodes (w := 0x0010000000000000) (q := (2 ^ 1022)⁻¹) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg]; rfl

/-- `|log u| ≤ 750` in the range of binary64. -/
private theorem log_le {u : ℝ} (h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ u) (h2 : u ≤ 2 ^ (1025 : ℤ)) :
    |Real.log u| ≤ 750 := by
  have p : 0 < u := lt_of_lt_of_le (two_zpow_pos _) h1
  have k1 := Real.log_le_log (two_zpow_pos _) h1
  have k2 := Real.log_le_log p h2
  rw [Real.log_zpow] at k1 k2
  push_cast at k1 k2
  have := Real.log_two_lt_d9
  rw [abs_le]; constructor <;> linarith only [k1, k2, this]

/-- `|log u| ≥ 2^-31` off 1. -/
private theorem log_ge {u : ℝ} (hu : 0 < u) (h : 1 / 2 ^ 30 ≤ |u - 1|) : 1 / 2 ^ 31 ≤
    |Real.log u| := by
  rcases le_total u 1 with k | k
  · rw [abs_of_nonpos (by linarith only [k])] at h
    have := Real.log_le_sub_one_of_pos hu
    refine le_trans ?_ (neg_abs_le _ |> neg_le.1)
    have t : (1 : ℝ) / 2 ^ 31 ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [this, h, t]
  · rw [abs_of_nonneg (by linarith only [k])] at h
    have k1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 30)
    have k2 := Real.log_le_log (by norm_num) (by linarith only [h] : (1 : ℝ) + 1 / 2 ^ 30 ≤ u)
    refine le_trans ?_ ((k1.trans k2).trans (le_abs_self _))
    norm_num

private theorem ln2_logb (v : ℝ) : Real.log 2 * Real.logb 2 v = Real.log v := by
  rw [Real.logb, mul_div_cancel₀]; exact (Real.log_pos (by norm_num)).ne'

private theorem minN' : (2 : ℝ)⁻¹ ^ 1022 = 2 ^ (-1022 : ℤ) := by rw [inv_pow, zpow_neg]; rfl

/-- `lnFar` at `(y, 0)`, `y` normal. -/
private theorem far1 {y : Binary64} {G : ℝ} (fy : Fin64 y) (hy : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y)
    (hG : |Real.log (val y) - G| ≤ 1 / 2 ^ 99) (g1 : 1 / 2 ^ 31 ≤ |G|) (g2 : |G| ≤ 750) :
    let r := lnFar Log2.F64.Data.W Log2.F64.Dd.Data.Q y (d64 0) (d64 w1024)
    Pair61 r.1 r.2 G := by
  refine lnFar_spec Log2.F64.Inst.inst Log2.ddTab_ok Log2.ddQ_ok fy z0.1 (by rw [minN']; exact hy)
      ?_
    (.inl rfl) ?_ g1 g2
  · rw [z0.2, abs_zero]
    exact div_nonneg ((two_zpow_pos _).le.trans hy) (by positivity)
  · rwa [z0.2, v1024, add_zero, add_sub_cancel_right, ln2_logb]

private theorem val_hi {y : Binary64} (fy : Fin64 y) : val y ≤ 2 ^ (1024 : ℤ) := by
  refine ((le_abs_self _).trans (abs_val_le_max fy)).trans ?_
  rw [posMax_eq, show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le

private theorem val_lo {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) : (2 : ℝ) ^ (-1074 : ℤ) ≤
    val y := by
  obtain ⟨n, e, hn, -, he⟩ := onGrid_val fy
  have pe := two_zpow_pos e
  rw [hn] at hy ⊢
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left hy pe.le
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 n0 : 0 < n)
  have := mul_le_mul_of_nonneg_right n1 pe.le
  rw [one_mul] at this
  exact (zl he).trans this

theorem lnY_spec {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) (h : 1 / 2 ^ 30 ≤ |val y - 1|) :
    Pair61 (lnY y).1 (lnY y).2 (Real.log (val y)) := by
  have g1 := log_ge hy h
  have g2 := log_le (val_lo fy hy) ((val_hi fy).trans (zl (by norm_num)))
  unfold lnY
  by_cases k : y < d64 0x0010000000000000
  · have k' := (lt_iff fy minN.1).1 k
    rw [minN.2] at k'
    rw [ite_eq_left (decide_eq_true k)]
    have p52 : Fin64 (d64 w2p52) ∧ val (d64 w2p52) = 2 ^ (52 : ℤ) := by
      have := of_decodes (w := w2p52) (q := 2 ^ 52) (by decide +kernel)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    have f := mul_fin fy p52.1 (by
      rw [p52.2, abs_of_pos (mul_pos hy (two_zpow_pos _))]
      refine (mul_le_mul_of_nonneg_right k'.le (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num))
    have v : val (y * d64 w2p52) = val y * 2 ^ (52 : ℤ) := by
      rw [mul_exact f, p52.2]
      rw [p52.2]
      obtain ⟨n, e, hn, hn', he⟩ := onGrid_val fy
      exact ⟨n, e + 52, by rw [hn, mul_assoc, ← zpow_add₀ (by norm_num)], hn', by omega⟩
    refine lnFar_spec Log2.F64.Inst.inst Log2.ddTab_ok Log2.ddQ_ok f z0.1 ?_ ?_ (.inr rfl) ?_ g1 g2
    · rw [minN', v]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (val_lo fy hy) (two_zpow_pos _).le)
      rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num)
    · rw [z0.2, abs_zero, v]
      exact div_nonneg (mul_pos hy (two_zpow_pos _)).le (by positivity)
    · have e : Real.logb 2 (val y * 2 ^ (52 : ℤ)) = Real.logb 2 (val y) + 52 := by
        rw [Real.logb_mul hy.ne' (two_zpow_pos _).ne', show Real.logb 2 ((2 : ℝ) ^ (52 : ℤ)) = 52 by
          rw [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
          norm_num]
      rw [z0.2, v1076, v, add_zero, e,
        show Real.logb 2 (val y) + 52 + 1024 - 1076 = Real.logb 2 (val y) by ring, ln2_logb,
            sub_self,
        abs_zero]
      positivity
  · have k' := not_lt.1 (fun j => k ((lt_iff fy minN.1).2 j))
    rw [minN.2] at k'
    rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
    exact far1 fy k' (by rw [sub_self, abs_zero]; positivity) g1 g2

theorem lnY1_spec {y : Binary64} (fy : Fin64 y) (hy : -1 < val y) (h : 1 / 2 ^ 30 ≤ |val y|) :
    Pair61 (lnY1 y).1 (lnY1 y).2 (Real.log (1 + val y)) := by
  have o := wOne64_spec
  have o1 : Fin64 (d64 wOne64) := o.1
  have o2 : val (d64 wOne64) = 1 := o.2
  have lo := Mathri.Log1p.lp_ge_m1 fy hy
  have p53 : (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) := by norm_num
  have hs : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 + val y := by rw [← p53]; linarith only [lo]
  have hs0 : 0 < 1 + val y := lt_of_lt_of_le (two_zpow_pos _) hs
  have g1 := log_ge hs0 (by rwa [add_sub_cancel_left])
  have hi := val_hi fy
  have g2 := log_le ((zl (by norm_num)).trans hs) (by
    rw [show (1025 : ℤ) = 1 + 1024 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have : (1 : ℝ) ≤ 2 ^ (1024 : ℤ) := by
      rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]; exact zl (by norm_num)
    linarith only [hi, this])
  have c100 : Fin64 (d64 0x4630000000000000) ∧ val (d64 0x4630000000000000) = 2 ^ 100 := by
    have := of_decodes (w := 0x4630000000000000) (q := 2 ^ 100) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  unfold lnY1
  by_cases k : y < d64 0x4630000000000000
  · have k' := (lt_iff fy c100.1).1 k
    rw [c100.2] at k'
    rw [ite_eq_left (decide_eq_true k)]
    have m9 : (2 : ℝ) ^ 100 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have m1 : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
    obtain ⟨f1, f2, v1, v2⟩ := t2s_spec o1 fy (by rw [o2, abs_one]; exact m1.trans m9)
      (by rw [abs_le]; constructor <;> linarith only [k', hy, m9, m1])
    rw [o2] at v1 v2
    have hr := Mathri.Rootn.rn_rel (s := 1 + val y) (by
      rw [abs_of_pos hs0]; exact (zl (by norm_num)).trans hs)
    have g : OnGrid ((2 : ℝ) ^ (-53 : ℤ)) := by
      have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
      rwa [Int.cast_one, one_mul] at this
    have r1 := rn_ge g hs
    have r0 := lt_of_lt_of_le (two_zpow_pos _) r1
    rw [abs_of_pos r0, ← v1] at hr
    rw [← v1] at r1
    refine lnFar_spec Log2.F64.Inst.inst Log2.ddTab_ok Log2.ddQ_ok f1 f2 ?_ ?_ (.inl rfl) ?_ g1 g2
    · rw [minN']; exact (zl (by norm_num)).trans r1
    · rwa [abs_sub_comm, ← v2, add_sub_cancel_left] at hr
    · rw [v2, v1024, add_sub_cancel_right, ln2_logb, sub_self, abs_zero]; positivity
  · have k' := not_lt.1 (fun j => k ((lt_iff fy c100.1).2 j))
    rw [c100.2] at k'
    rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
    have y0 : 0 < val y := lt_of_lt_of_le (by positivity) k'
    refine far1 fy ?_ ?_ g1 g2
    · refine le_trans ?_ k'
      rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]; exact zl (by norm_num)
    · have a1 := Real.log_le_log y0 (by linarith only : val y ≤ 1 + val y)
      have a2 := Real.log_le_sub_one_of_pos (div_pos hs0 y0)
      rw [Real.log_div hs0.ne' y0.ne', add_div, div_self y0.ne'] at a2
      have a3 : 1 / val y ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) k'
      have a4 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 99 := by norm_num
      rw [abs_of_nonpos (by linarith only [a1])]
      linarith only [a2, a3, a4]

theorem tOf_spec {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) :
    Fin64 (tOf y) ∧ (|val (tOf y)| < 1 / 2 ^ 30 → val (tOf y) = val y - 1) ∧
      (1 / 2 ^ 30 ≤ |val (tOf y)| → 1 / 2 ^ 30 ≤ |val y - 1|) := by
  have o := wOne64_spec
  have o1 : Fin64 (d64 wOne64) := o.1
  have o2 : val (d64 wOne64) = 1 := o.2
  have t2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
    have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel); exact_mod_cast this
  have s30 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 := by norm_num
  unfold tOf
  by_cases k : y < d64 0x4000000000000000
  · have k' := (lt_iff fy t2.1).1 k
    rw [t2.2] at k'
    rw [ite_eq_left (decide_eq_true k)]
    obtain ⟨f, v, -⟩ := op_sub fy o1 (by
      rw [o2]
      have : (2 : ℝ) ≤ 2 ^ 1000 := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 1 ≤ 1000)
        rwa [pow_one] at this
      rw [abs_le]; constructor <;> linarith only [hy, k', this])
    rw [o2] at v
    rcases le_or_gt (1 / 2) (val y) with j | j
    · have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
      rw [sterbenz (onGrid_val fy) g1 (by linarith only [k']) (by linarith only [j])] at v
      rw [v]; exact ⟨f, fun _ => rfl, id⟩
    · have g : OnGrid (-(1 / 2) : ℝ) := by
        have := onGrid_of_int (-1) (-1) (by norm_num) (by norm_num)
        norm_num at this ⊢; exact this
      have r := rn_le g (by linarith only [j] : val y - 1 ≤ -(1 / 2))
      rw [← v] at r
      refine ⟨f, fun h => ?_, fun _ => ?_⟩
      · have := (abs_lt.1 h).1; linarith only [this, r, s30]
      · rw [abs_of_neg (by linarith only [j])]; linarith only [j, s30]
  · have k' := not_lt.1 (fun j => k ((lt_iff fy t2.1).2 j))
    rw [t2.2] at k'
    rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
    refine ⟨fy, fun h => ?_, fun _ => ?_⟩
    · have := (abs_lt.1 h).2; linarith only [this, k', s30]
    · rw [abs_of_pos (by linarith only [k'])]; linarith only [k', s30]

end Mathri.F64.XLog
