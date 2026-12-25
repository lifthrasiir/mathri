/-
**The binary64 `softmax2` is faithful** (`sm2Fn_spec`), with no axiom: the kernel on `m ≤ M`
(`ker_spec`) by its cases, `D = m - M` around `-750` and below, where the result is `1` or `+0`,
`D` above `-2^-70`, where `X = 0`, and the rest, each through `core_spec`.
-/
module

public import Mathri.Special.Softmax2.F64.P0.Fn
import Mathri.Special.Softmax2.F64.P0.X
public import Mathri.Special.Softmax2.F64.P0.Core
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Softmax2.F64

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `e^x/(e^x + e^y)` by the difference. -/
private theorem value_eq (x y : ℝ) : value x y = 1 / (1 + Real.exp (y - x)) ∧
    value x y = Real.exp (x - y) / (1 + Real.exp (x - y)) := by
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  unfold value
  constructor
  · rw [Real.exp_sub]; field_simp
  · rw [Real.exp_sub]; field_simp; ring

/-- The kernel on `m ≤ M`. -/
private theorem ker_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m) (h : val m ≤ val M)
    (sw : Bool) :
    let D := val m - val M
    Fin64 (ker E Q M m sw) ∧
      |val (ker E Q M m sw) - (if sw then Real.exp D / (1 + Real.exp D) else 1 / (1 + Real.exp D))| ≤
        ulp (if sw then Real.exp D / (1 + Real.exp D) else 1 / (1 + Real.exp D)) := by
  intro D
  have hD : D ≤ 0 := sub_nonpos.2 h
  obtain ⟨fq, vq⟩ := of_decodes (w := wQuarter) (q := 1 / 4) (by decide +kernel)
  obtain ⟨f7, v7⟩ := of_decodes (w := wm187) (q := -375 / 2) (by decide +kernel)
  obtain ⟨f8, v8⟩ := of_decodes (w := wm70) (q := -1 / 2 ^ 70) (by decide +kernel)
  push_cast at vq v7 v8
  have vq' : val (d64 wQuarter) = 1 / 4 := vq
  have v7' : val (d64 wm187) = -375 / 2 := v7
  have v8' : val (d64 wm70) = -1 / 2 ^ 70 := v8
  have L1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have L2 : Real.log 2 < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have L0 : 0 < Real.log 2 := by linarith only [L1]
  -- the quarters are exact but for the subnormals
  have quarter : ∀ x : Binary64, Fin64 x → Fin64 (x * d64 wQuarter) ∧
      |val (x * d64 wQuarter) - val x / 4| ≤ 1 / 2 ^ 1000 ∧ |val (x * d64 wQuarter)| ≤ 2 ^ (1022 : ℤ) := by
    intro x fx
    have b : |val x * val (d64 wQuarter)| ≤ 2 ^ (1022 : ℤ) := by
      rw [vq', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h1 : |val x| < 2 ^ (1024 : ℤ) := by
        rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 from zpow_natCast 2 1024]
        exact (Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx).trans_lt max_lt_two_1024
      have e : (2 : ℝ) ^ (1024 : ℤ) = 4 * 2 ^ (1022 : ℤ) := by
        rw [show (1024 : ℤ) = 2 + 1022 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [e] at h1
      generalize (2 : ℝ) ^ (1022 : ℤ) = B at *
      linarith only [h1]
    have le23 : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have f := mul_fin fx fq (b.trans le23)
    have g22 : OnGrid ((2 : ℝ) ^ (1022 : ℤ)) := by
      have := onGrid_of_int 1 1022 (by norm_num) (by norm_num)
      rwa [Int.cast_one, one_mul] at this
    refine ⟨f, ?_, ?_⟩
    · rw [mul_val f, vq', mul_one_div]
      have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
      by_cases hs : (2 : ℝ) ^ (-1010 : ℤ) ≤ |val x|
      · have e : val x / 4 = val x * 2 ^ (-2 : ℤ) := by norm_num; ring
        have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1010 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1010 : ℤ) * 2 ^ (-2 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        rw [e, roundAt_mul_two_zpow (-2) (n1.trans hs)
          (by rw [abs_mul, abs_of_pos (two_zpow_pos _)]
              exact n2.trans (mul_le_mul_of_nonneg_right hs (two_zpow_pos _).le)),
          roundAt_of_onGrid (onGrid_val fx), sub_self, abs_zero]
        exact t0.le
      · have r := round_nearest (by simpa using onGrid_int 0 (by norm_num) : OnGrid (0 : ℝ)) (val x / 4)
        rw [zero_sub, abs_neg] at r
        refine r.trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h2 := not_le.1 hs
        have h3 : (2 : ℝ) ^ (-1010 : ℤ) ≤ 1 / 2 ^ 1000 := by
          rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; rfl]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h4 := h2.le.trans h3
        have h5 := abs_nonneg (val x)
        linarith only [h4, h5]
    · obtain ⟨b1, b2⟩ := abs_le.1 b
      rw [mul_val f, abs_le]
      refine ⟨?_, rn_le g22 b2⟩
      have := rn_ge (onGrid_neg g22) b1
      exact this
  obtain ⟨q1, q2, q3⟩ := quarter m fm
  obtain ⟨q4, q5, q6⟩ := quarter M fM
  have t60 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨a1, a2⟩ := abs_le.1 (q2.trans t60)
  obtain ⟨a3, a4⟩ := abs_le.1 (q5.trans t60)
  have fg : Fin64 (m * d64 wQuarter - M * d64 wQuarter) := sub_fin q1 q4 (by
    have := abs_sub_le (val (m * d64 wQuarter)) 0 (val (M * d64 wQuarter))
    rw [sub_zero, zero_sub, abs_neg] at this
    have e : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [e]
    generalize (2 : ℝ) ^ (1022 : ℤ) = B at *
    linarith only [this, q3, q6])
  have vg := sub_val fg
  have g188 : OnGrid (-188) := by simpa using onGrid_int (-188) (by norm_num)
  have g187 : OnGrid (-187) := by simpa using onGrid_int (-187) (by norm_num)
  have hk : ker E Q M m sw = if decide (d64 wm187 < m * d64 wQuarter - M * d64 wQuarter) then
      core E Q (if decide ((diff M m).1 < d64 wm70) then xpart (diff M m).1 (diff M m).2
        else (d64 0, d64 0)).1 (if decide ((diff M m).1 < d64 wm70) then
          xpart (diff M m).1 (diff M m).2 else (d64 0, d64 0)).2 sw
      else if sw then d64 0 else d64 wOne64 := rfl
  rw [hk]
  by_cases hc : d64 wm187 < m * d64 wQuarter - M * d64 wQuarter
  · rw [ite_eq_left (decide_eq_true hc)]
    have hc' := (lt_iff f7 fg).1 hc
    rw [v7', vg] at hc'
    -- `D` is above `-753`
    have hD1 : -753 ≤ D := by
      by_contra hn
      have h3 := not_le.1 hn
      have := rn_le g188 (by
        have : D = val m - val M := rfl
        linarith only [a1, a2, a3, a4, h3, this] :
        val (m * d64 wQuarter) - val (M * d64 wQuarter) ≤ -188)
      linarith only [this, hc']
    obtain ⟨d1, d2, d3, d4⟩ := diff_spec fM fm h (by
      have : D = val m - val M := rfl
      linarith only [hD1, this])
    have e := rn_err (val m - val M)
    rw [← d3] at e
    change |val (diff M m).1 - D| ≤ |D| / 2 ^ 53 + 1 / 2 ^ 200 at e
    change val (diff M m).1 + val (diff M m).2 = D at d4
    rw [abs_of_nonpos hD] at e
    obtain ⟨e1, e2⟩ := abs_le.1 e
    have t200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 / 2 ^ 100 := by norm_num
    by_cases hz : (diff M m).1 < d64 wm70
    · rw [ite_eq_left (decide_eq_true hz)]
      have hz' := (lt_iff d1 f8).1 hz
      rw [v8'] at hz'
      have hl : |val (diff M m).2| ≤ -val (diff M m).1 / 2 ^ 52 := by
        have : val (diff M m).2 = -(val (diff M m).1 - D) := by linarith only [d4]
        rw [this, abs_neg]
        linarith only [e, e1, e2, hz', t200]
      obtain ⟨x1, x2, x3, x4, x5⟩ := xpart_spec d1 d2 (by linarith only [e1, hD1, t200])
        (by linarith only [hz']) hl
      rw [d4] at x5
      have hDL : -1087 ≤ D / Real.log 2 := by
        rw [le_div_iff₀ L0]; nlinarith only [hD1, L1]
      have hDL2 : D / Real.log 2 ≤ -(1 / 2 ^ 71) := by
        rw [div_le_iff₀ L0]
        nlinarith only [e2, e1, hz', t200, L2]
      obtain ⟨y1, y2⟩ := abs_le.1 x5
      have x4' : |val (xpart (diff M m).1 (diff M m).2).2| ≤ 700 / 2 ^ 52 :=
        x4.trans (by linarith only [e1, hD1, t200])
      obtain ⟨y3, y4⟩ := abs_le.1 x4'
      refine core_spec hE hQ x1 x2 (by linarith only [y1, y4, hDL]) ?_ x3 x4' hD
        (x5.trans (by norm_num)) sw
      -- the high part is not positive: the low part is far smaller
      by_contra hp
      have hp' := not_le.1 hp
      rw [abs_of_pos hp'] at x3
      obtain ⟨y5, y6⟩ := abs_le.1 x3
      linarith only [y2, y5, hp', hDL2]
    · rw [ite_eq_right (fun k => hz (of_decide_eq_true k))]
      have hz' := not_lt.1 (fun k => hz ((lt_iff d1 f8).2 k))
      rw [v8'] at hz'
      obtain ⟨z0, zv⟩ := zero64_spec
      have z0' : Fin64 (d64 0) := z0
      have zv' : val (d64 0) = 0 := zv
      refine core_spec hE hQ z0' z0' (by rw [zv']; norm_num) (by rw [zv']) (by rw [zv']; norm_num)
        (by rw [zv', abs_zero]; positivity) hD ?_ sw
      rw [zv', add_zero, zero_sub, abs_neg, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hD L0.le),
        ← neg_div, div_le_iff₀ L0]
      nlinarith only [e1, e2, hz', t200, L1]
  · rw [ite_eq_right (fun k => hc (of_decide_eq_true k))]
    have hc' := not_lt.1 (fun k => hc ((lt_iff f7 fg).2 k))
    rw [v7', vg] at hc'
    have hD1 : D ≤ -747 := by
      by_contra hn
      have h3 := not_le.1 hn
      have := rn_ge g187 (by
        have : D = val m - val M := rfl
        linarith only [a1, a2, a3, a4, h3, this] :
        -187 ≤ val (m * d64 wQuarter) - val (M * d64 wQuarter))
      linarith only [this, hc']
    have hE1 : Real.exp D ≤ 2 ^ (-1075 : ℤ) := by
      rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [div_le_iff₀ L0]; push_cast
      nlinarith only [hD1, L2]
    have p := Real.exp_pos D
    set v := Real.exp D
    have umin : ∀ x : ℝ, (2 : ℝ) ^ (-1075 : ℤ) ≤ ulp x := fun x => by
      obtain ⟨c, hc, hu, -, -⟩ := ulp_spec x
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have E0 : 0 < 1 + v := by linarith only [p]
    have hq : v / (1 + v) ≤ v := div_le_self p.le (by linarith only [p])
    have hq0 : 0 < v / (1 + v) := div_pos p E0
    cases sw
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨fo, vo⟩ := wOne64_spec
      refine ⟨fo, ?_⟩
      rw [vo]
      have e : 1 - 1 / (1 + v) = v / (1 + v) := by field_simp; ring
      rw [e, abs_of_pos hq0]
      exact (hq.trans hE1).trans (umin _)
    · simp only [ite_true]
      obtain ⟨z0, zv⟩ := zero64_spec
      have zv' : val (d64 0) = 0 := zv
      refine ⟨z0, ?_⟩
      rw [zv', zero_sub, abs_neg, abs_of_pos hq0]
      exact (hq.trans hE1).trans (umin _)

/-- **The binary64 `softmax2` is faithful.** -/
theorem sm2Fn_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) : Softmax2Spec64 (sm2Fn E Q name).run 0 := by
  have hr : (sm2Fn E Q name).run = sm2Shell (sm2Ker E Q) :=
    funext₂ fun x y => sm2Fn_run E Q name x y
  rw [hr]
  refine ⟨fun x y fx fy => ?_, sm2Shell_ends _⟩
  rw [sm2Shell_fin _ fx fy, zpow_zero, one_mul]
  unfold sm2Ker
  by_cases h : x < y
  · have h' := (lt_iff fx fy).1 h
    simp only [h, decide_true, ite_true]
    have := ker_spec hE hQ fy fx h'.le true
    simp only [ite_true] at this
    rw [(value_eq _ _).2]
    exact this
  · have h' := not_lt.1 (fun k => h ((lt_iff fx fy).2 k))
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have := ker_spec hE hQ fx fy h' false
    simp only [Bool.false_eq_true, ite_false] at this
    rw [(value_eq _ _).1]
    exact this

end Mathri.Special.Softmax2.F64
