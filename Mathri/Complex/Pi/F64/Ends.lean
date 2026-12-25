/-
The special arms of the binary64 `sinh(πw)` and `cosh(πw)`, the zeros of the factors, and
`e^|t|/2·(1 + d)` for `cosh t` and `sinh |t|`.
-/
module

public import Mathri.Complex.Pi.F64.Prog
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

section

variable (s c : Fn1D)

private theorem pair64 {P Q : Prop} [Decidable P] [Decidable Q] {b₁ b₂ : Bool}
    (h1 : b₁ = true ↔ P) (h2 : b₂ = true ↔ Q) (a a' b b' : Binary64) :
    ((if b₁ = true then a else a'), (if b₂ = true then b else b')) =
      ((if P then a else a'), (if Q then b else b')) :=
  congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

/-- The environment of the two factors. -/
private def envZ (x y a b : Binary64) : Env [.f64, .f64, .f64, .f64] :=
  .cons (t := .f64) a (.cons (t := .f64) b (env64 x y))

open Classical in
theorem sinhPiSpecial64_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (sinhPiSpecial64 s c) = (x, y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (sinhPiSpecial64 s c) =
      (if Zero64 (c.run y) then c.run y else x * c.run y,
        if Zero64 (s.run y) then s.run y else x * x * s.run y)) ∧
    (¬ Fin64 y → ev64 x y (sinhPiSpecial64 s c) =
      (if Zero64 x then x else if Fin64 x then y - y else x, y - y)) := by
  refine special_ev64 _ x y _ _ _ _ _ _ rfl rfl ?_ ?_
  · have h1 : _ ↔ Zero64 (c.run y) := isZero64E_iff (ρ := envZ x y (s.run y) (c.run y)) (v# 1)
    have h2 : _ ↔ Zero64 (s.run y) := isZero64E_iff (ρ := envZ x y (s.run y) (c.run y)) (v# 0)
    exact pair64 h1 h2 _ _ _ _
  · have h1 := isFin64E_iff (ρ := env364 x y) (v# 2)
    have h2 := isZero64E_iff (ρ := env364 x y) (v# 2)
    change (if (isZero64E (v# 2)).eval (env364 x y) = true then x else
      if (isFin64E (v# 2)).eval (env364 x y) = true then y - y else x,
      y - y) = _
    exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
theorem coshPiSpecial64_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (coshPiSpecial64 s c) =
      (x * x, if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (coshPiSpecial64 s c) =
      (if Zero64 (c.run y) then c.run y else x * x * c.run y,
        if Zero64 (s.run y) then s.run y else x * s.run y)) ∧
    (¬ Fin64 y → ev64 x y (coshPiSpecial64 s c) =
      (if Fin64 x then y - y else x * x, if Zero64 x then x else y - y)) := by
  refine special_ev64 _ x y _ _ _ _ _ _ rfl ?_ ?_ ?_
  · have h1 := isNeg64E_iff (ρ := env64 x y) (v# 1)
    change (x * x, if (isNeg64E (v# 1)).eval (env64 x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  · have h1 : _ ↔ Zero64 (c.run y) := isZero64E_iff (ρ := envZ x y (s.run y) (c.run y)) (v# 1)
    have h2 : _ ↔ Zero64 (s.run y) := isZero64E_iff (ρ := envZ x y (s.run y) (c.run y)) (v# 0)
    exact pair64 h1 h2 _ _ _ _
  · have h1 : _ ↔ Fin64 x := isFin64E_iff (ρ := env364 x y) (v# 2)
    have h2 : _ ↔ Zero64 x := isZero64E_iff (ρ := env364 x y) (v# 2)
    exact pair64 h1 h2 _ _ _ _

end

/-! ## Infinities and NaNs times the factors -/

private theorem mul_inf {G k : ℝ} {w : Binary64} (h : Rel w G k) (hk : k < 1) (h0 : G ≠ 0) :
    val w ≠ 0 ∧ inf64 * w = F64.infOf64 G ∧ ninf64 * w = F64.infOf64 (-G) := by
  obtain ⟨h1, h2⟩ := sign_rel hk h.2 h0
  obtain ⟨e1, e2⟩ := inf_mul h.1 h1
  rw [e1, e2]
  refine ⟨h1, infOf64_congr h2, infOf64_congr ?_⟩
  have h3 : val w < 0 ∨ 0 < val w := lt_or_gt_of_ne h1
  have h4 : G < 0 ∨ 0 < G := lt_or_gt_of_ne h0
  constructor <;> intro hh
  · rcases h4 with h4 | h4
    · linarith only [h2.2 h4, hh]
    · linarith only [h4]
  · rcases h3 with h3 | h3
    · linarith only [h2.1 h3, hh]
    · linarith only [h3]

open Classical in
/-- An infinity times a factor, which is kept where it is a zero. -/
theorem inf_part_z64 {G k : ℝ} {w : Binary64} (h : Rel w G k) (hk : k < 1) :
    InfPart64 (if Zero64 w then w else inf64 * w) G ∧
      InfPart64 (if Zero64 w then w else ninf64 * w) (-G) := by
  by_cases h0 : G = 0
  · subst h0
    have hz : Zero64 w := ⟨h.1, val_rel_zero h⟩
    rw [ite_eq_left hz, ite_eq_left hz, neg_zero]
    exact ⟨⟨fun h => absurd rfl h, fun _ => hz⟩, ⟨fun h => absurd rfl h, fun _ => hz⟩⟩
  · obtain ⟨h1, h2, h3⟩ := mul_inf h hk h0
    have hz : ¬ Zero64 w := fun hz => h1 hz.2
    rw [ite_eq_right hz, ite_eq_right hz]
    exact ⟨⟨fun _ => h2, fun h => absurd h h0⟩, ⟨fun _ => h3, fun h => absurd (neg_eq_zero.1 h) h0⟩⟩

open Classical in
/-- A NaN times a factor, which is kept where it is a zero. -/
theorem nan_part_z64 {G k : ℝ} {w a : Binary64} (h : Rel w G k) (hk : k < 1) (ha : NaN64 a) {P : Prop}
    (hP : P) : NaNPart64 (if Zero64 w then w else a * w) (P ∧ G = 0) := by
  constructor
  · rintro ⟨-, rfl⟩
    have hz : Zero64 w := ⟨h.1, val_rel_zero h⟩
    rw [ite_eq_left hz]; exact hz
  · intro h0
    have hG : G ≠ 0 := fun hG => h0 ⟨hP, hG⟩
    rw [ite_eq_right (fun hz : Zero64 w => (mul_inf h hk hG).1 hz.2)]
    exact nan_mul (.inl ha)

/-! ## The factors -/

/-- `sinpi v` has the sign of `sin πv` for every `v`, subnormal ones included. -/
theorem rel_sinpi_half {f : Binary64 → Binary64} (h : Mathri.Pi.SinPiSpec64 f none) {v : Binary64}
    (hv : Fin64 v) (h0 : val v ≠ 0) : Rel (f v) (Real.sin (Real.pi * val v)) (1 / 2) := by
  by_cases h1 : (2 : ℝ) ^ (-1023 : ℤ) ≤ |val v|
  · exact (rel_sinpi h hv (.inr h1)).mono (by norm_num [uu])
  have h2 := not_le.1 h1
  have h2' : |val v| < 1 / 2 := h2.trans_le (by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hr : round (val v) = 0 := by
    rw [round_eq_zero_iff]
    obtain ⟨a, b⟩ := abs_lt.1 h2'
    exact ⟨by linarith only [a], by linarith only [b]⟩
  have hi : ∀ n : ℤ, val v ≠ n := by
    intro n hn
    rw [hn, round_intCast] at hr
    exact h0 (by rw [hn, hr, Int.cast_zero])
  obtain ⟨f1, e1⟩ := h.1 v hv hi
  refine ⟨f1, ?_⟩
  rw [e1]
  have h3 := sin_pi_ge (val v)
  rw [hr, Int.cast_zero, sub_zero] at h3
  have h4 := F64.roundAt_err (Real.sin (Real.pi * val v))
  change _ ≤ uu * _ + 2 ^ (-1075 : ℤ) at h4
  have h5 := val_lower64 hv h0
  have h6 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right (show uu ≤ 1 / 100 by norm_num [uu])
    (abs_nonneg (Real.sin (Real.pi * val v)))
  have h8 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  refine h4.trans ?_
  rw [h8]
  linarith only [h3, h5, h7]

/-- The factor `sinpi v` at an integer. -/
theorem s_int64 {f : Binary64 → Binary64} (h : Mathri.Pi.SinPiSpec64 f none) {v : Binary64}
    (hv : Fin64 v) {n : ℤ} (hn : val v = n) :
    f (upF v) = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) := by
  have e : upF v = v := by
    obtain ⟨f1, v1⟩ := signF_abs hv
    unfold upF
    by_cases h0 : val v = 0
    · split_ifs
      · exact (pos_mul_zero cUp_spec.1 (by rw [cUp_spec.2]; positivity) (eq_zero64 hv h0)).2
      · rfl
    · refine ite_eq_right fun hc => ?_
      rw [F64.lt_iff f1 cTiny_spec.1, v1, cTiny_spec.2, hn] at hc
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : n ≠ 0 := fun h => h0 (by rw [hn, h, Int.cast_zero])
        exact_mod_cast Int.one_le_abs this
      have h2 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith only [hc, h1, h2]
  rw [e, sinpi_int h hv hn]

theorem c_half64 {f : Binary64 → Binary64} (h : Mathri.Pi.CosPiSpec64 f none) {v : Binary64}
    (hv : Fin64 v) {n : ℤ} (hn : val v = n + 1 / 2) : f v = zero64 := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (f v), h.2.1 v hv n hn]; rfl

theorem c_one64 {f : Binary64 → Binary64} (h : Mathri.Pi.CosPiSpec64 f none) {v : Binary64}
    (hv : Zero64 v) : Fin64 (f v) ∧ val (f v) = 1 := by
  have := h.1 v hv.1 (fun n h => by
    rw [hv.2] at h
    have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h]
    have h3 : 2 * n + 1 = 0 := by exact_mod_cast h2
    omega)
  rw [hv.2, mul_zero, Real.cos_zero] at this
  exact ⟨this.1, this.2.trans (F64.roundAt_of_onGrid F64.onGrid_one)⟩

theorem down_pos (v : Binary64) : Fin64 (downF v) ∧ 0 < val (downF v) := by
  unfold downF
  split_ifs
  · exact ⟨cDown_spec.1, by rw [cDown_spec.2]; positivity⟩
  · exact ⟨cOne_spec.1, by rw [cOne_spec.2]; positivity⟩

/-- The far arm keeps a zero. -/
theorem farF_zero {e : Fn1D} (he : Exp.ExpSpec64CR e.run) {u v z : Binary64} (hu : Fin64 u)
    (h : 222 ≤ |val (cutU u)|) (hz : z = zero64 ∨ z = nzero64) :
    farF e.run (cutU u) z (e.run c400 * chalf) = z ∧
      farF e.run (cutU u) z (e.run c400 * chalf * downF v) = z := by
  obtain ⟨f1, c1, -⟩ := cutU_spec hu
  have hB := (rel_B he f1 c1 h).1
  have hB0 := rel_pos hB (by norm_num [uu]) (Real.exp_pos _)
  have hA := rel_A he
  have hA0 := rel_pos hA (by norm_num [uu]) (Real.exp_pos _)
  have hd : |(0 : ℝ)| ≤ 2 ^ (-100 : ℤ) := by rw [abs_zero]; positivity
  constructor
  · obtain ⟨hH, -, h1, -⟩ := rel_Hk he (k := cOne) ⟨cOne_spec.1, cOne_spec.2⟩ (by norm_num) le_rfl hd
    have hH0 := rel_pos hH (by norm_num [uu]) (lt_of_lt_of_le (by positivity) h1)
    unfold farF
    rw [(pos_mul_zero hA.1 hA0 hz).2, (pos_mul_zero hB.1 hB0 hz).2, (pos_mul_zero hH.1 hH0 hz).2]
  · have key : ∃ q, (Fin64 (downF v) ∧ val (downF v) = q) ∧ 1 / 2 ^ 100 ≤ q ∧ q ≤ 1 := by
      unfold downF
      split_ifs
      · exact ⟨_, cDown_spec, le_rfl, by norm_num⟩
      · exact ⟨_, cOne_spec, by norm_num, le_rfl⟩
    obtain ⟨q, hk, q0, q1⟩ := key
    obtain ⟨-, hH, -, h1⟩ := rel_Hk he hk q0 q1 hd
    have hH0 := rel_pos hH (by norm_num [uu]) (lt_of_lt_of_le (by positivity) h1)
    unfold farF
    rw [(pos_mul_zero hA.1 hA0 hz).2, (pos_mul_zero hB.1 hB0 hz).2, (pos_mul_zero hH.1 hH0 hz).2]

/-! ## The arguments -/

theorem half_exp' {t : ℝ} (h : 500 ≤ |t|) :
    (∃ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) ∧ Real.cosh t = Real.exp |t| / 2 * (1 + d)) ∧
      ∃ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) ∧ Real.sinh |t| = Real.exp |t| / 2 * (1 + d) := by
  have h1 : Real.exp (-(2 * |t|)) ≤ 2 ^ (-100 : ℤ) := by
    rw [Real.exp_neg, show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (two_pow_le_exp 100 (by norm_num; linarith only [h]))
  have h2 : Real.exp (-|t|) = Real.exp |t| * Real.exp (-(2 * |t|)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨⟨Real.exp (-(2 * |t|)), by rwa [abs_of_pos (Real.exp_pos _)], ?_⟩,
    ⟨-Real.exp (-(2 * |t|)), by rwa [abs_neg, abs_of_pos (Real.exp_pos _)], ?_⟩⟩
  · rw [← Real.cosh_abs, Real.cosh_eq, h2]; ring
  · rw [Real.sinh_eq, h2]; ring

/-- `|u| ≤ 222` or not, for the cut `u`. -/
theorem cut_cases {u : Binary64} (hu : Fin64 u) :
    (¬ c222 < signF (cutU u) (cutU u) ∧ |val (cutU u)| ≤ 222 ∧ val (cutU u) = val u) ∨
      (c222 < signF (cutU u) (cutU u) ∧ 222 ≤ |val (cutU u)| ∧ 222 < |val u| ∧
        (val (cutU u) < 0 ↔ val u < 0)) := by
  obtain ⟨f1, -, c2⟩ := cutU_spec hu
  obtain ⟨g1, g2⟩ := signF_abs f1
  have hlt := F64.lt_iff c222_spec.1 g1
  rw [g2, c222_spec.2] at hlt
  by_cases h : 222 < |val (cutU u)|
  · right
    refine ⟨hlt.2 h, h.le, ?_⟩
    rcases c2 with h1 | ⟨-, h2, h3⟩
    · rw [h1] at h ⊢; exact ⟨h, Iff.rfl⟩
    · refine ⟨by linarith only [h2], fun h4 => ?_, fun h4 => ?_⟩
      · by_contra h5
        exact absurd h3 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h4.le (not_lt.1 h5)))
      · by_contra h5
        exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h5) h4.le))
  · left
    refine ⟨fun h1 => h (hlt.1 h1), not_lt.1 h, ?_⟩
    rcases c2 with h1 | ⟨h1, -⟩
    · exact h1
    · rw [h1] at h; norm_num at h

/-- At `a = ±0`, `p` and `l`. -/
theorem arg_zero64 {a : Binary64} (h : a = zero64 ∨ a = nzero64) :
    cutU a = a ∧ piH * a = a ∧ signF a a < c16th ∧ Fin64 (lowF a) ∧ val (lowF a) = 0 := by
  have e1 : cutU a = a := by rcases h with rfl | rfl <;> decide
  have e2 : signF a a < c16th := by rcases h with rfl | rfl <;> decide
  have e3 : piH * a = a := (pos_mul_zero piH_spec.1 (by rw [piH_spec.2]; norm_num) h).1
  have e4 : lowF a = zero64 ∨ lowF a = nzero64 := by
    rcases h with rfl | rfl <;> decide +kernel
  exact ⟨e1, e3, e2, zero_of_cases e4⟩

theorem sinhF_zero {sh ch : Binary64 → Binary64} (hs : Mathri.Sinh.SinhSpec64CR sh) {a : Binary64}
    (h : a = zero64 ∨ a = nzero64) : sinhF sh ch a = a := by
  obtain ⟨-, h2, h3, -⟩ := arg_zero64 h
  obtain ⟨f, v⟩ := zero_of_cases h
  unfold sinhF
  rw [ite_eq_left h3, h2]
  exact hs.2.2.2.2.2.2 _ f v

theorem coshF_zero {sh ch : Binary64 → Binary64} (hs : Mathri.Sinh.SinhSpec64CR sh)
    (hc : Mathri.Sinh.CoshSpec64CR ch) {a : Binary64} (h : a = zero64 ∨ a = nzero64) :
    Fin64 (coshF sh ch a) ∧ val (coshF sh ch a) = 1 := by
  obtain ⟨-, h2, -, f4, v4⟩ := arg_zero64 h
  obtain ⟨f, v⟩ := zero_of_cases h
  have g : Fin64 (ch a) ∧ val (ch a) = 1 := by
    have := hc.1 a f (by rw [v, Real.cosh_zero]; exact one_lt_pow₀ (by norm_num) (by norm_num))
    rw [v, Real.cosh_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
    exact this
  unfold coshF
  rw [h2, hs.2.2.2.2.2.2 _ f v]
  obtain ⟨m1, m2⟩ := mul_zero' f f4 v4
  have e : val (ch a) + val (a * lowF a) = 1 := by rw [g.2, m2, add_zero]
  have f5 : Fin64 (ch a + a * lowF a) := F64.add_fin g.1 m1 (by
    rw [e, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  exact ⟨f5, by rw [F64.add_val f5, e, F64.roundAt_of_onGrid F64.onGrid_one]⟩

end Mathri.Complex.Pi
