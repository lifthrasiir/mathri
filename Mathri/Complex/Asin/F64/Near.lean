/-
The accuracy of `Mathri.Complex.Asin.F64.Core`: `N` within `11U`, with half the least subnormal only
beyond `X = 1` (`nn_near`), `I` within `12U` and a whole one (`ii_near`), and so each part of the
results within `14U` and 1.05 times the least subnormal: at most 16 ulps, over `π` too.
-/
module

public import Mathri.Complex.Asin.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Mathri.Real (atan2R)
open Hypot (norm)

variable {h t : Fn2D} {a : Fn1D} {pi : Bool} {X Y : Binary64}

theorem two500_spec : Fin64 two500 ∧ val two500 = 2 ^ 500 := by
  have := F64.of_decodes (w := 0x5f30000000000000) (q := 2 ^ 500) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩

theorem midT_iff (hX : Fin64 X) (hY : Fin64 Y) :
    midT X Y = true ↔ val X < 2 ^ 500 ∧ val Y < 2 ^ 500 := by
  obtain ⟨b1, b2⟩ := two500_spec
  have l1 := F64.lt_iff hX b1
  have l2 := F64.lt_iff hY b1
  rw [b2] at l1 l2
  unfold midT
  by_cases h1 : X < two500
  · rw [ite_eq_left (decide_eq_true h1)]
    exact ⟨fun h => ⟨l1.1 h1, l2.1 (of_decide_eq_true h)⟩, fun h => decide_eq_true (l2.2 h.2)⟩
  · rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (l1.2 h.1) h1⟩

private theorem rt_ge {u y : ℝ} (hy : 0 ≤ y) : y ≤ rt u y ^ 2 ∧ |u| ≤ rt u y ^ 2 := by
  rw [rt_sq]
  have h1 := abs_le_norm' u y
  rw [abs_of_nonneg hy] at h1
  constructor <;> linarith only [h1, abs_nonneg u, norm_nonneg' u y]

private theorem asN_one : asN 1 0 = 0 := by
  have h := asN_sq 1 0
  rw [asS_zero (by norm_num)] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (h.trans (by norm_num))

/-- The bounds that keep `T` in range. -/
private theorem parts_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (bx : x ≤ 2 ^ 500) (bY : y ≤ 2 ^ 500) :
    asS x y ≤ 2 ^ 1000 ∧ asN x y ≤ 2 ^ 1000 := by
  have hr := norm_le_add x y
  have hr0 := norm_nonneg' x y
  have h1 := le_of_sq_le_sq (asS_far (x := x) hy).2 hr0
  have h0 := asS_nonneg x y
  have h2 : asN x y ≤ asS x y + 1 := by
    refine le_of_sq_le_sq ?_ (by linarith only [h0])
    rw [asN_sq]; nlinarith only [h0, sq_nonneg x]
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at hr
  have h3 : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 1000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h4 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1000 = p at *
  generalize (2 : ℝ) ^ 500 = q at *
  constructor <;> linarith only [h1, h2, hr, h3, h4, bx, bY]

/-- `N` and `S` below `2^500`. -/
theorem mid_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X)
    (py : 0 ≤ val Y) (bx : val X ≤ 2 ^ 500) (bY : val Y ≤ 2 ^ 500) :
    Ab 11 eta (midF h X Y).2 (asS (val X) (val Y)) ∧
      Ab 11 (if 1 < val X then eta else 0) (midF h X Y).1 (asN (val X) (val Y)) := by
  obtain ⟨hA, hC⟩ := roots_near hh hX hY px py bx bY
  obtain ⟨g1, g2⟩ := rt_ge (u := 1 - val X) py
  obtain ⟨g3, g4⟩ := rt_ge (u := 1 + val X) py
  have a0 := rt_nonneg (1 - val X) (val Y)
  have c0 := rt_nonneg (1 + val X) (val Y)
  rw [abs_of_nonneg (by linarith only [px])] at g4
  have he := eta_pos
  have z0 := F64.zero64_spec
  obtain ⟨o1, o2⟩ := F64.wOne64_spec
  have l0 := F64.lt_iff z0.1 hA.rel.1
  rw [z0.2] at l0
  have hc1 : 1 ≤ rt (1 + val X) (val Y) := by
    refine le_of_sq_le_sq ?_ c0
    rw [one_pow]; linarith only [g4, px]
  unfold midF
  change Ab 11 eta (if decide (zero64 < rtF h (abs64F (one64 - X)) Y) = true then
      pickF X (mF (rtF h (abs64F (one64 - X)) Y) (rtF h (one64 + X) Y) Y)
        (tF64 (rtF h (abs64F (one64 - X)) Y) (rtF h (one64 + X) Y) Y) else (zero64, zero64)).2 _ ∧
    Ab 11 _ (if decide (zero64 < rtF h (abs64F (one64 - X)) Y) = true then
      pickF X (mF (rtF h (abs64F (one64 - X)) Y) (rtF h (one64 + X) Y) Y)
        (tF64 (rtF h (abs64F (one64 - X)) Y) (rtF h (one64 + X) Y) Y) else (zero64, zero64)).1 _
  generalize rtF h (abs64F (one64 - X)) Y = A at *
  generalize rtF h (one64 + X) Y = C at *
  by_cases h0 : rt (1 - val X) (val Y) = 0
  · have hv : ¬ zero64 < A := fun h' => absurd (l0.1 h') (by rw [hA.zero h0]; exact lt_irrefl 0)
    rw [ite_eq_right (fun h' => hv (of_decide_eq_true h'))]
    rw [h0] at g1 g2
    have y0 : val Y = 0 := by linarith only [g1, py]
    have x1 : val X = 1 := by
      have : |1 - val X| = 0 := le_antisymm (by linarith only [g2]) (abs_nonneg _)
      linarith only [abs_eq_zero.1 this]
    rw [y0, x1, asN_one, asS_zero (by norm_num), ite_eq_right (lt_irrefl 1)]
    have z : ∀ e : ℝ, 0 ≤ e → Ab 11 e zero64 0 := fun e he => ⟨z0.1, le_rfl, by
      rw [z0.2, sub_zero, abs_zero, mul_zero, zero_add]; exact he⟩
    exact ⟨z _ he.le, z _ le_rfl⟩
  have ha : 0 < rt (1 - val X) (val Y) := lt_of_le_of_ne a0 (Ne.symm h0)
  have hc : 0 < rt (1 + val X) (val Y) := lt_of_lt_of_le one_pos hc1
  rw [ite_eq_left (decide_eq_true (l0.2 ((hA.pos_iff (by norm_num)).2 ha)))]
  obtain ⟨p1, p2⟩ := parts_rt px py ha hc
  obtain ⟨b1, b2⟩ := parts_le px py bx bY
  have hP : val Y ≤ rt (1 - val X) (val Y) * rt (1 + val X) (val Y) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg a0 c0)
    rw [mul_pow, sq]
    exact mul_le_mul g1 g3 py (sq_nonneg _)
  have M := mF_near hA hC ha hc1 hY py bY hP
  have l1 := F64.lt_iff o1 hX
  rw [o2] at l1
  unfold pickF
  by_cases hx : 1 < val X
  · have hd : decide (one64 < X) = true := decide_eq_true (l1.2 hx)
    rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hx]
    rw [ite_eq_left hx] at p1 p2
    have T := tF64_near hA hC h0 hc.ne' hY py (by rw [← p1]; exact b2)
    rw [p1, p2]
    exact ⟨M.ab.mono le_rfl he.le, T.mono (by norm_num) le_rfl⟩
  · have hd : ¬ decide (one64 < X) = true := fun h' => hx (l1.1 (of_decide_eq_true h'))
    rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hx]
    rw [ite_eq_right hx] at p1 p2
    have T := tF64_near hA hC h0 hc.ne' hY py (by rw [← p2]; exact b1)
    rw [p1, p2]
    exact ⟨T.mono (by norm_num) le_rfl, M.ab⟩

/-! ## Far out -/

private theorem huge_norm (px : 0 ≤ val X) (py : 0 ≤ val Y)
    (hb : ¬ (val X < 2 ^ 500 ∧ val Y < 2 ^ 500)) : 2 ^ 500 ≤ norm (val X) (val Y) := by
  have h1 := abs_le_norm (val X) (val Y)
  have h2 := abs_le_norm' (val X) (val Y)
  rw [abs_of_nonneg px] at h1
  rw [abs_of_nonneg py] at h2
  by_cases hx : val X < 2 ^ 500
  · exact (not_lt.1 fun h => hb ⟨hx, h⟩).trans h2
  · exact (not_lt.1 hx).trans h1

/-- There `|y|` is `N`. -/
private theorem huge_nn (hY : Fin64 Y) (px : 0 ≤ val X) (py : 0 ≤ val Y)
    (hb : ¬ (val X < 2 ^ 500 ∧ val Y < 2 ^ 500)) : Ab 11 0 Y (asN (val X) (val Y)) := by
  have hr := huge_norm px py hb
  have h64 : (2 : ℝ) ^ 100 ≤ 2 ^ 500 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hr' := h64.trans hr
  have h4 : (4 : ℝ) ≤ norm (val X) (val Y) := le_trans (by norm_num) hr'
  have f := asN_far (x := val X) py h4
  have g := le_asN (x := val X) py
  have q : 4 / norm (val X) (val Y) ≤ ((11 : ℕ) : ℝ) * U := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr').trans ?_
    unfold U; norm_num
  have n0 := asN_nonneg (val X) (val Y)
  refine ⟨hY, n0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left q py
  have h2 := mul_le_mul_of_nonneg_left g (show 0 ≤ ((11 : ℕ) : ℝ) * U by have := U_pos; positivity)
  have h3 : 0 ≤ ((11 : ℕ) : ℝ) * U := by have := U_pos; positivity
  generalize ((11 : ℕ) : ℝ) * U = c at *
  generalize 4 / norm (val X) (val Y) = k at *
  have h4 := mul_nonneg h3 n0
  rw [abs_le, add_zero]
  constructor <;> linarith only [f, g, h1, h2, h4]

private theorem huge_ii (hh : Hypot.HypotSpec64CR h.run) (ha : Asinh.AsinhSpec64CR a.run)
    (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X) (py : 0 ≤ val Y)
    (hb : ¬ (val X < 2 ^ 500 ∧ val Y < 2 ^ 500)) :
    Ab 6 0 (hugeF h a X Y) (Real.arsinh (asS (val X) (val Y))) := by
  have hr := huge_norm px py hb
  have h1 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have ok : ScOk false |val X| |val Y| := by
    change 1 ≤ |val X| ∨ 1 ≤ |val Y|
    rw [abs_of_nonneg px, abs_of_nonneg py]
    by_cases hx : val X < 2 ^ 500
    · exact .inr (h1.trans (not_lt.1 fun h => hb ⟨hx, h⟩))
    · exact .inl (h1.trans (not_lt.1 hx))
  have nz : ¬ (val X = 0 ∧ val Y = 0) := fun h' => hb (by
    rw [h'.1, h'.2]; exact ⟨by positivity, by positivity⟩)
  obtain ⟨r1, r2⟩ := cn_range hX hY ok nz
  obtain ⟨f1, f2⟩ := hF_near hh hX hY ok nz
  have hc := cR_pos false
  have cn := mul_nonneg hc.le (norm_nonneg' (val X) (val Y))
  have hN : Nr 2 964 (hF h X Y false) (cR false * norm (val X) (val Y)) := by
    refine ⟨⟨f1, f2.trans ?_⟩, cn, .inr ?_⟩
    · rw [abs_of_nonneg cn]
      exact mul_le_mul_of_nonneg_right (by unfold U; norm_num) cn
    · rw [abs_of_nonneg cn]
      exact ⟨(one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans r1, r2⟩
  have hS : Nr 2 964 (ExecFloat.Binary.sqrt (hF h X Y false))
      (√(cR false * norm (val X) (val Y))) :=
    ⟨sqrt_half hN (by norm_num), Real.sqrt_nonneg _, hN.rg.sqrt cn⟩
  have hd : Nr 0 30 (dF false) (dR false) := by
    obtain ⟨d1, d2⟩ := dF_spec false
    refine ⟨⟨d1, by rw [d2]; simp⟩, (dR_pos false).le, .inr ?_⟩
    rw [abs_of_pos (dR_pos false)]
    exact ⟨by unfold dR; norm_num, by unfold dR; norm_num⟩
  have hw := hS.mul hd (by norm_num) (by norm_num)
  have ew : √(cR false * norm (val X) (val Y)) * dR false = √(norm (val X) (val Y) / 2) := by
    have e : norm (val X) (val Y) / 2 = cR false * norm (val X) (val Y) * dR false ^ 2 := by
      linear_combination (-(norm (val X) (val Y)) / 2) * cd_eq false
    rw [e, Real.sqrt_mul cn, Real.sqrt_sq (dR_pos false).le]
  rw [ew] at hw
  have hi := asinh_near ha hw (by norm_num) (by norm_num)
  have h2 := hi.add hi (by norm_num) (by norm_num)
  have hs := arsinh_huge (x := val X) py hr
  rw [two_mul] at hs
  -- the value is at least 1
  have big : 1 ≤ Real.arsinh (asS (val X) (val Y)) := by
    have s2 : 2 ≤ asS (val X) (val Y) := by
      refine le_of_sq_le_sq ?_ (asS_nonneg _ _)
      have h3 := (asS_far (x := val X) py).1
      have h4 : (8 : ℝ) ≤ norm (val X) (val Y) := le_trans (by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hr
      nlinarith only [h3, h4]
    have h5 := (arsinh_far (t := asS (val X) (val Y)) (by linarith only [s2])).1
    have h6 := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 2 ≤ 2 * asS (val X) (val Y) by
      linarith only [s2])
    rw [Real.log_pow] at h6
    have h7 := Real.log_two_gt_d9
    push_cast at h6
    linarith only [h5, h6, h7]
  have e := h2.rel.2
  rw [abs_of_nonneg h2.nn] at e
  refine ⟨h2.rel.1, by linarith only [big], ?_⟩
  unfold hugeF
  generalize Real.arsinh (√(norm (val X) (val Y) / 2)) +
    Real.arsinh (√(norm (val X) (val Y) / 2)) = v at *
  generalize Real.arsinh (asS (val X) (val Y)) = s at *
  have tri := abs_sub_le (val (a.run (ExecFloat.Binary.sqrt (hF h X Y false) * dF false) +
    a.run (ExecFloat.Binary.sqrt (hF h X Y false) * dF false))) v s
  have vs := (abs_le.1 hs).2
  have hU : (1 : ℝ) / 2 ^ 90 ≤ U := by unfold U; norm_num
  have hU1 : U ≤ 1 / 2 ^ 50 := by unfold U; norm_num
  have k1 := mul_le_mul_of_nonneg_left vs (show 0 ≤ 5 * U by have := U_pos; positivity)
  have k2 := mul_le_mul_of_nonneg_left big U_pos.le
  have n1 : 2 * ((1 : ℝ) / 2 ^ 100) ≤ 1 / 2 ^ 90 := by norm_num
  have n2 : 5 * U * ((1 : ℝ) / 2 ^ 100) ≤ 1 / 2 ^ 100 := by
    refine mul_le_of_le_one_left (by positivity) ?_
    linarith only [hU1]
  push_cast at e ⊢
  rw [add_zero]
  refine tri.trans ((add_le_add e hs).trans ?_)
  linarith only [k1, k2, n1, n2, hU]

/-! ## Everywhere -/

theorem nn_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X)
    (py : 0 ≤ val Y) {x : ℝ} (hx : |x| = val X) :
    ∃ e, NOk x (nnF h X Y) (asN x (val Y)) e := by
  have he := eta_pos
  have key : ∃ e, 0 ≤ e ∧ e ≤ eta ∧ (e = 0 ∨ 1 ≤ |x|) ∧
      Ab 11 e (if midT X Y then (midF h X Y).1 else Y) (asN (val X) (val Y)) := by
    by_cases hc : midT X Y = true
    · rw [ite_eq_left hc]
      obtain ⟨b1, b2⟩ := (midT_iff hX hY).1 hc
      have := (mid_near hh hX hY px py b1.le b2.le).2
      by_cases h1 : 1 < val X
      · rw [ite_eq_left h1] at this
        exact ⟨eta, he.le, le_rfl, .inr (by rw [hx]; exact h1.le), this⟩
      · rw [ite_eq_right h1] at this
        exact ⟨0, le_rfl, he.le, .inl rfl, this⟩
    · rw [ite_eq_right hc]
      exact ⟨0, le_rfl, he.le, .inl rfl, huge_nn hY px py (fun h' => hc ((midT_iff hX hY).2 h'))⟩
  obtain ⟨e, e0, e1, far, hab⟩ := key
  rw [← hx, asN_abs] at hab
  refine ⟨e, hab.absF, abs64F_pz _, e0, e1, far, ?_, asN_pos_or x (val Y)⟩
  by_cases hy : val Y = 0
  · -- `N² = S² + 1 - x²` on the real axis: 0 beyond 1, else at least `2^-53`
    by_cases h1 : 1 ≤ |x|
    · left
      have h2 := (asS_far (x := |x|) (y := 0) le_rfl).2
      have n0 : norm |x| 0 ^ 2 = x ^ 2 := by rw [norm_sq, sq_abs]; ring
      have h3 := asN_mul_asS (x := |x|) (y := 0) le_rfl
      have h4 := (asS_far (x := |x|) (y := 0) le_rfl).1
      rw [n0] at h2 h4
      have h5 := asN_sq |x| 0
      rw [sq_abs] at h5
      rw [hy, ← asN_abs]
      rw [zero_div, zero_mul] at h3
      rcases mul_eq_zero.1 h3 with h6 | h6
      · exact h6
      · rw [h6] at h5
        have h7 : 1 ≤ x ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h1
        have : asN |x| 0 ^ 2 = 0 := le_antisymm (by rw [h5]; linarith only [h7]) (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · right
      have h1' := not_le.1 h1
      have h5 := asN_sq |x| 0
      rw [asS_zero (by rw [abs_abs]; exact h1'.le)] at h5
      have g := one_sub_ge hX (by rw [← hx]; exact h1'.ne)
      rw [← hx, abs_of_pos (by linarith only [h1'])] at g
      rw [hy, ← asN_abs]
      refine le_of_sq_le_sq ?_ (asN_nonneg _ _)
      rw [h5]
      have e3 := eta_le
      have g2 : (2 * eta) ^ 2 ≤ (2 * (1 / 2 ^ 100)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [e3]) 2
      have g3 : (2 * ((1 : ℝ) / 2 ^ 100)) ^ 2 ≤ 1 / 2 ^ 53 := by norm_num
      nlinarith only [g, g2, g3, abs_nonneg x, h1']
  · right
    have g := val_ge hY hy
    rw [abs_of_nonneg py, two_eta] at g
    exact g.trans (le_asN py)

theorem ii_near (hh : Hypot.HypotSpec64CR h.run) (ha : Asinh.AsinhSpec64CR a.run) (hX : Fin64 X)
    (hY : Fin64 Y) (px : 0 ≤ val X) (py : 0 ≤ val Y) :
    Ab 12 eta2 (iiF h a X Y) (Real.arsinh (asS (val X) (val Y))) ∧
      (asS (val X) (val Y) = 0 → val (iiF h a X Y) = 0) := by
  have he := eta_pos
  unfold iiF
  by_cases hc : midT X Y = true
  · rw [ite_eq_left hc]
    obtain ⟨b1, b2⟩ := (midT_iff hX hY).1 hc
    have S := (mid_near hh hX hY px py b1.le b2.le).1
    refine ⟨S.asinh ha (by norm_num) he.le, fun h0 => ?_⟩
    rw [(ha.1 _ S.fin).2, S.zero le_rfl h0, Real.arsinh_zero]
    exact F64.roundAt_of_onGrid F64.onGrid_zero
  · rw [ite_eq_right hc]
    have H := huge_ii hh ha hX hY px py (fun h' => hc ((midT_iff hX hY).2 h'))
    refine ⟨H.mono (by norm_num) (by unfold eta2; positivity), fun h0 => ?_⟩
    rw [h0, Real.arsinh_zero] at H
    exact H.zero he.le rfl

/-! ## The parts of the results -/

variable {x : Binary64}

theorem sin_near64 (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : Fin64 x) (hY : Fin64 Y) (py : 0 ≤ val Y) :
    Ab 14 (21 / 10 * eta) (sinF64 h t pi Y x) (scR pi (atan2R |val x| (asN (val x) (val Y)))) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  have px : 0 ≤ val (abs64F x) := by rw [x2]; exact abs_nonneg _
  obtain ⟨e, he⟩ := nn_near hh x1 hY px py (x := val (abs64F x)) (abs_of_nonneg px)
  have := atan_sin ht x1 (abs64F_pz x) px he
  rw [x2, asN_abs] at this
  exact (this.scl pi (by norm_num)).absF

theorem cos_near64 (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : Fin64 x) (hY : Fin64 Y) (py : 0 ≤ val Y) :
    Ab 14 (21 / 10 * eta) (cosF64 h t pi Y x) (scR pi (atan2R (asN (val x) (val Y)) (val x))) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨e, he⟩ := nn_near hh x1 hY (by rw [x2]; exact abs_nonneg _) py x2.symm
  exact ((atan_cos ht hx he).scl pi (by norm_num)).absF

theorem im_near64 (hh : Hypot.HypotSpec64CR h.run) (ha : Asinh.AsinhSpec64CR a.run)
    (hx : Fin64 x) (hY : Fin64 Y) (py : 0 ≤ val Y) :
    Ab 14 (21 / 10 * eta) (imF64 h a pi Y x) (scR pi (Real.arsinh (asS (val x) (val Y)))) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  have := (ii_near hh ha x1 hY (by rw [x2]; exact abs_nonneg _) py).1
  rw [x2, asS_abs] at this
  exact (this.scl pi (by norm_num)).absF

/-- `Im arcsin x = 0` on `[-1, 1]`. -/
theorem im_zero64 (hh : Hypot.HypotSpec64CR h.run) (ha : Asinh.AsinhSpec64CR a.run)
    (hx : Fin64 x) (hY : Fin64 Y) (h0 : val Y = 0) (h1 : |val x| ≤ 1) :
    imF64 h a pi Y x = zero64 := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨g1, g2⟩ := ii_near hh ha x1 hY (by rw [x2]; exact abs_nonneg _) h0.ge
  exact scl_zero pi g1.fin (g2 (by rw [h0, x2, asS_abs]; exact asS_zero h1))

/-- `Re arcsin(iy) = 0`. -/
theorem sin_zero64 (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : Fin64 x) (hY : Fin64 Y) (py : 0 ≤ val Y) (h0 : val x = 0) :
    sinF64 h t pi Y x = zero64 := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  have z : val (abs64F x) = 0 := by rw [x2, h0, abs_zero]
  obtain ⟨e, he⟩ := nn_near hh x1 hY z.ge py x2.symm
  unfold sinF64
  rw [atan_zero ht x1 z he.ab.fin he.pz]
  exact scl_zero pi x1 z

/-- `Re arccos x = 0` on `[1, ∞)`. -/
theorem cos_zero64 (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : Fin64 x) (hY : Fin64 Y) (h0 : val Y = 0) (h1 : 1 ≤ val x) :
    cosF64 h t pi Y x = zero64 := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨e, he⟩ := nn_near hh x1 hY (by rw [x2]; exact abs_nonneg _) h0.ge x2.symm
  have px : 0 < val x := lt_of_lt_of_le one_pos h1
  have hm : asN (val x) (val Y) = 0 := by
    have h2 := acR_eq (val x) 0
    rw [acR_zero h1, atan2R_arctan px] at h2
    have h3 := (Real.arctan_eq_zero_iff.1 h2.symm)
    rw [h0]
    exact (div_eq_zero_iff.1 h3).resolve_right px.ne'
  have hn := he.ab.zero he.e1 hm
  unfold cosF64
  rw [atan_zero ht he.ab.fin hn hx (pz_of_pos hx px)]
  exact scl_zero pi he.ab.fin hn

theorem asN_absy (x y : ℝ) : asN x |y| = asN x y := by
  rcases abs_choice y with h | h <;> rw [h]
  exact asN_neg x y

theorem asS_absy (x y : ℝ) : asS x |y| = asS x y := by
  rcases abs_choice y with h | h <;> rw [h]
  exact asS_neg x y

theorem sg64_neg_zero {y : Binary64} (hy : Fin64 y) (h : val y = 0) :
    sg64 y (-zero64) = -y := by
  rcases eq_zero64' hy h with rfl | rfl <;> decide

/-! ## The last step -/

theorem close16 {w : Binary64} {r : ℝ} (hw : Ab 14 (21 / 10 * eta) w r) : F64.Close64 w r 4 := by
  refine close64_of_rel (k := (14 : ℕ) * U) (j := 21 / 20) hw.fin (by have := U_pos; positivity)
    (by norm_num) ?_ (by unfold U; norm_num)
  rw [abs_of_nonneg hw.nn, two_eta]
  refine hw.err.trans (le_of_eq ?_)
  ring

/-- Both signs turned. -/
theorem close16_neg {w y : Binary64} {r : ℝ} (hw : Ab 14 (21 / 10 * eta) w r) :
    F64.Close64 (sg64 y (-w)) (if neg64 y then r else -r) 4 := by
  have h1 := close64_sg (y := -zero64) hw.fin (close16 hw)
  have e : neg64 (-zero64) = true := by decide
  unfold sg64 at h1
  rw [e, ite_eq_left rfl, ite_eq_left rfl] at h1
  have h2 := close64_sg (y := y) (F64.neg_fin hw.fin) h1
  rwa [neg_neg] at h2

end Mathri.Complex.Asin
