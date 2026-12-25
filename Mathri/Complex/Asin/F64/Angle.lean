/-
The calls of `asinh` and `atan2` that the binary64 inverse sines and cosines make, on values with a
relative and an absolute error (`Ab`), and the scale `1/π` of the `pi` functions: `arsinh` and the
angle do not increase either error, and every rounding adds a unit and half the least subnormal.
-/
module

public import Mathri.Complex.Asin.F64.Parts
public import Mathri.Complex.Asin.Scale
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Mathri.Real (atan2R)

/-- The absolute error after two roundings. -/
noncomputable def eta2 : ℝ := eta * (1 + 1 / 2 ^ 50) + eta

variable {X N w : Binary64} {r m e : ℝ} {n : ℕ}

theorem two_eta : (2 : ℝ) ^ (-1074 : ℤ) = 2 * eta := by
  unfold eta
  rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring

theorem eta_le : eta ≤ 1 / 2 ^ 100 := by
  unfold eta
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [show ((2 : ℝ) ^ (1075 : ℤ)) = 2 ^ 1075 from zpow_ofNat 2 1075]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- Less than the least subnormal away from 0 is 0. -/
theorem _root_.Mathri.Complex.Ab.zero (h : Ab n e w r) (he : e ≤ eta) (hr : r = 0) :
    val w = 0 := by
  by_contra h0
  have h1 := val_ge h.fin h0
  have h2 := h.err
  rw [hr, mul_zero, sub_zero, zero_add] at h2
  rw [two_eta] at h1
  linarith only [h1, h2, he, eta_pos]

theorem _root_.Mathri.Complex.Ab.asinh {f : Binary64 → Binary64} (hf : Asinh.AsinhSpec64CR f)
    (h : Ab n e w r) (hn : n ≤ 99) (he : 0 ≤ e) :
    Ab (n + 1) (e * (1 + 1 / 2 ^ 50) + eta) (f w) (Real.arsinh r) := by
  obtain ⟨a1, a2⟩ := nU_le (show n ≤ 1000 by omega)
  have hr := Real.arsinh_nonneg_iff.2 h.nn
  refine Ab.round (by omega) he hr ?_ (hf.1 w h.fin)
  refine (arsinh_ab h.nn a1 (a2.trans (by norm_num)) he h.err).trans ?_
  linarith only [hr]

/-- The scale `1/π`: two units more, and the absolute error does not grow. -/
theorem _root_.Mathri.Complex.Ab.scl (pi : Bool) (h : Ab n eta2 w r) (hn : n ≤ 90) :
    Ab (n + 2) (21 / 10 * eta) (sclF pi w) (scR pi r) := by
  have he := eta_pos
  have e2 : eta2 ≤ 21 / 10 * eta := by unfold eta2; linarith only [he]
  cases pi
  · exact h.mono (by omega) e2
  obtain ⟨⟨i1, i2⟩, i3, -⟩ := invpi_near
  change Ab (n + 2) (21 / 10 * eta) (w * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)
    (r * Real.pi⁻¹)
  have hr := h.nn
  have hq : Real.pi⁻¹ ≤ 1 / 3 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) Real.pi_gt_three.le
  generalize ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 = c at *
  generalize Real.pi⁻¹ = q at *
  rw [abs_of_nonneg i3] at i2
  push_cast at i2
  rw [one_mul] at i2
  have hU0 := U_pos
  have hU1 : U ≤ 1 / 2 ^ 52 := by unfold U; norm_num
  obtain ⟨n1, -⟩ := nU_le (show n ≤ 1000 by omega)
  have n2 : (n : ℝ) * U ≤ 1 / 2 ^ 45 := by
    have : (n : ℝ) ≤ 90 := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right this hU0.le).trans ?_
    linarith only [hU1]
  have e0 : 0 ≤ eta2 := by unfold eta2; positivity
  have c1 : |val c| ≤ 1 / 2 := by
    have h1 := abs_sub_abs_le_abs_sub (val c) q
    rw [abs_of_nonneg i3] at h1
    have h2 := mul_le_mul hU1 hq i3 (by norm_num)
    linarith only [h1, i2, h2, hq]
  have hz : |val w * val c - r * q| ≤ ((n + 1 : ℕ) * U + 1 / 2 ^ 80) * (r * q) + eta2 / 2 := by
    have e1 : val w * val c - r * q = (val w - r) * val c + r * (val c - q) := by ring
    have h1 := abs_sub_abs_le_abs_sub (val c) q
    rw [abs_of_nonneg i3] at h1
    have h2 : |val c| ≤ (1 + U) * q := by linarith only [h1, i2]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n1 hr)
    have h4 := mul_le_mul_of_nonneg_left c1 e0
    have h5 := mul_le_mul_of_nonneg_right h.err (abs_nonneg (val c))
    have h6 := mul_le_mul_of_nonneg_left i2 hr
    have h7 := mul_le_mul n2 hU1 hU0.le (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hr i3)
    have h9 := mul_nonneg hr i3
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    push_cast
    linarith only [h3, h4, h5, h6, h8, h9]
  have f := F64.mul_fin h.fin i1 (by
    rw [abs_mul]
    refine (mul_le_mul (val_lt h.fin).le c1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023, pow_succ (2 : ℝ) 1023]
    exact le_of_eq (by ring))
  refine (Ab.round (by omega) (by positivity) (mul_nonneg hr i3) hz ⟨f, F64.mul_val f⟩).mono
    le_rfl ?_
  unfold eta2
  linarith only [he]

theorem scl_zero (pi : Bool) (h : Fin64 w) (h0 : val w = 0) : abs64F (sclF pi w) = zero64 := by
  have key : Fin64 (sclF pi w) ∧ val (sclF pi w) = 0 := by
    cases pi
    · exact ⟨h, h0⟩
    · have f := F64.mul_fin h invpi_near.rel.1 (by rw [h0, zero_mul, abs_zero]; positivity)
      refine ⟨f, (F64.mul_val f).trans ?_⟩
      rw [h0, zero_mul]; exact F64.roundAt_of_onGrid F64.onGrid_zero
  obtain ⟨a1, a2⟩ := abs64F_spec key.1
  exact (abs64F_pz _).zero a1 (by rw [a2, key.2, abs_zero])

/-! ## The angles -/

/-- `RN(π)`. -/
theorem pi_near : Nr 1 2 (ExecFloat.Binary.ofNatBits 0x400921fb54442d18) Real.pi := by
  have h := F64.of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine ⟨⟨h.1, ?_⟩, Real.pi_pos.le, .inr ?_⟩
  · rw [h.2, abs_of_pos Real.pi_pos, abs_le]
    push_cast; unfold U
    constructor <;> linarith only [p1, p2]
  · rw [abs_of_pos Real.pi_pos]; constructor <;> linarith only [p1, p2]

/-- What `atan2` takes as `|Re √(1-z²)|`: the absolute error matters only beyond `|x| = 1`. -/
structure NOk (x : ℝ) (N : Binary64) (m e : ℝ) : Prop where
  ab : Ab 11 e N m
  pz : Pz N
  e0 : 0 ≤ e
  e1 : e ≤ eta
  far : e = 0 ∨ 1 ≤ |x|
  ge : m = 0 ∨ 2 * eta ≤ m
  nz : 0 < m ∨ x ≠ 0

theorem NOk.pos {x : ℝ} (h : NOk x N m e) (hm : m ≠ 0) : 0 < val N ∧ 0 < m := by
  have h1 := h.ge.resolve_left hm
  have he := eta_pos
  have h2 := (abs_le.1 h.ab.err).1
  have h3 : ((11 : ℕ) : ℝ) * U ≤ 1 / 4 := by unfold U; norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 h.ab.nn
  have h5 := h.e1
  generalize ((11 : ℕ) : ℝ) * U * m = t at *
  exact ⟨by linarith only [h1, h2, h4, h5, he], by linarith only [h1, he]⟩

/-- The error of the quotient `m/|x|`. -/
theorem NOk.quot {x : ℝ} (h : NOk x N m e) (hx : x ≠ 0) : ∃ g, 0 ≤ g ∧ g ≤ eta ∧
    abs (val N / |x| - m / |x|) ≤ (11 : ℕ) * U * (m / |x|) + g := by
  have hx' := abs_pos.2 hx
  refine ⟨e / |x|, div_nonneg h.e0 hx'.le, ?_, ?_⟩
  · rcases h.far with h' | h'
    · rw [h', zero_div]; exact eta_pos.le
    · exact (div_le_self h.e0 h').trans h.e1
  · rw [← sub_div, abs_div, abs_abs, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h.ab.err hx'.le

private theorem eta2_ge : eta * (1 + 1 / 2 ^ 50) + eta = eta2 := rfl

private theorem zero_ab (h : Fin64 w) (h0 : val w = 0) : Ab 12 eta2 w 0 :=
  ⟨h, le_rfl, by rw [h0, sub_self, abs_zero, mul_zero, zero_add]; unfold eta2
                 have := eta_pos; positivity⟩

private theorem eta2_nn : 0 ≤ eta2 := by unfold eta2; have := eta_pos; positivity

private theorem pz_neg {v : Binary64} (h : Pz v) :
    ¬ (decide (Atan2.a2w64.sgn ≤ ExecFloat.Binary.toNatBits v)) = true :=
  fun h' => absurd (of_decide_eq_true h') (not_le.2 h)

variable {f : Binary64 → Binary64 → Binary64}

/-- `atan2(x, N)`, `x ≥ 0`. -/
theorem atan_sin (hf : Atan2.Atan2Spec64CR f) (hX : Fin64 X) (zX : Pz X) (px : 0 ≤ val X)
    (h : NOk (val X) N m e) : Ab 12 eta2 (f X N) (atan2R (val X) m) := by
  obtain ⟨-, e1, e2, -, -⟩ := hf.2
  by_cases hx : val X = 0
  · have h1 := e1 X N hX hx (F64.not_nan_of_fin h.ab.fin)
    rw [hx, atan2R_zero_left h.ab.nn, h1.trans (ite_eq_right (pz_neg h.pz))]
    exact zero_ab hX hx
  have hx' : 0 < val X := lt_of_le_of_ne px (Ne.symm hx)
  by_cases hm : m = 0
  · have h1 := e2 X N hX hx h.ab.fin (h.ab.zero h.e1 hm)
    have e3 : atan2R (val X) m = Real.pi / 2 := by unfold atan2R; simp [hm, hx']
    rw [e3, h1.trans (congrArg ExecFloat.Binary.ofNatBits (ite_eq_right (pz_neg zX)))]
    exact pi2_near.ab.mono (by norm_num) eta2_nn
  obtain ⟨n0, m0⟩ := h.pos hm
  obtain ⟨g, g0, g1, g2⟩ := h.quot hx
  rw [abs_of_pos hx'] at g2
  have hr := hf.1 X N hX h.ab.fin hx n0.ne'
  rw [atan2R_acot hx' n0.le] at hr
  rw [atan2R_acot hx' m0.le]
  have t0 : 0 ≤ acot (m / val X) := by
    unfold acot; linarith only [Real.arctan_lt_pi_div_two (m / val X)]
  have k := acot_ab (div_nonneg m0.le hx'.le) (by have := U_pos; positivity)
    (by unfold U; norm_num) g0 g2
  refine (Ab.round (n := 11) (by norm_num) g0 t0 (k.trans ?_) hr).mono le_rfl ?_
  · have h1 : ((11 : ℕ) : ℝ) * U + 1 / 2 ^ 39 * ((11 : ℕ) * U) ≤ (11 : ℕ) * U + 1 / 2 ^ 80 := by
      unfold U; norm_num
    exact add_le_add (mul_le_mul_of_nonneg_right h1 t0) le_rfl
  · unfold eta2
    exact add_le_add (mul_le_mul_of_nonneg_right g1 (by norm_num)) le_rfl

/-- `atan2(N, x)`, `x` of either sign. -/
theorem atan_cos (hf : Atan2.Atan2Spec64CR f) (hX : Fin64 X) (h : NOk (val X) N m e) :
    Ab 12 eta2 (f N X) (atan2R m (val X)) := by
  obtain ⟨-, e1, e2, -, -⟩ := hf.2
  have sg := F64.val_word_sign X hX
  by_cases hm : m = 0
  · have hx : val X ≠ 0 := h.nz.resolve_left (by rw [hm]; exact lt_irrefl 0)
    have hN := h.ab.zero h.e1 hm
    have h1 := e1 N X h.ab.fin hN (F64.not_nan_of_fin hX)
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hw : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits X := by
        by_contra hc; exact absurd (sg.1 (not_le.1 hc)) (not_le.2 hx)
      have e3 : atan2R m (val X) = Real.pi := by
        unfold atan2R
        rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx, hm, ite_eq_left le_rfl, zero_div,
          Real.arctan_zero, zero_add]
      rw [e3, (h1.trans (ite_eq_left (decide_eq_true hw))).trans
        (congrArg ExecFloat.Binary.ofNatBits (ite_eq_right (pz_neg h.pz)))]
      exact pi_near.ab.mono (by norm_num) eta2_nn
    · have hw : ExecFloat.Binary.toNatBits X < 2 ^ 63 := by
        by_contra hc; exact absurd (sg.2.1 (not_lt.1 hc)) (not_le.2 hx)
      have e3 : atan2R m (val X) = 0 := by rw [hm]; exact atan2R_zero_left hx.le
      rw [e3, h1.trans (ite_eq_right (pz_neg hw))]
      exact zero_ab h.ab.fin hN
  obtain ⟨n0, m0⟩ := h.pos hm
  by_cases hx : val X = 0
  · have h1 := e2 N X h.ab.fin n0.ne' hX hx
    have e3 : atan2R m (val X) = Real.pi / 2 := by unfold atan2R; simp [hx, m0]
    rw [e3, h1.trans (congrArg ExecFloat.Binary.ofNatBits (ite_eq_right (pz_neg h.pz)))]
    exact pi2_near.ab.mono (by norm_num) eta2_nn
  obtain ⟨g, g0, g1, g2⟩ := h.quot hx
  have hr := hf.1 N X h.ab.fin hX n0.ne' hx
  have t0 := Real.arctan_nonneg.2 (div_nonneg m0.le (abs_nonneg (val X)))
  have k := arctan_ab (div_nonneg m0.le (abs_nonneg (val X)))
    (by have := U_pos; positivity : 0 ≤ ((11 : ℕ) : ℝ) * U) (by unfold U; norm_num) g0 g2
  have fine : g * (1 + 1 / 2 ^ 50) + eta ≤ eta2 := by
    unfold eta2
    exact add_le_add (mul_le_mul_of_nonneg_right g1 (by norm_num)) le_rfl
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · have key : ∀ {s : ℝ}, 0 < s →
        atan2R s (val X) = Real.pi - Real.arctan (s / |val X|) := fun {s} hs => by
      unfold atan2R
      rw [ite_eq_right (not_lt.2 hx'.le), ite_eq_left hx', ite_eq_left hs.le, abs_of_neg hx',
        div_neg, Real.arctan_neg]
      ring
    rw [key n0] at hr
    rw [key m0]
    have t1 := Real.arctan_lt_pi_div_two (m / |val X|)
    have hp := Real.pi_pos
    refine (Ab.round (n := 11) (by norm_num) g0 (by linarith only [t1, hp]) ?_ hr).mono le_rfl fine
    rw [show Real.pi - Real.arctan (val N / |val X|) - (Real.pi - Real.arctan (m / |val X|)) =
      -(Real.arctan (val N / |val X|) - Real.arctan (m / |val X|)) by ring, abs_neg]
    refine k.trans (add_le_add ?_ le_rfl)
    refine mul_le_mul (by norm_num) (by linarith only [t1]) t0 (by have := U_pos; positivity)
  · rw [atan2R_arctan hx'] at hr ⊢
    rw [abs_of_pos hx'] at k t0
    refine (Ab.round (n := 11) (by norm_num) g0 t0 (k.trans (add_le_add ?_ le_rfl)) hr).mono
      le_rfl fine
    exact mul_le_mul_of_nonneg_right (by norm_num) t0

/-- The zeros: `atan2(+0, N) = +0`, and `atan2(N, x) = +0` for `N = 0`, `x > 0`. -/
theorem atan_zero (hf : Atan2.Atan2Spec64CR f) (hX : Fin64 X) (h0 : val X = 0) (hN : Fin64 N)
    (zN : Pz N) : f X N = X :=
  (hf.2.2.1 X N hX h0 (F64.not_nan_of_fin hN)).trans (ite_eq_right (pz_neg zN))

theorem pz_of_pos (hX : Fin64 X) (h : 0 < val X) : Pz X := by
  unfold Pz
  by_contra hc
  exact absurd ((F64.val_word_sign X hX).2.1 (not_lt.1 hc)) (not_le.2 h)

end Mathri.Complex.Asin
