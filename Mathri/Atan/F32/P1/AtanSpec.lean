/-
The kernel of `atanf_p1` (`Mathri.Atan.F32.P1.Fn`) is within 2 ulp of `arctan a` (`atanK_spec`):
up to `1` from the pieces of `atanLo`; above, `arctan a = π/2 - arctan (1/a)` on `q = RN(1/a)`, the
pieces of `atanHi` bounding `q`, and `arctan (1/a)` within `|1/a - q|/(1 + m²)` of `arctan q`
(`atan_lip`), `|1/a - q| ≤ eQ` (`inv_le`, `rb_sound`).
-/
module

public import Mathri.Atan.F32.P1.Spec

@[expose] public section

namespace Mathri.Atan.P1

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.F32.P1.Data Mathri.Atan.F32.P1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 val ulp wordOf fmt fmt_ieee big_le_posMax)
open Mathri.Sinh (hb)

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- `q = RN(1/a)` for `a > 1`: finite, in `[0, 1]`. -/
theorem q_ok {a : Binary32} (fa : Fin32 a) (h1 : 1 < val a) :
    Fin32 (d32 wOne32 / a) ∧ val (d32 wOne32 / a) = Model.roundAt fmt (val a)⁻¹ ∧
      0 ≤ val (d32 wOne32 / a) ∧ val (d32 wOne32 / a) ≤ 1 := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  have ha0 : 0 < val a := by linarith only [h1]
  have hy0 : 0 < (val a)⁻¹ := inv_pos.2 ha0
  have hy1 : (val a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
  have fq := div_fin32 f1 fa ha0.ne' (by
    rw [v1]; push_cast; rw [one_div, abs_of_pos hy0]
    exact hy1.trans (by norm_num))
  have vq : val (d32 wOne32 / a) = Model.roundAt fmt (val a)⁻¹ := by
    rw [div_val32 fa fq, v1]; push_cast; rw [one_div]
  refine ⟨fq, vq, ?_, ?_⟩
  · rw [vq]; exact rn_ge ⟨0, 0, by simp, by norm_num, by norm_num⟩ hy0.le
  · rw [vq]; exact rn_le ⟨1, 0, by simp, by norm_num, by norm_num⟩ hy1

/-- `arctan a` against the ideal sum on `q = RN(1/a)`, on a piece of `atanHi` holding `q`. -/
theorem atanHi_err {a : Binary32} (fa : Fin32 a) (h1 : 1 < val a) {p : Piece}
    (hp1 : (p.lo : ℝ) ≤ val (d32 wOne32 / a)) (hp2 : val (d32 wOne32 / a) ≤ p.hi) :
    |Real.arctan (val a) - ((qPI2h : ℝ) + qPI2l +
        (qMOne32 : ℝ) * (val (d32 wOne32 / a) * hb atA (val (d32 wOne32 / a) ^ 2)))| ≤
      (Kind.atanHi.A p : ℝ) := by
  obtain ⟨-, vq, hq0, hq1⟩ := q_ok fa h1
  set q := val (d32 wOne32 / a)
  set y := (val a)⁻¹
  have ha0 : 0 < val a := by linarith only [h1]
  have hy0 : 0 < y := inv_pos.2 ha0
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ h1.le
  have hA := at_approx hq0 hq1
  -- `|y - q| ≤ eQ`
  have hyq : |y - q| ≤ (eQ p : ℝ) := by
    have hM : |y| ≤ ((min 1 ((p.hi + 1 / 2 ^ 150) * (1 + 1 / 2 ^ 23)) : ℚ) : ℝ) := by
      rw [abs_of_pos hy0]; push_cast
      refine le_min hy1 ((inv_le hy0.le).trans ?_)
      rw [← vq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp2]) (by norm_num)
    have := rb_sound hM
    rw [← vq, abs_sub_comm] at this
    exact this
  -- the gap of `arctan` between `y` and `q`
  set m := ((max (p.lo - eQ p) 0 : ℚ) : ℝ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; exact_mod_cast le_max_right _ _
  have hmq : m ≤ q := by
    rw [hm]; push_cast
    have : (0 : ℝ) ≤ eQ p := (abs_nonneg _).trans hyq
    exact max_le (by linarith only [hp1, this]) hq0
  have hmy : m ≤ y := by
    rw [hm]; push_cast
    exact max_le (by linarith only [hp1, (abs_le.1 hyq).1]) hy0.le
  have hL := atan_lip hm0 hmy hmq
  have hL' : |Real.arctan y - Real.arctan q| ≤ (eQ p : ℝ) / (1 + m * m) := by
    refine hL.trans ?_
    rw [← sq]; exact div_le_div_of_nonneg_right hyq (by positivity)
  have hc := pi2_err
  have e : Real.arctan (val a) = Real.pi / 2 - Real.arctan y := by
    rw [Real.arctan_inv_of_pos ha0]; ring
  rw [e]
  have hqh : (q : ℝ) ≤ p.hi := hp2
  simp only [Kind.A, eT, qMOne32]
  have hm' : max ((p.lo : ℝ) - (eQ p : ℝ)) 0 = m := by rw [hm]; push_cast; rfl
  push_cast at hA hc ⊢
  rw [hm']
  rw [abs_le] at hA hc hL' ⊢
  constructor <;> linarith only [hA.1, hA.2, hc.1, hc.2, hL'.1, hL'.2, hqh]

theorem atanK_spec {x : Binary32} (hx : Fin32 x) (h12 : 1 / 2 ^ 12 ≤ |val x|) :
    Fin32 (atanK (axOf x)) ∧
      |val (atanK (axOf x)) - Real.arctan (|val x|)| ≤
        2 ^ (1 : ℤ) * ulp (Real.arctan (|val x|)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  cases hhi : hiOf (axOf x)
  · have h1 := hi_false hx hhi
    rw [← va] at h1 h12 ⊢
    have e : atanK (axOf x) = loSum .atanLo (aOf (axOf x)) := by
      simp only [atanK, hhi]; rfl
    rw [e]
    refine lo_core rfl rfl PcsC.atanLo_ok fa
      (by simp only [Kind.dom]; push_cast; linarith only [h12])
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) ?_
    intro p _ hp2
    rw [show Kind.atanLo.d = dAt from rfl, ev_at]
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by linarith only [h12]
    have ha := at_approx h0 h1
    simp only [Kind.kcd, cOne, cZero, qOne32, qZero32, Kind.A, eT]
    push_cast
    rw [zero_add, zero_add, one_mul]
    refine ha.trans ?_
    linarith only [hp2]
  · have h1 := hi_true hx hhi
    rw [← va] at h1 ⊢
    obtain ⟨fq, -, hq0, hq1⟩ := q_ok fa h1
    have e : atanK (axOf x) = loSum .atanHi (d32 wOne32 / aOf (axOf x)) := by
      simp only [atanK, hhi]; rfl
    rw [e]
    refine lo_core rfl rfl PcsC.atanHi_ok fq (by simp only [Kind.dom]; push_cast; exact hq0)
      (by simp only [Kind.dom]; push_cast; exact hq1) ?_
    intro p hp1 hp2
    rw [show Kind.atanHi.d = dAt from rfl, ev_at]
    exact atanHi_err fa h1 hp1 hp2

end Mathri.Atan.P1
