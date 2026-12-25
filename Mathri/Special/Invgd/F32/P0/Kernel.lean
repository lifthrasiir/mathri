/-
The kernel of `invgdf` (`Mathri.Special.Invgd.igK`): within `2^-25` relatively of `arsinh(tan |x|)`, for every
binary32 `x` with `0 < |x| < π/2` (`igK_spec`).

`tan x` comes within `2^-35` relatively: the reduction is within `2^-70`, and no binary32 is nearer to a
zero or a pole of `tan` than about `2^-32`. A relative change `δ` of `t` changes `arsinh t` by a relative
`3δ` at most (`arsinh_rel`).
-/
module

public import Mathri.Special.Invgd.F32.P0.Fn
import Mathri.Special.Gd.F32.P0.Kernel
import Mathri.Tan.F32.P0.Err
import Mathri.Tan.F32.Inst
import Mathri.Tan.F32.Lower
import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Log2.F64.Inst
import Mathri.Special.Ndtr.F64.ExpDD
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.Invgd

open Mathri.F64 Mathri.Special.Gd Mathri.Tan Mathri.Sin FloatLib.Floats
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; simp
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope Real.sinh h Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff h.ne'] at e
  have hm : Real.cosh c ≤ Real.cosh y := by
    rw [Real.cosh_le_cosh, abs_of_pos hc.1, abs_of_pos h]; exact hc.2.le
  have := mul_le_mul_of_nonneg_right hm hy
  linarith only [this, e]

private theorem arsinh_up {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    Real.arsinh ((1 + δ) * T) ≤ (1 + δ) * Real.arsinh T := by
  have hy : 0 ≤ Real.arsinh T := Real.arsinh_nonneg_iff.2 hT
  set y := Real.arsinh T with hyd
  have hs : Real.sinh y = T := Real.sinh_arsinh T
  have h1 : (1 + δ) * Real.sinh y ≤ Real.sinh ((1 + δ) * y) := by
    rw [show (1 + δ) * y = y + δ * y by ring, Real.sinh_add]
    have hd : 0 ≤ δ * y := mul_nonneg hδ hy
    have a1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh (δ * y)) (Real.sinh_nonneg_iff.2 hy)
    have a2 := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 hd) (Real.cosh_pos y).le
    have a3 := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hy) hδ
    linarith only [a1, a2, a3]
  have h2 := Real.arsinh_le_arsinh.2 h1
  rwa [Real.arsinh_sinh, hs] at h2

/-- `arsinh` under a relative change. -/
private theorem arsinh_rel {t T δ : ℝ} (hT : 0 < T) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h : |t - T| ≤ δ * T) : |Real.arsinh t - Real.arsinh T| ≤ 3 * δ * Real.arsinh T := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hy : 0 ≤ Real.arsinh T := Real.arsinh_nonneg_iff.2 hT.le
  have hδT : δ * T ≤ 1 / 4 * T := mul_le_mul_of_nonneg_right hδ hT.le
  have ht : 0 ≤ t := by linarith only [h1, hδT, hT]
  have u1 := (Real.arsinh_le_arsinh.2 (show t ≤ (1 + δ) * T by linarith only [h2])).trans
    (arsinh_up hT.le hδ0)
  have hd2 : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ0 (by linarith only [hδ])
  have h3 : T ≤ (1 + 2 * δ) * t := by
    have a := mul_le_mul_of_nonneg_left (show (1 - δ) * T ≤ t by linarith only [h1])
      (show 0 ≤ 1 + 2 * δ by linarith only [hδ0])
    have b := mul_nonneg hd2 hT.le
    linarith only [a, b]
  have u2 := (Real.arsinh_le_arsinh.2 h3).trans (arsinh_up ht (by linarith only [hδ0]))
  have hy' : 0 ≤ Real.arsinh t := Real.arsinh_nonneg_iff.2 ht
  have u3 := mul_le_mul_of_nonneg_left u1 hδ0
  have u4 := mul_nonneg hδ0 hy
  have u5 := mul_le_mul_of_nonneg_right hδ u4
  rw [abs_le]
  constructor
  · linarith only [u2, u3, u4, u5]
  · linarith only [u1, u4]

/-- `a ≤ 2^-12`. -/
private theorem ig_tiny {a : ℝ} (h0 : 0 < a) (h : a ≤ 1 / 2 ^ 12) :
    |a - Real.arsinh (Real.tan a)| ≤ 1 / 2 ^ 25 * Real.arsinh (Real.tan a) := by
  have h1 : a ≤ 1 := h.trans (by norm_num)
  have h2 : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0.le h 2
  have p2 : 0 ≤ a ^ 2 := sq_nonneg a
  have p3 : 0 < a ^ 3 := by positivity
  have h3 : a ^ 3 ≤ a * (1 / 2 ^ 12) ^ 2 := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left h2 h0.le
  have h4 : a ^ 4 ≤ a ^ 3 * (1 / 2 ^ 12) := by
    rw [show a ^ 4 = a ^ 3 * a by ring]; exact mul_le_mul_of_nonneg_left h p3.le
  have h5 : a ^ 5 ≤ a ^ 3 * (1 / 2 ^ 12) ^ 2 := by
    rw [show a ^ 5 = a ^ 3 * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left h2 p3.le
  have hpi := Real.pi_gt_three
  have ht := Real.le_tan h0.le (by linarith only [h1, hpi])
  -- above
  have hc := Real.one_sub_sq_div_two_le_cos (x := a)
  have hs := (abs_le.1 (Real.sin_bound (x := a) (by rw [abs_of_pos h0]; exact h1))).2
  rw [abs_of_pos h0] at hs
  have hcp : 0 < Real.cos a := by norm_num at h2; linarith only [hc, h2]
  have hu : Real.tan a ≤ a + 9 / 20 * a ^ 3 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcp]
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ a + 9 / 20 * a ^ 3 by positivity)
    rw [show (a + 9 / 20 * a ^ 3) * (1 - a ^ 2 / 2) =
      a - 1 / 20 * a ^ 3 - 9 / 40 * a ^ 5 by ring] at this
    norm_num at h4 h5
    linarith only [this, hs, h4, h5, p3]
  have hT : 0 ≤ Real.tan a := h0.le.trans ht
  have hy0 : 0 ≤ Real.arsinh (Real.tan a) := Real.arsinh_nonneg_iff.2 hT
  have hya : Real.arsinh (Real.tan a) ≤ Real.tan a := by
    have := Real.self_le_sinh_iff.2 hy0; rwa [Real.sinh_arsinh] at this
  -- below
  have hb0 : 0 ≤ a - a ^ 3 / 5 := by norm_num at h3; linarith only [h3, h0]
  have hba : a - a ^ 3 / 5 ≤ a := by linarith only [p3]
  have hl := Mathri.Special.Gd.sinh_le_tiny hb0 (hba.trans h)
  have hl3 := pow_le_pow_left₀ hb0 hba 3
  have hlo := Real.arsinh_le_arsinh.2 (show Real.sinh (a - a ^ 3 / 5) ≤ Real.tan a by
    linarith only [hl, hl3, ht])
  rw [Real.arsinh_sinh] at hlo
  norm_num at h3 ⊢
  exact abs_le.2 ⟨by linarith only [hya, hu, hlo, h3, h0], by linarith only [hlo, h3, h0]⟩

/-- `tan x` within `2^-35`, and its size. -/
private theorem tanK_spec {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 12 ≤ |F32.val x|)
    (hhi : |F32.val x| ≤ 2) :
    Fin64 (tanK x) ∧ |val (tanK x) - Real.tan (F32.val x)| ≤
      1 / 2 ^ 35 * |Real.tan (F32.val x)| ∧ |Real.tan (F32.val x)| ≤ 2 ^ 32 := by
  have hlo' : 1 / 4096 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  have h20 : |F32.val x| < 2 ^ 20 := lt_of_le_of_lt hhi (by norm_num)
  obtain ⟨hS, hC, -⟩ := f32_sincos_lower (F32.onGrid_val hx) hlo h20
  obtain ⟨K, hi, hfin, hT, htT⟩ := tfRedM_spec .nearest hx hlo' h20
  have hp4 := Real.pi_le_four
  have hp0 := Real.pi_pos
  have hu0 : 0 ≤ u := by norm_num [u]
  have hδ0 : 0 ≤ 3 / 2 ^ 78 * |F32.val x| := by positivity
  have hδ : 3 / 2 ^ 78 * |F32.val x| ≤ 6 / 2 ^ 78 := by
    have := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ 3 / 2 ^ 78 by positivity)
    linarith only [this]
  have hη : 3 * (Real.pi / 128 * (3 / 2 ^ 78 * |F32.val x|)) + 1 / 2 ^ 189 ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul (show Real.pi / 128 ≤ 1 / 32 by linarith only [hp4]) hδ hδ0 (by norm_num)
    norm_num at this ⊢
    linarith only [this]
  have htT4 := htT.trans (add_le_add (mul_le_mul_of_nonneg_right
    (show 2 * u ≤ 4 * u by linarith only [hu0]) (abs_nonneg _)) le_rfl)
  obtain ⟨f, e⟩ := tfQGM_spec .nearest (KerImpl.plain.round .nearest) Mathri.Tan.F32.Inst.inst hi
    hfin hδ0 (hδ.trans (by norm_num)) hT htT4 hη (le_trans (by norm_num) hS)
    (le_trans (by norm_num) hC) (by norm_num at hC ⊢; linarith only [hC])
    (by norm_num at hS ⊢; linarith only [hS])
  have hs0 : 0 < |Real.sin (F32.val x)| := lt_of_lt_of_le (by positivity) hS
  have hc0 : 0 < |Real.cos (F32.val x)| := lt_of_lt_of_le (by positivity) hC
  have et : |Real.tan (F32.val x)| = |Real.sin (F32.val x)| / |Real.cos (F32.val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div]
  refine ⟨f, e.trans ?_, ?_⟩
  · set T := |Real.tan (F32.val x)|
    have hT0 : 0 < T := by rw [et]; positivity
    have h1 : (1 + T) / |Real.cos (F32.val x)| =
        T * (1 / |Real.sin (F32.val x)| + 1 / |Real.cos (F32.val x)|) := by
      rw [et]; field_simp
    have h2 := one_div_le_one_div_of_le (by positivity) hS
    have h3 := one_div_le_one_div_of_le (by positivity) hC
    rw [one_div_one_div] at h2 h3
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hT0.le
    rw [mul_div_assoc, h1]
    norm_num at h4 ⊢
    linarith only [h4, hT0]
  · rw [et, div_le_iff₀ hc0]
    have := Real.abs_sin_le_one (F32.val x)
    norm_num at hC ⊢; linarith only [this, hC]

/-- **The kernel of `invgdf`.** -/
theorem igK_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hd : |F32.val x| < Real.pi / 2) :
    Fin64 (igK x) ∧
      |val (igK x) - Real.arsinh (Real.tan (|F32.val x|))| ≤
        1 / 2 ^ 25 * Real.arsinh (Real.tan (|F32.val x|)) ∧
      0 ≤ Real.arsinh (Real.tan (|F32.val x|)) ∧ Real.arsinh (Real.tan (|F32.val x|)) ≤ 2 ^ 32 := by
  have ha0 := abs_pos.2 h0
  have hta := Real.le_tan ha0.le hd
  have hT0 : 0 < Real.tan (|F32.val x|) := ha0.trans_le hta
  have hy0 : 0 ≤ Real.arsinh (Real.tan (|F32.val x|)) := Real.arsinh_nonneg_iff.2 hT0.le
  have hya : Real.arsinh (Real.tan (|F32.val x|)) ≤ Real.tan (|F32.val x|) := by
    have := Real.self_le_sinh_iff.2 hy0; rwa [Real.sinh_arsinh] at this
  unfold igK
  rw [F32.ax_toNat, show (0x39800001#32).toNat = 0x39800001 from rfl]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800001
  · rw [ite_eq_left h1]
    obtain ⟨f, v⟩ := absK_spec hx
    have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
    rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hc
    have ha : |F32.val x| ≤ 1 / 2 ^ 12 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x39800000) with h | h
      · exact (hc.1 h).le
      · exact (hc.2.1 h).le
    have ht := ig_tiny ha0 ha
    refine ⟨f, by rw [v]; exact ht, hy0, ?_⟩
    have := (abs_le.1 ht).1
    norm_num at this ha ⊢; linarith only [this, ha, hy0]
  rw [ite_eq_right h1]
  have hc := F32.word_cmp32 hx (c := 0x39800001) (by norm_num)
  rw [show F32.wordAbs32 0x39800001 = 1 / 2 ^ 12 + 1 / 2 ^ 35 by unfold F32.wordAbs32; norm_num]
    at hc
  have h12 : 1 / 2 ^ 12 + 1 / 2 ^ 35 ≤ |F32.val x| := by
    rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x39800001 ∨
      0x39800001 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
    · exact (hc.2.1 h).ge
    · exact (hc.2.2 h).le
  have hp4 := Real.pi_le_four
  obtain ⟨tf, te, tb⟩ := tanK_spec hx (le_trans (by norm_num) h12) (by linarith only [hd, hp4])
  have hab : |Real.tan (F32.val x)| = Real.tan (|F32.val x|) := by
    rcases le_total 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h] at hT0 ⊢; exact abs_of_pos hT0
    · rw [abs_of_nonpos h, Real.tan_neg] at hT0 ⊢
      exact abs_of_neg (by linarith only [hT0])
  rw [hab] at te tb
  -- `|t|`
  obtain ⟨mf, mv, -⟩ := Mathri.Special.Ndtr.mag_spec tf
  rw [← Mathri.Special.Ndtr.ax_toNat] at mf mv
  change Fin64 (magK (tanK x)) at mf
  change val (magK (tanK x)) = _ at mv
  set t := magK (tanK x)
  have he : |val t - Real.tan (|F32.val x|)| ≤ 1 / 2 ^ 35 * Real.tan (|F32.val x|) := by
    rw [mv, ← hab]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [hab]; exact te
  set T := Real.tan (|F32.val x|)
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have t0 : 1 / 2 ^ 12 ≤ val t := by
    norm_num at e1 h12 ⊢; linarith only [e1, h12, hta]
  have t1 : val t < 2 ^ 128 := by norm_num at e2 tb ⊢; linarith only [e2, tb]
  obtain ⟨vf, v0, v1, ve⟩ := Mathri.Asinh.asinhArgM_spec .nearest mf t0 t1
  obtain ⟨lf, le'⟩ := Mathri.Asinh.lpM_spec .nearest Mathri.Log2.F64.Inst.inst
    Mathri.Log2.F64.Inst.pinst vf v0 v1
  refine ⟨lf, ?_, hy0, hya.trans tb⟩
  change |val (ashK t) - _| ≤ _ at le'
  have hr := arsinh_rel hT0 (by positivity) (by norm_num : (1 : ℝ) / 2 ^ 35 ≤ 1 / 4) he
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨v1, v2⟩ := abs_le.1 ve
  obtain ⟨l1, l2⟩ := abs_le.1 le'
  norm_num at r1 r2 v1 v2 l1 l2 ⊢
  exact abs_le.2 ⟨by linarith only [r1, r2, v1, v2, l1, l2, hy0],
    by linarith only [r1, r2, v1, v2, l1, l2, hy0]⟩

end Mathri.Special.Invgd
