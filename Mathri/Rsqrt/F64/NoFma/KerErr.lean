/-
The error of the kernel without FMA (`NoFma/Ker.lean`) on `[1/2, 2]`: the bounds of `fast_err`, which the
two programs then use in the same way.
-/
module

public import Mathri.Rsqrt.F64.NoFma.Ker
public import Mathri.Rsqrt.Spec
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastReal
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding error from a bound of the value. -/
private theorem rnd {v w c : ℝ} (hv : v = Model.roundAt fmt w) (hw : |w| ≤ c) :
    |v - w| ≤ 1 / 2 ^ 53 * c + 1 / 2 ^ 202 := by
  have h := roundAt_err w
  rw [← hv, u_val] at h
  have hη : η ≤ 1 / 2 ^ 202 := by norm_num [η]
  linarith only [h, hη, hw]

/-- A rounding error, relative. -/
private theorem rnd' {v w : ℝ} (hv : v = Model.roundAt fmt w) :
    |v - w| ≤ 1 / 2 ^ 53 * |w| + 1 / 2 ^ 202 := rnd hv le_rfl

/-- `|x - 1| ≤ c·U` for the products of `1 + O(U)`. -/
private theorem near_mul {a b A B : ℝ} (ha : |a| ≤ A * U) (hb : |b| ≤ B * U) (hB : B ≤ 10) (hA : 0 ≤ A) :
    |(1 + a) * (1 + b) - 1| ≤ (A * (1001 / 1000) + B) * U := by
  have hU : (0 : ℝ) ≤ U := by norm_num [U]
  have h := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hA hU)
  rw [← abs_mul] at h
  have hBU : B * U ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_right hB hU).trans (by norm_num [U])
  have h2 := mul_le_mul_of_nonneg_left hBU (mul_nonneg hA hU)
  rw [show (1 + a) * (1 + b) - 1 = a + b + a * b by ring]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [ha, hb, h, h2]

/-- The relative errors of `s² - y` and `s·p - 1`. -/
private theorem rel_bounds {α β γ P : ℝ} (bα : |α| ≤ U) (bβ : |β| ≤ U) (bγ : |γ| ≤ U)
    (hP : P = (1 + α) * (1 + β) * (1 + γ)) :
    |(1 + α) * (1 + α) - 1| ≤ 201 / 100 * U ∧ |(α + α ^ 2 / 2) * (1 + β)| ≤ 2 * U ∧
      |(1 + α) * P - 1| ≤ 401 / 100 * U := by
  have hU0 : (0 : ℝ) ≤ U := by norm_num [U]
  have hU1 : U ≤ 1 / 100000 := by norm_num [U]
  have o : ∀ {δ : ℝ}, |δ| ≤ U → |δ| ≤ 1 * U := fun h => by rwa [one_mul]
  have n2 := near_mul (o bα) (o bα) (by norm_num) (by norm_num)
  have n3 := near_mul (o bα) (o bβ) (by norm_num) (by norm_num)
  have n4 := near_mul n3 (o bγ) (by norm_num) (by norm_num)
  rw [add_sub_cancel, ← hP] at n4
  have n5 := near_mul (o bα) n4 (by norm_num) (by norm_num)
  rw [add_sub_cancel] at n5
  refine ⟨n2.trans (by linarith only [hU0]), ?_, n5.trans (by linarith only [hU0])⟩
  have hβ' := abs_le.1 (bβ.trans hU1)
  rw [show (α + α ^ 2 / 2) * (1 + β) = 1 / 2 * (((1 + α) * (1 + α) - 1) * (1 + β)) by ring, abs_mul,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := mul_le_mul n2 (show |1 + β| ≤ 11 / 10 by
    rw [abs_le]; constructor <;> linarith only [hβ'.1, hβ'.2]) (abs_nonneg _) (by linarith only [hU0])
  linarith only [this, hU0]

/-- A product near one. -/
private theorem res_cond {w c : ℝ} (h : |w - 1| ≤ 401 / 100 * U) :
    |c * w - c| ≤ 1 / 2 ^ 49 * |c * w| := by
  have h' := abs_le.1 (h.trans (show 401 / 100 * U ≤ 1 / 2 ^ 49 * (1 / 2) by norm_num [U]))
  have hw : 1 / 2 ≤ w := by linarith only [h'.1]
  rw [show c * w - c = c * (w - 1) by ring, abs_mul, abs_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith only [hw] : 0 ≤ w)]
  rw [abs_le]
  constructor <;> linarith only [h'.1, h'.2, hw]

private theorem l484 {v : ℝ} (h : 1 / 4 ≤ v) : (2 : ℝ) ^ (-484 : ℤ) ≤ |v| := by
  rw [abs_of_nonneg (by linarith only [h])]
  exact (show (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 4 by norm_num).trans h

private theorem l500 {v : ℝ} (h : 1 / 4 ≤ v) (h' : v ≤ 4) : |v| ≤ (2 : ℝ) ^ (500 : ℤ) := by
  rw [abs_of_nonneg (by linarith only [h])]
  exact h'.trans (show (4 : ℝ) ≤ 2 ^ (500 : ℤ) by norm_num)

/-- `c·(1 + δ)` is in `[1/4, 4]` for `c` in `[1/2, 2]`. -/
private theorem quarter {c δ : ℝ} (h1 : 1 / 2 ≤ c) (h2 : c ≤ 2) (hδ : |δ| ≤ U) :
    1 / 4 ≤ c * (1 + δ) ∧ c * (1 + δ) ≤ 4 := by
  have h' := abs_le.1 (hδ.trans (show U ≤ 1 / 2 by norm_num [U]))
  constructor
  · have := mul_le_mul h1 (show 1 / 2 ≤ 1 + δ by linarith only [h'.1]) (by norm_num) (by linarith only [h1])
    linarith only [this]
  · have := mul_le_mul h2 (show 1 + δ ≤ 2 by linarith only [h'.2]) (by linarith only [h'.1]) (by norm_num)
    linarith only [this]

/-- **The two residuals**: `sg·(t/2)` and `dl`. -/
private theorem resids {y : Binary64} {α β γ X a P : ℝ} (fy : Fin64 y) (hX : val y = X)
    (h1 : 1 / 2 ≤ X) (h2 : X ≤ 2) (haX : a * a = X) (a1 : 1 / 2 ≤ a) (a2 : a ≤ 2)
    (bα : |α| ≤ U) (bβ : |β| ≤ U) (bγ : |γ| ≤ U) (fs : Fin64 (fS y)) (ft : Fin64 (fT y))
    (fp : Fin64 (fP y)) (hα : val (fS y) = a * (1 + α)) (hβ : val (fT y) = 1 / X * (1 + β))
    (hP : P = val (fP y) * a) (hPa : P = (1 + α) * (1 + β) * (1 + γ))
    (gs : OnGrid (val (fS y) * val (fS y) - X)) (p1 : 1 / 4 ≤ val (fP y)) (p2 : val (fP y) ≤ 4) :
    Fin64 (nSg y * (d64 wHalf * fT y)) ∧ Fin64 (nDl y) ∧
      |val (nSg y * (d64 wHalf * fT y)) - (α + α ^ 2 / 2) * (1 + β)| ≤ 21 / 10 * (U * U) ∧
      |val (nDl y) - ((1 + α) * P - 1)| ≤ 41 / 10 * (U * U) := by
  obtain ⟨b1, b2, b3⟩ := rel_bounds bα bβ bγ hPa
  have hX0 : 0 < X := by linarith only [h1]
  have hU1 : U ≤ 1 / 100000 := by norm_num [U]
  have hU0 : (0 : ℝ) ≤ U := by norm_num [U]
  obtain ⟨s1, s2⟩ := quarter a1 a2 bα
  rw [← hα] at s1 s2
  have r1 : 1 / 2 ≤ 1 / X := one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / X ≤ 2 := by rw [div_le_iff₀ hX0]; linarith only [h1]
  obtain ⟨t1, t2⟩ := quarter r1 r2 bβ
  rw [← hβ] at t1 t2
  -- `sg`, exact
  have hss : val (fS y) * val (fS y) = X * ((1 + α) * (1 + α)) := by rw [hα, ← haX]; ring
  obtain ⟨fsg, vsg⟩ := dkP_resid fs fs fy (l484 s1) (l500 s1 s2) (l484 s1) (l500 s1 s2) (by
    rw [hX, hss]; exact res_cond (b1.trans (by linarith only [hU0])))
  change Fin64 (nSg y) at fsg
  change val (nSg y) = _ at vsg
  rw [hX, roundAt_of_onGrid gs, hss] at vsg
  -- `t/2`, exact
  obtain ⟨fh, vh⟩ := wHalf_spec
  have fht : Fin64 (d64 wHalf * fT y) := mul_fin fh ft (by
    rw [vh]; refine le_2_1023 ?_; rw [abs_of_nonneg (by linarith only [t1])]; linarith only [t2])
  have vht : val (d64 wHalf * fT y) = 1 / 2 * (1 / X * (1 + β)) := by
    rw [mul_exact fht (by
      rw [vh]; refine half_onGrid (onGrid_val ft) ?_
      rw [abs_of_nonneg (by linarith only [t1])]
      exact (show (2 : ℝ) ^ (-1002 : ℤ) ≤ 1 / 4 by norm_num).trans t1), vh, hβ]
  -- `sg·(t/2)`
  have eg : val (nSg y) * val (d64 wHalf * fT y) = (α + α ^ 2 / 2) * (1 + β) := by
    rw [vsg, vht]; field_simp; ring
  have fg : Fin64 (nSg y * (d64 wHalf * fT y)) := mul_fin fsg fht (by
    rw [eg]; exact le_2_1023 (by linarith only [b2, hU1]))
  have vg := mul_val fg
  rw [eg] at vg
  -- `dl`
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hsp : val (fS y) * val (fP y) = (1 + α) * P := by rw [hα, hP]; ring
  obtain ⟨fd, vd⟩ := dkP_resid fs fp f1 (l484 s1) (l500 s1 s2) (l484 p1) (l500 p1 p2) (by
    rw [v1, hsp]; have := res_cond (c := 1) b3; rwa [one_mul] at this)
  change Fin64 (nDl y) at fd
  change val (nDl y) = _ at vd
  rw [v1, hsp] at vd
  exact ⟨fg, fd, (rnd vg b2).trans (by norm_num [U]), (rnd vd b3).trans (by norm_num [U])⟩

/-- **The last two operations.** -/
private theorem tl_err {y : Binary64} {a P : ℝ} (hP : P = val (fP y) * a) (ha0 : 0 < a) (a2 : a ≤ 2)
    (fp : Fin64 (fP y)) (p1 : 1 / 4 ≤ val (fP y)) (p2 : val (fP y) ≤ 4) {g d : Binary64} (fg : Fin64 g)
    (fd : Fin64 d) (gb : |val g| ≤ 1) (db : |val d| ≤ 1) :
    Fin64 (fP y * (g - d)) ∧ |val (g - d) - (val g - val d)| ≤ 1 / 2 ^ 53 * |val g - val d| + 1 / 2 ^ 200 ∧
      |val (fP y * (g - d)) * a - P * val (g - d)| ≤
        1 / 2 ^ 53 * |P * val (g - d)| + 1 / 2 ^ 200 := by
  have gd := abs_sub (val g) (val d)
  have fz : Fin64 (g - d) := sub_fin fg fd (le_2_1023 (by linarith only [gd, gb, db]))
  have hz := rnd' (sub_val fz)
  have zb : |val (g - d)| ≤ 3 := by
    have a := abs_le_of_sub hz
    have b := mul_le_mul_of_nonneg_left (gd.trans (add_le_add gb db)) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    norm_num at a b; linarith only [a, b, gd, gb, db]
  have pzb : |val (fP y) * val (g - d)| ≤ 4 * 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [p1] : 0 ≤ val (fP y))]
    exact mul_le_mul p2 zb (abs_nonneg _) (by norm_num)
  have fT' : Fin64 (fP y * (g - d)) := mul_fin fp fz (pzb.trans (by norm_num))
  have hT := rnd' (mul_val fT')
  refine ⟨fT', hz.trans (by norm_num), ?_⟩
  rw [hP, mul_right_comm, ← sub_mul, abs_mul, abs_mul _ a, abs_of_pos ha0]
  have := mul_le_mul_of_nonneg_right hT ha0.le
  norm_num at this ⊢
  linarith only [this, a2]

/-- **The error of the kernel without FMA.** -/
theorem nfma_err {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ≤ val y) (h2 : val y ≤ 2) :
    Fin64 (fP y) ∧ Fin64 (nTl y) ∧
      |val (fP y) + val (nTl y) - rsqrtR (val y)| ≤ 1 / 2 ^ 101 * rsqrtR (val y) ∧
      |val (nTl y)| ≤ 32 / 10 / 2 ^ 53 * rsqrtR (val y) ∧
      |val (fP y) - rsqrtR (val y)| ≤ 32 / 10 / 2 ^ 53 * rsqrtR (val y) := by
  obtain ⟨α, β, γ, bα, bβ, bγ, ⟨fs, ft, fp⟩, hα, hβ, hPa, gs, -, k1, k2, -, -⟩ := fP_spec fy
    ((show (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 by norm_num).trans h1)
    (h2.trans (show (2 : ℝ) ≤ 2 ^ (1000 : ℤ) by norm_num))
  obtain ⟨i1, i2⟩ := rsqrtR_unit h1 h2
  unfold rsqrtR at i1 i2 ⊢
  have hX0 : 0 < val y := by linarith only [h1]
  have haX := Real.mul_self_sqrt hX0.le
  have ha0 := Real.sqrt_pos.2 hX0
  have a1 : 1 / 2 ≤ Real.sqrt (val y) := by
    rw [Real.le_sqrt (by norm_num) hX0.le]; linarith only [h1]
  have a2 : Real.sqrt (val y) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [h2]
  generalize Real.sqrt (val y) = a at *
  have hy1 : 2 / 3 ≤ 1 / a := by rwa [one_div]
  have hy2 : 1 / a ≤ 3 / 2 := by rwa [one_div]
  have hya : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  obtain ⟨P, hP⟩ : ∃ P, P = val (fP y) * a := ⟨_, rfl⟩
  rw [← hP] at hPa
  -- the range of `p`, from its relative error
  have vP : val (fP y) = a⁻¹ * P := by rw [hP, mul_left_comm, hya, mul_one]
  have hPb := abs_le.1 ((rel_bounds (α := 0) (by rw [abs_zero]; norm_num [U]) bβ bγ
    (P := (1 + 0) * (1 + β) * (1 + γ)) rfl).2.2.trans (show 401 / 100 * U ≤ 1 / 1000 by norm_num [U]))
  have hαb := abs_le.1 (bα.trans (show U ≤ 1 / 1000 by norm_num [U]))
  have hP1 : 9 / 10 ≤ P ∧ P ≤ 11 / 10 := by
    rw [hPa, mul_assoc]
    rw [add_zero, one_mul, one_mul] at hPb
    generalize (1 + β) * (1 + γ) = r at *
    constructor
    · have := mul_le_mul (show 99 / 100 ≤ 1 + α by linarith only [hαb.1])
        (show 99 / 100 ≤ r by linarith only [hPb.1]) (by norm_num) (by linarith only [hαb.1])
      linarith only [this]
    · have := mul_le_mul (show 1 + α ≤ 101 / 100 by linarith only [hαb.2])
        (show r ≤ 101 / 100 by linarith only [hPb.2]) (by linarith only [hPb.1]) (by norm_num)
      linarith only [this]
  have p1 : 1 / 4 ≤ val (fP y) := by
    rw [vP]
    have := mul_le_mul i1 hP1.1 (by norm_num) (by linarith only [i1])
    linarith only [this]
  have p2 : val (fP y) ≤ 4 := by
    rw [vP]
    have := mul_le_mul i2 hP1.2 (by linarith only [hP1.1]) (by norm_num)
    linarith only [this]
  obtain ⟨fg, fd, hg, hd⟩ := resids fy rfl h1 h2 haX a1 a2 bα bβ bγ fs ft fp hα hβ hP hPa gs p1 p2
  obtain ⟨-, b2, b3⟩ := rel_bounds bα bβ bγ hPa
  have uu : 41 / 10 * (U * U) + 401 / 100 * U ≤ 1 := by norm_num [U]
  have u0 : 0 ≤ U * U ∧ 0 ≤ U := by constructor <;> norm_num [U]
  obtain ⟨fT', hz, hT⟩ := tl_err hP ha0 a2 fp p1 p2 fg fd
    (by have := abs_le_of_sub hg; linarith only [this, b2, uu, u0.1, u0.2])
    (by have := abs_le_of_sub hd; linarith only [this, b3, uu])
  obtain ⟨m1, m2, m3⟩ := resid_norm bα bβ bγ hPa hg hd hz hT
  have conv : ∀ {v c : ℝ}, |v * a| ≤ c → |v| ≤ c * a⁻¹ := fun {v c} h => by
    rw [abs_mul, abs_of_pos ha0] at h
    rwa [← div_eq_mul_inv, le_div_iff₀ ha0]
  rw [hP] at m1 m3
  exact ⟨fp, fT', conv (by rwa [sub_mul, add_mul, hya]), conv m2, conv (by rwa [sub_mul, hya])⟩

end Mathri.Rsqrt.F64
