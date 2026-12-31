/-
The relative errors of `icV_ok` and `kfV_ok` as numbers (`kI_le`, `kK_le`, …) and `F32.CondClose` for results so large or so small that no
error matters (`cond_big`, `cond_tiny`).
-/
module

public import Mathri.Special.BesselV.F32.PreSpec
public import Mathri.Special.BesselV.Gap
public import Mathri.Promise.Cond
public import Mathri.F64.Cvt
import Mathri.F32.Neg
import Mathri.Special.F32.RndCond
import Mathri.F32.Special
import Mathri.Pow.F32.ClampFns
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Sign
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselN.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The relative errors. -/
noncomputable def kI (a x : ℝ) : ℝ := gapE (aR a x) a * (1 + 1 / 2 ^ 17) + 2 * (aP a x + aS a x) / (7 * 10 ^ 8 - 3) + 42 / 10 ^ 11
noncomputable def kK (a x : ℝ) : ℝ := gapE (aR a x) a * (1 + 1 / 2 ^ 17) + (aH a x + aS a x) / (2 * 10 ^ 8 - 1) + 102 / 10 ^ 11

variable {a x : ℝ}

theorem aR_le : aR a x ≤ √(x ^ 2 + a ^ 2) + 1 / 2 := by
  have h0 := Real.sqrt_nonneg (x ^ 2 + a ^ 2)
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + a ^ 2)
  have h2 : a ≤ √(x ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))
  exact Real.sqrt_le_iff.2 ⟨by linarith only [h0], by linarith only [h1, h2]⟩

theorem aR_le' (a0 : 0 ≤ a) : aR a x ≤ √(x ^ 2 + (a + 1) ^ 2) := by unfold aR; exact Real.sqrt_le_sqrt (by linarith only [a0])

private theorem s_big (hx : 0 < x) {c : ℝ} (hc : 0 < c) (h : c ≤ aR a x) : aS a x ≤ 1 / c := by
  have s0 := aS_pos a hx
  rw [le_div_iff₀ hc]
  linarith only [aS_mul a hx, mul_le_mul_of_nonneg_left h s0.le, s0]

theorem kI_le (a0 : 0 ≤ a) (hx : 0 < x) (h : aR a x ≤ 158 / 100 * 2 ^ 23) : 0 ≤ kI a x ∧ kI a x ≤ 1 / 2 ^ 26 - 1 / 2 ^ 32 := by
  have hb := b_lt_aR a hx
  have s0 := aS_pos a hx
  have r0 := aR_pos a hx
  have p0 := aP_pos a0 hx
  have p1 := (aP_lt a hx).le
  rw [kI, gapE, ite_eq_left (h.trans (by norm_num))]
  refine ⟨by positivity, ?_⟩
  have s1 : aS a x ≤ 2 / 3 := by rw [aS, div_le_div_iff₀ (by linarith only [hb, a0]) (by norm_num)]; linarith only [hb, a0]
  rcases le_total (aR a x) 1000 with c | c
  · linarith only [c, hb, p1, s1]
  · have := s_big hx (by norm_num) c
    linarith only [h, hb, p1, this]

theorem kI_big (a0 : 0 ≤ a) (hx : 0 < x) (h : 157 / 100 * 2 ^ 23 ≤ aR a x) : 0 ≤ kI a x ∧ kI a x ≤ 1 / 2 ^ 26 + 1 / 2 ^ 29 * aR a x := by
  have hb := b_lt_aR a hx
  have s0 := aS_pos a hx
  have r0 := aR_pos a hx
  have p0 := aP_pos a0 hx
  have p1 := (aP_lt a hx).le
  have := s_big hx (by norm_num) h
  rw [kI, gapE]
  split_ifs
  · exact ⟨by positivity, by linarith only [h, hb, p1, this]⟩
  · exact ⟨by positivity, by linarith only [h, p1, this]⟩

theorem kK_le (a0 : 0 ≤ a) (a1 : a ≤ 2 ^ 23) (hx : 0 < x) (hd : 2 ≤ x ∨ 4 ≤ a) (h : aR a x ≤ 158 / 100 * 2 ^ 23) :
    0 ≤ kK a x ∧ kK a x ≤ 1 / 2 ^ 26 - 1 / 2 ^ 32 := by
  have hb := b_lt_aR a hx
  have s0 := aS_pos a hx
  have r0 := aR_pos a hx
  have p0 := aH_pos a0 hx
  have p1 := (aH_lt a hx).le
  have r2 : 2 ≤ aR a x := by
    rcases hd with hd | hd
    · exact hd.trans (x_le_aR a x)
    · linarith only [hd, hb]
  have s2 := s_big hx (by norm_num) r2
  have hs := aR_sq a x
  rw [kK, gapE, ite_eq_left (h.trans (by norm_num))]
  refine ⟨by positivity, ?_⟩
  rcases le_total (aR a x) 1000 with c | c
  · linarith only [c, hb, p1, s2]
  have s3 := s_big hx (by norm_num) c
  rcases le_total (a + 1 / 2) (2 * x) with d | d
  · have : aH a x ≤ 62 / 100 := by
      rw [aH, div_le_iff₀ (by linarith only [r2, hx])]
      have : 1118 / 1000 * (a + 1 / 2) ≤ aR a x + 0 := by
        rw [add_zero]
        refine Real.le_sqrt_of_sq_le ?_
        have := mul_self_le_mul_self (by linarith only [a0]) d
        linarith only [this, sq_nonneg (a + 1 / 2)]
      linarith only [this, d, a0]
    linarith only [h, a1, this, s3]
  · have : aR a x ≤ 112 / 100 * (a + 1 / 2) := by
      refine Real.sqrt_le_iff.2 ⟨by linarith only [a0], ?_⟩
      have := mul_self_le_mul_self (by linarith only [hx]) d
      linarith only [this, sq_nonneg (a + 1 / 2)]
    linarith only [this, a1, p1, s3]

theorem kK_big (a0 : 0 ≤ a) (hx : 0 < x) (h : 157 / 100 * 2 ^ 23 ≤ aR a x) : 0 ≤ kK a x ∧ kK a x ≤ 1 / 2 ^ 26 + 1 / 2 ^ 29 * aR a x := by
  have hb := b_lt_aR a hx
  have s0 := aS_pos a hx
  have r0 := aR_pos a hx
  have p0 := aH_pos a0 hx
  have p1 := (aH_lt a hx).le
  have := s_big hx (by norm_num) h
  rw [kK, gapE]
  split_ifs
  · exact ⟨by positivity, by linarith only [h, hb, p1, this]⟩
  · exact ⟨by positivity, by linarith only [h, p1, this]⟩

theorem kK_pos (a0 : 0 ≤ a) (hx : 0 < x) (hd : 2 ≤ x ∨ 4 ≤ a) : 0 ≤ kK a x ∧ kK a x ≤ 1 / 2 ^ 26 + 1 / 2 ^ 25 * √(x ^ 2 + a ^ 2) := by
  have r := aR_le (a := a) (x := x)
  have h2 : 2 ≤ √(x ^ 2 + a ^ 2) := by
    rcases hd with hd | hd
    · exact hd.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg a)))
    · exact le_trans (by linarith only [hd]) (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x)))
  rcases le_total (157 / 100 * 2 ^ 23) (aR a x) with h | h
  · obtain ⟨h0, h1⟩ := kK_big a0 hx h
    exact ⟨h0, by linarith only [h1, r, h2]⟩
  · have hb := b_lt_aR a hx
    have s0 := aS_pos a hx
    have r0 := aR_pos a hx
    have p0 := aH_pos a0 hx
    have p1 := (aH_lt a hx).le
    have s1 := s_big hx (by norm_num) ((by linarith only [hb, a0] : (1 / 2 : ℝ) ≤ aR a x))
    rw [kK, gapE, ite_eq_left (h.trans (by norm_num))]
    exact ⟨by positivity, by linarith only [h, hb, p1, s1, h2]⟩

/-! ## The ends of the range -/

private theorem nn (x : Binary32) : - -x = x := by
  apply ExecFloat.Binary.toModel_inj.1
  rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg, Model.neg_neg]

/-- The sign. -/
theorem cond_neg {y : Binary32} {v D : ℝ} (h : F32.CondClose y v D 0) : F32.CondClose (-y) (-v) D 0 := by
  have u : F32.ulp (-v) = F32.ulp v := (Model.ulpAt_mono _ (abs_neg v).le).antisymm (Model.ulpAt_mono _ (abs_neg v).ge)
  unfold F32.CondClose at h ⊢
  rw [u]
  rcases h with ⟨f, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact .inl ⟨F32.neg_fin f, by rw [F32.val_neg f, show -F32.val y - -v = -(F32.val y - v) by ring, abs_neg]; exact e⟩
  · exact .inr (.inr ⟨by decide +kernel, by rw [neg_neg]; exact e⟩)
  · exact .inr (.inl ⟨by decide +kernel, e⟩)

theorem cond_big {y : Binary64} {v D : ℝ} (fy : Fin64 y) (D0 : 0 ≤ D)
    (h : (2 ^ 130 ≤ val y ∧ 2 ^ 130 ≤ v) ∨ (val y ≤ -2 ^ 130 ∧ v ≤ -2 ^ 130)) : F32.CondClose (rndF y) v D 0 := by
  have u : 0 ≤ (2 : ℝ) ^ (0 : ℤ) * (F32.ulp v + 2 ^ (-24 : ℤ) * D) :=
    mul_nonneg (by positivity) (add_nonneg ((mul_nonneg (by positivity) (abs_nonneg v)).trans (F32.ulp_ge v)) (mul_nonneg (by positivity) D0))
  have b : (340282356779733661637539395458142568448 : ℝ) ≤ 2 ^ 130 := by norm_num
  have b' : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 130 := by norm_num
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr (.inl ⟨rnd_inf fy (b.trans h1), by linarith only [u, b', h2]⟩)
  · refine .inr (.inr ⟨?_, by linarith only [u, b', h2]⟩)
    have t := rnd_inf (a := -y) (neg_fin fy) (by rw [val_neg fy]; linarith only [b, h1])
    rw [Mathri.F32.rndF_neg fy] at t
    rw [← nn (rndF y), t]; decide +kernel

theorem cond_tiny {y : Binary64} {v D : ℝ} (fy : Fin64 y) (D0 : 0 ≤ D) (h1 : |val y| ≤ 1 / 2 ^ 200) (h2 : |v| ≤ 1 / 2 ^ 200) :
    F32.CondClose (rndF y) v D 0 := by
  obtain ⟨f, e⟩ := rnd_spec fy (h1.trans (by norm_num))
  have u : (1 : ℝ) / 2 ^ 149 ≤ F32.ulp v := by
    obtain ⟨c, h, e, -⟩ := F32.ulp_spec v
    rw [e]
    exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  refine .of_ulp f ?_ D0
  rw [e, zpow_zero, one_mul]
  have r := F32.round_nearest (F32.onGrid_roundAt 0) (val y)
  rw [show Model.roundAt F32.fmt 0 = 0 from F32.roundAt_of_onGrid F32.onGrid_zero, zero_sub, abs_neg] at r
  have t := abs_add_three (Model.roundAt F32.fmt (val y) - val y) (val y) (-v)
  rw [abs_neg, show Model.roundAt F32.fmt (val y) - val y + val y + -v = Model.roundAt F32.fmt (val y) - v by ring] at t
  have : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 51 * (1 / 2 ^ 149) := by rw [div_mul_div_comm, one_mul, ← pow_add]
  have z : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  linarith only [t, r, h1, h2, u, this, z]

end Mathri.Special.BesselV.F32
