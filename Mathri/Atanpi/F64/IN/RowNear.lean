/-
The bounds of the row kernels of `asinpi` and `acospi` for the interval versions
(`Mathri.Atanpi.RowNear`): `asinpi_near` and `acospi_near`, from those of `asin_cr`'s first stage
(`Mathri.Atan.lo_ker`, `hi_ker`) on the table over `π`.
-/
module

public import Mathri.Atanpi.F64.IN.RowKer
public import Mathri.Atanpi.F64.CR.RowGen
import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem rowNear_of {s L mm : Binary64} {f M ω : ℝ} (hs : Fin64 s) (hL : Fin64 L)
    (hm : Fin64 mm) (hf0 : 1 / 2 ^ 60 ≤ f) (hf1 : f ≤ 1) (hM0 : 0 ≤ M) (hω0 : 0 ≤ ω)
    (hω : ω ≤ 8 * f) (hMf : 1 / Real.pi * M ≤ 2 * f)
    (hmm : |val mm - M| ≤ M / 2 ^ 50 + 1 / 2 ^ 180)
    (h1 : |val s + val L - f| ≤ 1 / Real.pi * M * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180)
    (h2 : |val L| ≤ 1 / Real.pi * M / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180) : RowNear s L mm f := by
  have e : |f| = f := abs_of_nonneg (le_trans (by positivity) hf0)
  unfold RowNear
  rw [e]
  exact ⟨hs, hL, hm, hf0, hf1, M, ω, hM0, hω0, hω, hMf, hmm, h1, h2⟩

/-- The multiplier from `1/2` up. -/
private theorem mm_hi {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (rkM a) ∧ |val (rkM a) - 2 * √((1 - val a) / 2)| ≤
      2 * √((1 - val a) / 2) / 2 ^ 50 + 1 / 2 ^ 180 := by
  obtain ⟨g1, -, -, g4, g5⟩ := rr_sqrt fa h0 h1
  obtain ⟨z0, -, -, z2⟩ := arc_hi_z h0 h1
  rw [z2] at g4 g5
  refine ⟨g1, ?_⟩
  have := abs_sub (val (rkM a) + val (rkMl a) - 2 * √((1 - val a) / 2)) (val (rkMl a))
  rw [show val (rkM a) + val (rkMl a) - 2 * √((1 - val a) / 2) - val (rkMl a) =
    val (rkM a) - 2 * √((1 - val a) / 2) by ring] at this
  linarith only [this, g4, g5, z0]

/-- `z/π ≤ arcsin(z)/π`. -/
private theorem k_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 1 / Real.pi * z ≤ Real.arcsin z / Real.pi := by
  have h2 := Real.arcsin_nonneg.2 h0
  have h3 := Real.sin_le h2
  rw [Real.sin_arcsin (by linarith only [h0]) h1] at h3
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right h3 Real.pi_pos.le

private theorem ip_le : 1 / Real.pi ≤ 319 / 1000 := ip_close.2.2

/-- The constants of the table's words: `1/2`, `1` and the zero low words. -/
private theorem wC : Fin64 (d64 F64.CR.RowGen.W.wCh) ∧ val (d64 F64.CR.RowGen.W.wCh) = 1 / 2 := sq_half
private theorem wD : Fin64 (d64 F64.CR.RowGen.W.wDh) ∧ val (d64 F64.CR.RowGen.W.wDh) = 1 := wOne64_spec
private theorem wCl : Fin64 (d64 F64.CR.RowGen.W.wCl) ∧ val (d64 F64.CR.RowGen.W.wCl) = 0 := sp64_zero64
private theorem wDl : Fin64 (d64 F64.CR.RowGen.W.wDl) ∧ val (d64 F64.CR.RowGen.W.wDl) = 0 := sp64_zero64

/-- `M·S(z)/π` with `M = 2z`. -/
private theorem hi_M {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 2) : 1 / Real.pi * (2 * z) ≤ 319 / 1000 :=
  (mul_le_mul ip_le (by linarith only [z1] : 2 * z ≤ 1) (by linarith only [z0]) (by norm_num)).trans
    (by norm_num)

/-- **`asinpi` on `a = |x|`**, `2^-26 ≤ a < 1`. -/
theorem asinpi_near {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a < 1) :
    RowNear (asinRkK F64.CR.RowGen.W a).1 (asinRkK F64.CR.RowGen.W a).2 (rowM a) (asinpiR (val a)) := by
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fC, vC⟩ := wC
  obtain ⟨fCl, vCl⟩ := wCl
  have ip := ip_le
  unfold asinRkK rowM
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    obtain ⟨k1, k2, k3, k4⟩ := lo_ker F64.CR.RowGen.inst (ω := 0) (Cs := 0) fa hap hlo fa
      (abs_of_pos hap) fz fz (by rw [vz]; norm_num) (by rw [vz]; norm_num) (by rw [vz]; norm_num)
      (Or.inl ⟨rfl, vz⟩)
    rw [abs_of_pos hap] at k3 k4
    rw [show (0 : ℝ) + val a * (1 / Real.pi * (Real.arcsin (val a) / val a)) = asinpiR (val a) by
      unfold asinpiR; field_simp; ring] at k3
    have hl := arc_le_arc hap.le h1.le
    have hk := k_le hap.le h1.le
    change val a ≤ 3142 / 1000 * asinpiR (val a) at hl
    change _ ≤ asinpiR (val a) at hk
    exact rowNear_of k1 k2 fa (by linarith only [hl, h0]) ((arc_third hlo.le).trans (by norm_num))
      hap.le le_rfl (by linarith only [hl, hap]) (by linarith only [hk, hl, hap])
      (by rw [sub_self, abs_zero]; positivity) k3 k4
  have h12 := not_lt.1 hlo
  have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
  rw [hf']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨g1, g2, -, -, -⟩ := rr_sqrt fa h12 h1
  obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 h1
  obtain ⟨gm, em⟩ := mm_hi fa h12 h1
  obtain ⟨k1, k2, k3, k4⟩ := hi_ker F64.CR.RowGen.inst (σ := -1) (ω := 1) (Cs := 1 / 2) fa h12 h1
    (Or.inr rfl) (neg_fin g1) (neg_fin g2) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    fC fCl (by rw [vC]; norm_num) (by rw [vC, vCl]; norm_num) (by rw [vCl]; norm_num)
    (Or.inr ⟨rfl, by rw [vC]; linarith only [ip], by rw [vC]; norm_num⟩)
  rw [abs_of_pos (by linarith only [z0] : 0 < 2 * √((1 - val a) / 2))] at k3 k4
  have ef : asinpiR (val a) = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
    unfold asinpiR; rw [sq_halve h12 h1.le]; field_simp
  rw [show (1 / 2 : ℝ) + -1 * (1 / Real.pi * (2 * Real.arcsin √((1 - val a) / 2))) =
    asinpiR (val a) by rw [ef]; ring] at k3
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have hM := hi_M z0.le z1
  exact rowNear_of k1 k2 gm (by rw [ef]; linarith only [t]) (by rw [ef]; linarith only [t0])
    (by linarith only [z0]) (by norm_num) (by rw [ef]; linarith only [t])
    (by rw [ef]; linarith only [t, hM]) em k3 k4

/-- `acospi` below `1/2`. -/
private theorem acospi_lo {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hxa : |val x| = val a)
    (h0 : 0 < val a) (hlo : val a < 1 / 2) :
    RowNear (acosRkK F64.CR.RowGen.W a x).1 (acosRkK F64.CR.RowGen.W a x).2 (rowM a) (acospiR (val x)) := by
  obtain ⟨fC, vC⟩ := wC
  obtain ⟨fCl, vCl⟩ := wCl
  unfold acosRkK rowM
  rw [(arc_lo_iff fa).2 hlo]
  simp only [↓reduceIte]
  have em : |val (-x)| = val a := by rw [val_neg fx, abs_neg, hxa]
  have hM : 1 / Real.pi * val a ≤ 319 / 1000 * (1 / 2) :=
    mul_le_mul ip_le hlo.le h0.le (by norm_num)
  obtain ⟨k1, k2, k3, k4⟩ := lo_ker F64.CR.RowGen.inst (ω := 1) (Cs := 1 / 2) fa h0 hlo (neg_fin fx) em
    fC fCl (by rw [vC]; norm_num) (by rw [vC, vCl]; norm_num) (by rw [vCl]; norm_num)
    (Or.inr ⟨rfl, by rw [vC, em]; linarith only [hM], by rw [vC]; norm_num⟩)
  rw [em] at k3 k4
  have hodd : val x * Real.arcsin (val a) = val a * Real.arcsin (val x) := by
    rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← hxa, h]
    · rw [← hxa, h, Real.arcsin_neg]; ring
  have ef : acospiR (val x) = 1 / 2 - Real.arcsin (val x) / Real.pi := by
    unfold acospiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
  rw [show (1 / 2 : ℝ) + val (-x) * (1 / Real.pi * (Real.arcsin (val a) / val a)) =
    acospiR (val x) by
      rw [val_neg fx, ef, show -val x * (1 / Real.pi * (Real.arcsin (val a) / val a)) =
        -(val x * Real.arcsin (val a) / val a / Real.pi) by ring, hodd]
      field_simp; ring] at k3
  have hb : |Real.arcsin (val x) / Real.pi| ≤ 1 / 6 := by
    have t := arc_third hlo.le
    have t0 := arc_nonneg h0.le
    rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [show val x = val a by rw [← h]; exact hxa, abs_of_nonneg t0]; exact t
    · rw [show val x = -val a by rw [← hxa, h]; ring, Real.arcsin_neg, neg_div, abs_neg,
        abs_of_nonneg t0]; exact t
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  exact rowNear_of k1 k2 fa (by rw [ef]; linarith only [b2]) (by rw [ef]; linarith only [b1])
    h0.le (by norm_num) (by rw [ef]; linarith only [b2]) (by rw [ef]; linarith only [b2, hM])
    (by rw [sub_self, abs_zero]; positivity) k3 k4

/-- **`acospi`** on `x = ±a`, `0 < a < 1`. -/
theorem acospi_near {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hxa : |val x| = val a)
    (h0 : 0 < val a) (h1 : val a < 1) :
    RowNear (acosRkK F64.CR.RowGen.W a x).1 (acosRkK F64.CR.RowGen.W a x).2 (rowM a) (acospiR (val x)) := by
  by_cases hlo : val a < 1 / 2
  · exact acospi_lo fa fx hxa h0 hlo
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fD, vD⟩ := wD
  obtain ⟨fDl, vDl⟩ := wDl
  have ip := ip_le
  unfold acosRkK rowM
  have h12 := not_lt.1 hlo
  have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
  rw [hf']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨g1, g2, -, -, -⟩ := rr_sqrt fa h12 h1
  obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 h1
  obtain ⟨gm, em⟩ := mm_hi fa h12 h1
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have hz2 : |2 * √((1 - val a) / 2)| = 2 * √((1 - val a) / 2) := abs_of_pos (by linarith only [z0])
  have hM := hi_M z0.le z1
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff fx fz, vz]
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [↓reduceIte]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    obtain ⟨k1, k2, k3, k4⟩ := hi_ker F64.CR.RowGen.inst (σ := -1) (ω := 1) (Cs := 1) fa h12 h1
      (Or.inr rfl) (neg_fin g1) (neg_fin g2) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
      fD fDl (by rw [vD]; norm_num) (by rw [vD, vDl]; norm_num) (by rw [vDl]; norm_num)
      (Or.inr ⟨rfl, by rw [vD]; linarith only [ip], by rw [vD]; norm_num⟩)
    rw [hz2] at k3 k4
    have ef : acospiR (val x) = 1 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 h1.le]
      field_simp; ring
    rw [show (1 : ℝ) + -1 * (1 / Real.pi * (2 * Real.arcsin √((1 - val a) / 2))) =
      acospiR (val x) by rw [ef]; ring] at k3
    exact rowNear_of k1 k2 gm (by rw [ef]; linarith only [t]) (by rw [ef]; linarith only [t0])
      (by linarith only [z0]) (by norm_num) (by rw [ef]; linarith only [t])
      (by rw [ef]; linarith only [t, hM]) em k3 k4
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa
    obtain ⟨k1, k2, k3, k4⟩ := hi_ker F64.CR.RowGen.inst (σ := 1) (ω := 0) (Cs := 0) fa h12 h1
      (Or.inl rfl) g1 g2 (one_mul _).symm (one_mul _).symm fz fz (by rw [vz]; norm_num)
      (by rw [vz]; norm_num) (by rw [vz]; norm_num) (Or.inl ⟨rfl, vz⟩)
    rw [hz2] at k3 k4
    have ef : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 h1.le]
      field_simp; ring
    rw [show (0 : ℝ) + 1 * (1 / Real.pi * (2 * Real.arcsin √((1 - val a) / 2))) =
      acospiR (val x) by rw [ef]; ring] at k3
    obtain ⟨-, -, h54⟩ := sq_wB fa h12 h1
    have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
    have hl := arc_le_arc z0.le (by linarith only [z1])
    have hk := k_le z0.le (by linarith only [z1])
    exact rowNear_of k1 k2 gm (by rw [ef]; linarith only [hl, hzl]) (by rw [ef]; linarith only [t])
      (by linarith only [z0]) le_rfl (by rw [ef]; linarith only [t0])
      (by rw [ef]; linarith only [hk, t0]) em k3 k4

end Mathri.Atanpi
