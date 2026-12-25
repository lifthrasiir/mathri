/-
The quotients of `mathri_ctanpif_pe0`: with `T` the binary64 `π·u`, `u` cut to `[-64, 64]`, and
`D = sinh² T + cos² πv`,

  `sinh T · cosh T / D`  and  `sin πv · cos πv / D`

are the parts of `tanh (π(u + iv))` within `2^-35`, relatively, off the poles; and from the cut on
they are `±1` and a value below `2^-200`.
-/
module

public import Mathri.Complex.Pi.F32.Core
public import Mathri.Complex.Tanh.Range
public import Mathri.Complex.Tanh.Real

@[expose] public section

namespace Mathri.Complex.Tanpi.F32.PE0

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val rndF extF)

/-- A zero, or of the magnitude `Mag m n`. -/
def ZMag (m n : ℤ) (v : ℝ) : Prop := v = 0 ∨ Mag m n v

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

theorem ZMag.mul {m n m' n' : ℤ} {a b : ℝ} (ha : ZMag m n a) (hb : ZMag m' n' b) :
    ZMag (m + m') (n + n') (a * b) := by
  rcases ha with rfl | ha
  · exact .inl (zero_mul _)
  rcases hb with rfl | hb
  · exact .inl (mul_zero _)
  exact .inr (ha.mul hb)

theorem ZMag.nml {m n : ℤ} {v : ℝ} (h : ZMag m n v) (hm : m ≤ 1021) (hn : n ≤ 1022) :
    v = 0 ∨ Nml v := h.imp_right fun h => h.nml hm hn

private theorem ZMag.sq_le {m n : ℤ} {a : ℝ} (h : ZMag m n a) : a * a ≤ 2 ^ (n + n) := by
  rcases h with rfl | h
  · rw [zero_mul]; positivity
  · have := (h.mul h).2
    rwa [abs_mul_self] at this

/-- The quotients from the relative errors of the factors. -/
theorem quo {S C s c : Binary64} {T Y : ℝ} (rS : Rel S (Real.sinh T) (2 ^ (-40 : ℤ)))
    (rC : Rel C (Real.cosh T) (2 ^ (-40 : ℤ))) (rs : Rel s (Real.sin Y) uu)
    (rc : Rel c (Real.cos Y) uu) (mS : ZMag 149 300 (Real.sinh T)) (mC : Mag 0 300 (Real.cosh T))
    (ms : ZMag 150 0 (Real.sin Y)) (mc : ZMag 53 0 (Real.cos Y))
    (h0 : ¬ (Real.sinh T = 0 ∧ Real.cos Y = 0)) :
    Rel (S * C / (S * S + c * c)) (reT T Y) (2 ^ (-35 : ℤ)) ∧
      Rel (s * c / (S * S + c * c)) (imT T Y) (2 ^ (-35 : ℤ)) := by
  have hss0 := mul_self_nonneg (Real.sinh T)
  have hcc0 := mul_self_nonneg (Real.cos Y)
  have r1 : Rel (S * S) (Real.sinh T * Real.sinh T) (2 ^ (-38 : ℤ)) :=
    rS.mul rS (by positivity) (by norm_num) ((mS.mul mS).nml (by norm_num) (by norm_num))
      (by norm_num)
  have r2 : Rel (c * c) (Real.cos Y * Real.cos Y) (2 ^ (-38 : ℤ)) :=
    rc.mul rc (by positivity) (by norm_num [uu]) ((mc.mul mc).nml (by norm_num) (by norm_num))
      (by norm_num [uu])
  have hD : Mag 298 601 (den T Y) := by
    have e : den T Y = Real.sinh T * Real.sinh T + Real.cos Y * Real.cos Y := by unfold den; ring
    by_cases hc : Real.cos Y = 0
    · have hS : Mag 149 300 (Real.sinh T) := mS.resolve_left fun h => h0 ⟨h, hc⟩
      rw [e, add_comm]
      exact Mag.add (m := 298) (n := 600) hcc0 (by rw [hc, zero_mul]; positivity) hss0 (hS.mul hS)
    · have hC := mc.resolve_left hc
      rw [e]
      exact Mag.add (m := 298) (n := 600) hss0 mS.sq_le hcc0
        ((hC.mul hC).mono (by norm_num) (by norm_num))
  have rD : Rel (S * S + c * c) (den T Y) (2 ^ (-37 : ℤ)) := by
    have e : den T Y = Real.sinh T * Real.sinh T + Real.cos Y * Real.cos Y := by unfold den; ring
    have hn := hD.nml (by norm_num) (by norm_num)
    rw [e] at hn ⊢
    exact r1.add r2 (mul_nonneg hss0 hcc0) (by norm_num) (.inr hn) (by norm_num)
  have m1 : ZMag 149 600 (Real.sinh T * Real.cosh T) := mS.mul (.inr mC)
  have m2 : ZMag 203 0 (Real.sin Y * Real.cos Y) := ms.mul mc
  have n1 : Rel (S * C) (Real.sinh T * Real.cosh T) (2 ^ (-38 : ℤ)) :=
    rS.mul rC (by positivity) (by norm_num) (m1.nml (by norm_num) (by norm_num)) (by norm_num)
  have n2 : Rel (s * c) (Real.sin Y * Real.cos Y) (2 ^ (-38 : ℤ)) :=
    rs.mul rc (by positivity) (by norm_num [uu]) (m2.nml (by norm_num) (by norm_num))
      (by norm_num [uu])
  have q : ∀ {m n : ℤ} {v : ℝ}, ZMag m n v → m ≤ 203 → n ≤ 600 → v / den T Y = 0 ∨ Nml (v / den T Y) := by
    intro m n v h hm hn
    rcases h with rfl | h
    · exact .inl (zero_div _)
    · exact .inr ((h.div hD).nml (by linarith only [hm]) (by linarith only [hn]))
  exact ⟨n1.div rD hD.ne (by norm_num) (by norm_num) (q m1 (by norm_num) le_rfl) (by norm_num),
    n2.div rD hD.ne (by norm_num) (by norm_num) (q m2 le_rfl (by norm_num)) (by norm_num)⟩

private theorem sinh_201 {x : ℝ} (h : 201 ≤ x) : (2 : ℝ) ^ (101 : ℤ) ≤ Real.sinh x := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 201 ≤ Real.exp 201 := by
    have : Real.exp 201 = Real.exp 1 ^ 201 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) _
  have h3 := Real.exp_le_exp.2 h
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h5 : (2 : ℝ) ^ (101 : ℤ) * 2 + 1 ≤ 2.7 ^ 201 := by norm_num
  rw [Real.sinh_eq]
  linarith only [h2, h3, h4, h5]

/-- From `|x| = 201` up. -/
theorem large {x : ℝ} (Y : ℝ) (h : 201 ≤ |x|) :
    |reT x Y - (if x < 0 then -1 else 1)| ≤ 2 * 2 ^ (-202 : ℤ) ∧ |imT x Y| ≤ 2 ^ (-202 : ℤ) := by
  have hx : x ≠ 0 := by rintro rfl; rw [abs_zero] at h; norm_num at h
  have h1 : (2 : ℝ) ^ (202 : ℤ) ≤ Real.sinh |x| ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (sinh_201 h) 2
    exact le_trans (by norm_num) this
  have e : (2 : ℝ) ^ (-202 : ℤ) = 1 / 2 ^ (202 : ℤ) := by rw [zpow_neg, one_div]
  rw [e, mul_one_div]
  exact ⟨(reT_large Y hx).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1),
    (imT_large Y hx).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1)⟩

/-- From a value at the cut argument `T` to the one at `X`. -/
theorem close_cut {w w' : Binary64} {T X Y : ℝ} (hr : Rel w (reT T Y) (2 ^ (-35 : ℤ)))
    (hi : Rel w' (imT T Y) (2 ^ (-35 : ℤ)))
    (h : T = X ∨ 201 ≤ |T| ∧ 201 ≤ |X| ∧ 0 < T * X) :
    Close32 (rndF w) (reT X Y) 0 ∧ Close32 (rndF w') (imT X Y) 0 := by
  rcases h with rfl | ⟨h1, h2, h3⟩
  · exact ⟨hr.close32 (by norm_num), hi.close32 (by norm_num)⟩
  obtain ⟨a1, a2⟩ := large Y h1
  obtain ⟨b1, b2⟩ := large Y h2
  have hs : (if X < 0 then (-1 : ℝ) else 1) = if T < 0 then -1 else 1 := by
    rcases mul_pos_iff.1 h3 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [ite_eq_right (not_lt.2 q.le), ite_eq_right (not_lt.2 p.le)]
    · rw [ite_eq_left q, ite_eq_left p]
  rw [hs] at b1
  have hσ : |(if T < 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  generalize (if T < 0 then (-1 : ℝ) else 1) = σ at a1 b1 hσ
  have e : (2 : ℝ) ^ (-202 : ℤ) = 1 / 4 * 2 ^ (-200 : ℤ) := by norm_num
  have e0 : (0 : ℝ) < 2 ^ (-200 : ℤ) := by positivity
  have k1 : (2 : ℝ) ^ (-35 : ℤ) ≤ 1 / 100 := by norm_num
  rw [e] at a1 a2 b1 b2
  constructor
  · refine close32_rnd hr.1 (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    have hv : 1 / 2 ≤ |reT X Y| := by
      have h1 := abs_sub_abs_le_abs_sub σ (reT X Y)
      rw [abs_sub_comm, hσ] at h1
      have h2 : (2 : ℝ) * (1 / 4 * 2 ^ (-200 : ℤ)) ≤ 1 / 2 := by norm_num
      linarith only [h1, h2, b1]
    have k2 : (2 : ℝ) ^ (-200 : ℤ) ≤ 2 ^ (-35 : ℤ) * (1 / 4) := by norm_num
    have k3 := mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ 2 ^ (-35 : ℤ) by positivity)
    rw [show (2 : ℝ) ^ (-26 : ℤ) = 512 * 2 ^ (-35 : ℤ) by norm_num]
    have c1 := hr.2
    have c2 := abs_sub_abs_le_abs_sub (reT T Y) (reT X Y)
    have c3 := abs_sub_le (reT T Y) σ (reT X Y)
    rw [abs_sub_comm σ] at c3
    have c4 := abs_sub_le (val w) (reT T Y) (reT X Y)
    have c5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 (c2.trans c3))
      (show (0 : ℝ) ≤ 2 ^ (-35 : ℤ) by positivity)
    have c6 := mul_le_mul_of_nonneg_right k1 e0.le
    have c7 := abs_nonneg (reT X Y)
    generalize (2 : ℝ) ^ (-200 : ℤ) = z at *
    have c8 := mul_le_mul_of_nonneg_left (add_le_add a1 b1) (show (0 : ℝ) ≤ 2 ^ (-35 : ℤ) by positivity)
    generalize (2 : ℝ) ^ (-35 : ℤ) = u at *
    linarith only [c1, c3, c4, c5, c6, a1, b1, c8, e0, k2, k3]
  · refine close32_rnd hi.1 (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    have c1 := hi.2.trans (mul_le_mul_of_nonneg_right k1 (abs_nonneg _))
    have c4 := abs_sub_le (val w') (imT T Y) (imT X Y)
    have c5 := abs_sub (imT T Y) (imT X Y)
    generalize (2 : ℝ) ^ (-200 : ℤ) = z at *
    linarith only [c1, c4, c5, a2, b2, e0]

end Mathri.Complex.Tanpi.F32.PE0
