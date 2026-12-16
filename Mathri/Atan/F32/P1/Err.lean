/-
What separates each branch of `Mathri.Atan.F32.P1.Fn` from its function, outside the roundings
the checker bounds: the ideal sums of the nodes (`ev_lo`, `ev_hi`, `ev_at`), the constants against
`π` (`pi2_err`, `pi_err`, `ck_err`), the polynomial with `u = RN(√w)` above `1/2` (`hi_err`), and
`arctan` at `RN(1/a)` (`atan_lip`, `inv_le`).
-/
module

public import Mathri.Atan.F32.P1.Br
public import Mathri.Atan.F32.P1.Approx
public import Mathri.Atan.F32.P1.Ker

@[expose] public section

namespace Mathri.Atan.P1

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.F32.P1.Data FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 val ulp)
open Mathri.Sinh (hb)

/-! ## The ideal sums -/

theorem ev_lo (u k C D : ℝ) :
    cT.evR (env5 u 0 k C D) + dLo.evR (env5 u 0 k C D) = C + D + k * (u * hb asA (u ^ 2)) := by
  simp only [cT, dLo, dT, wLo, polyA, AE.evR, env5, kA0, kA1, kA2, kA3, kA4, kA5, hb, asA,
    qA0, qA1, qA2, qA3, qA4, qA5]
  push_cast; ring

theorem ev_hi (u w k C D : ℝ) :
    cT.evR (env5 u w k C D) + dHi.evR (env5 u w k C D) = C + D + k * (u * hb asA w) := by
  simp only [cT, dHi, dT, polyA, AE.evR, env5, kA0, kA1, kA2, kA3, kA4, kA5, hb, asA,
    qA0, qA1, qA2, qA3, qA4, qA5]
  push_cast; ring

theorem ev_at (u k C D : ℝ) :
    cT.evR (env5 u 0 k C D) + dAt.evR (env5 u 0 k C D) = C + D + k * (u * hb atA (u ^ 2)) := by
  simp only [cT, dAt, dT, wLo, polyT, AE.evR, env5, kB0, kB1, kB2, kB3, kB4, kB5, kB6, kB7, kB8,
    kB9, kB10, kNS0, hb, atA, qB0, qB1, qB2, qB3, qB4, qB5, qB6, qB7, qB8, qB9, qB10, qNS0]
  push_cast; ring

/-! ## The constants -/

theorem pi2_err : |Real.pi / 2 - ((qPI2h : ℝ) + qPI2l)| ≤ (rPI2 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [qPI2h, qPI2l, rPI2]; push_cast
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem pi_err : |Real.pi - ((qPIh : ℝ) + qPIl)| ≤ (rPI : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [qPIh, qPIl, rPI]; push_cast
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem ck_err : |Real.pi / 2 - ((qCK : ℝ) + qDK)| ≤ (rCK : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [qCK, qDK, rCK]; push_cast
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-! ## Above `1/2` -/

/-- `arcsin √w` against `u·T(w)`, `u` within `r` of `√w ≤ U` and `w ≤ W ≤ 1/4`. -/
theorem hi_err {w u U W r : ℝ} (hw0 : 0 ≤ w) (hwW : w ≤ W) (hW : W ≤ 1 / 4)
    (hU : √w ≤ U) (hr : |u - √w| ≤ r) :
    |Real.arcsin √w - u * hb asA w| ≤ (eA : ℝ) * U + r * (1 + W * (pM : ℝ)) := by
  set z := √w
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = w := Real.sq_sqrt hw0
  have hz1 : z ≤ 1 / 2 := by
    have : z ^ 2 ≤ (1 / 2) ^ 2 := by rw [hz2]; linarith only [hwW, hW]
    exact (pow_le_pow_iff_left₀ hz0 (by norm_num) (by norm_num)).1 this
  have ha := as_approx hz0 hz1
  rw [hz2] at ha
  have hT : hb asA w = 1 + w * hb asA.tail w := by
    simp only [asA, hb, List.tail_cons]; push_cast; ring
  have hP := asP_le hw0 (hwW.trans hW)
  have hTa : |hb asA w| ≤ 1 + W * (pM : ℝ) := by
    rw [hT]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hw0]
    have : w * |hb asA.tail w| ≤ W * (1 / 5) :=
      mul_le_mul hwW hP (abs_nonneg _) (hw0.trans hwW)
    simp only [pM]; push_cast; linarith only [this]
  have e : Real.arcsin z - u * hb asA w =
      (Real.arcsin z - z * hb asA w) - (u - z) * hb asA w := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have k1 : 1 / 2 ^ 27 * z ≤ (eA : ℝ) * U := by
    simp only [eA]; push_cast; linarith only [hU]
  have k2 : |u - z| * |hb asA w| ≤ r * (1 + W * (pM : ℝ)) :=
    mul_le_mul hr hTa (abs_nonneg _) ((abs_nonneg _).trans hr)
  linarith only [ha, k1, k2]

/-! ## `atan` above `1` -/

/-- `arctan` changes by at most `|y - q|/(1 + m²)` between two points at least `m ≥ 0`. -/
theorem atan_lip {y q m : ℝ} (hm : 0 ≤ m) (hy : m ≤ y) (hq : m ≤ q) :
    |Real.arctan y - Real.arctan q| ≤ |y - q| / (1 + m ^ 2) := by
  have hc : Convex ℝ (Set.Ici m) := convex_Ici m
  have hd : ∀ t ∈ Set.Ici m, DifferentiableAt ℝ Real.arctan t :=
    fun t _ => Real.differentiableAt_arctan t
  have hb : ∀ t ∈ Set.Ici m, ‖deriv Real.arctan t‖ ≤ 1 / (1 + m ^ 2) := by
    intro t ht
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : m ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hm ht 2
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [this])
  have := hc.norm_image_sub_le_of_norm_deriv_le hd hb hq hy
  simp only [Real.norm_eq_abs] at this
  rw [div_eq_mul_one_div, mul_comm]; exact this

/-- `1/a` from `q = RN(1/a)`: `1/a ≤ (q + 2^-150)(1 + 2^-23)`. -/
theorem inv_le {v : ℝ} (h0 : 0 ≤ v) :
    v ≤ (Model.roundAt F32.fmt v + 1 / 2 ^ 150) * (1 + 1 / 2 ^ 23) := by
  have h1 := (Model.abs_roundAt_sub_le F32.fmt v).trans (F32.halfUlp_le v)
  rw [F32.u_eq, F32.η_eq, abs_of_nonneg h0] at h1
  have h2 := (abs_le.1 h1).1
  nlinarith only [h2, h0]

end Mathri.Atan.P1
