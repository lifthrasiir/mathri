/-
What separates each branch of a tier (`Mathri.Atan.Pn.Tier`) from its function, outside the
roundings the checker bounds: the ideal sums of the nodes (`ev_lo`, `ev_hi`, `ev_at`), the
polynomial with `u = RN(√w)` above `1/2` (`hi_errT`), and the polynomials against the functions
through those of `Mathri.Atan.F32.P1` (`as_approx_ref`, `at_approx_ref`: a polynomial within `E`
of `asA` or `atA` is within `E` plus their error), with `abs_le_of_zboxes` to check the distance
on boxes.
-/
module

public import Mathri.Atan.F32.Pn.Core
public import Mathri.Atan.F32.P1.Err

@[expose] public section

namespace Mathri.Atan.Pn

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.P1 Mathri.Atan.F32.P1.Data FloatLib.Floats
open Mathri.Sinh (hb)

/-! ## The ideal sums -/

namespace Tier

variable (T : Tier)

theorem ev_lo (u k C D : ℝ) :
    cT.evR (env5 u 0 k C D) + T.dLo.evR (env5 u 0 k C D) = C + D + k * (u * hb (1 :: T.qA) (u ^ 2)) := by
  simp only [cT, dLo, T.dN_ev, dT, wLo, AE.evR, T.pA_ev, hb, env5, sq]
  push_cast; ring

theorem ev_hi (u w k C D : ℝ) :
    cT.evR (env5 u w k C D) + T.dHi.evR (env5 u w k C D) = C + D + k * (u * hb (1 :: T.qA) w) := by
  simp only [cT, dHi, T.dN_ev, dT, AE.evR, T.pA_ev, hb, env5]
  push_cast; ring

theorem ev_at (u k C D : ℝ) :
    cT.evR (env5 u 0 k C D) + T.dAt.evR (env5 u 0 k C D) = C + D + k * (u * hb (1 :: T.qT) (u ^ 2)) := by
  simp only [cT, dAt, T.dN_ev, dT, wLo, AE.evR, T.pT_ev, hb, env5, sq]
  push_cast; ring

end Tier

/-! ## Above `1/2` -/

/-- `arcsin √w` against `u·T(w)`, `u` within `r` of `√w ≤ U` and `w ≤ W ≤ 1/4`. -/
theorem hi_errT {qA : List ℚ} {eA pM : ℚ}
    (happ : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → |Real.arcsin z - z * hb (1 :: qA) (z ^ 2)| ≤ eA * z)
    (hP : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 → |hb qA v| ≤ pM)
    {w u U W r : ℝ} (hw0 : 0 ≤ w) (hwW : w ≤ W) (hW : W ≤ 1 / 4)
    (hU : √w ≤ U) (hr : |u - √w| ≤ r) :
    |Real.arcsin √w - u * hb (1 :: qA) w| ≤ (eA : ℝ) * U + r * (1 + W * (pM : ℝ)) := by
  set z := √w
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = w := Real.sq_sqrt hw0
  have hz1 : z ≤ 1 / 2 := by
    have : z ^ 2 ≤ (1 / 2) ^ 2 := by rw [hz2]; linarith only [hwW, hW]
    exact (pow_le_pow_iff_left₀ hz0 (by norm_num) (by norm_num)).1 this
  have ha := happ z hz0 hz1
  rw [hz2] at ha
  have hT : hb (1 :: qA) w = 1 + w * hb qA w := by simp only [hb]; push_cast; ring
  have hP' := hP w hw0 (hwW.trans hW)
  have hTa : |hb (1 :: qA) w| ≤ 1 + W * (pM : ℝ) := by
    rw [hT]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hw0]
    have : w * |hb qA w| ≤ W * pM :=
      mul_le_mul hwW hP' (abs_nonneg _) (hw0.trans hwW)
    linarith only [this]
  have e : Real.arcsin z - u * hb (1 :: qA) w =
      (Real.arcsin z - z * hb (1 :: qA) w) - (u - z) * hb (1 :: qA) w := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have k1 : (eA : ℝ) * z ≤ (eA : ℝ) * U := by
    have he : (0 : ℝ) ≤ eA := by
      have := (abs_nonneg _).trans (happ (1 / 2) (by norm_num) le_rfl)
      nlinarith only [this]
    exact mul_le_mul_of_nonneg_left hU he
  have k2 : |u - z| * |hb (1 :: qA) w| ≤ r * (1 + W * (pM : ℝ)) :=
    mul_le_mul hr hTa (abs_nonneg _) ((abs_nonneg _).trans hr)
  linarith only [ha, k1, k2]

/-! ## The polynomials against the functions -/

/-- A polynomial within `E` of `asA` is within `2^-27 + E` of `arcsin` (relatively). -/
theorem as_approx_ref {L : List ℚ} {E : ℚ}
    (hL : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 → |hb asA v - hb L v| ≤ E) {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ 1 / 2) : |Real.arcsin z - z * hb L (z ^ 2)| ≤ ((1 / 2 ^ 27 + E : ℚ) : ℝ) * z := by
  have ha := as_approx h0 h1
  have hv := hL (z ^ 2) (sq_nonneg z) (by nlinarith only [h0, h1])
  have e : Real.arcsin z - z * hb L (z ^ 2) =
      (Real.arcsin z - z * hb asA (z ^ 2)) + z * (hb asA (z ^ 2) - hb L (z ^ 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  have := mul_le_mul_of_nonneg_left hv h0
  push_cast
  linarith only [ha, this]

/-- A polynomial within `E` of `atA` is within `2^-28 + E` of `arctan` (relatively). -/
theorem at_approx_ref {L : List ℚ} {E : ℚ}
    (hL : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |hb atA v - hb L v| ≤ E) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : |Real.arctan q - q * hb L (q ^ 2)| ≤ ((1 / 2 ^ 28 + E : ℚ) : ℝ) * q := by
  have ha := at_approx h0 h1
  have hv := hL (q ^ 2) (sq_nonneg q) (by nlinarith only [h0, h1])
  have e : Real.arctan q - q * hb L (q ^ 2) =
      (Real.arctan q - q * hb atA (q ^ 2)) + q * (hb atA (q ^ 2) - hb L (q ^ 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  have := mul_le_mul_of_nonneg_left hv h0
  push_cast
  linarith only [ha, this]

/-- `|f| ≤ E` on `[0, 2n/2^m]` from two polynomials `s·(E ∓ f)` checked on boxes. -/
theorem abs_le_of_zboxes {f : ℝ → ℝ} {E : ℝ} {s : ℝ} (hs : 0 < s) {pA pB : List ℤ} {m n : ℕ}
    (hn : 0 < n) (hA : zboxes (zscale m pA) n = true) (hB : zboxes (zscale m pB) n = true)
    (eA : ∀ v, zev pA v = s * (E - f v)) (eB : ∀ v, zev pB v = s * (E + f v)) {v : ℝ}
    (h0 : 0 ≤ v) (h1 : v ≤ 2 * n / 2 ^ m) : |f v| ≤ E := by
  have a := zpos hn hA h0 h1
  have b := zpos hn hB h0 h1
  rw [eA] at a; rw [eB] at b
  have a' : 0 ≤ E - f v := nonneg_of_mul_nonneg_right a hs
  have b' : 0 ≤ E + f v := nonneg_of_mul_nonneg_right b hs
  rw [abs_le]; constructor <;> linarith only [a', b']

end Mathri.Atan.Pn
