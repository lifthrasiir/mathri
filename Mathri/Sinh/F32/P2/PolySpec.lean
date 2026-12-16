/-
The polynomial path of the binary32 `sinhf_p2` (`Mathri.Sinh.spF`) within `4` ulp of `sinh x`
on `|x| < 1.25`: by the certificates `certP_pos` and `certP_neg` (relative error `3·2^-24`) from
`|x| ≥ 2^-12`, and below by hand (`spTiny`), where the absolute errors near the least subnormal
count: at most `1.1·2^-24·|x| + 5.2·2^-150`.
-/
module

public import Mathri.Sinh.F32.P2.Poly
public import FloatLib.Tactic.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathri.Atan.F32.Spec
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- `15!/2`. -/
noncomputable def spK : ℝ := 653837184000

/-- **The certificate** of the polynomial path at `X`. -/
def SpCert (X : ℝ) : Prop :=
  spEY X + |spRes X| + |X| ^ 15 / spK ≤ 3 / 2 ^ 24 * (|sP15 X| - |X| ^ 15 / spK)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem certP_pos : ∀ X ∈ Set.Icc (1 / 4096 : ℝ) (5 / 4), SpCert X := by
  intro X hX
  simp only [SpCert, spEY, spEXA, spEQ, spE2, spE1, spEA2, spQ, spQ2, spQ1, fe, fx, u, η,
    spRes, sP15, spK]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem certP_neg : ∀ X ∈ Set.Icc (-5 / 4 : ℝ) (-1 / 4096), SpCert X := by
  intro X hX
  simp only [SpCert, spEY, spEXA, spEQ, spE2, spE1, spEA2, spQ, spQ2, spQ1, fe, fx, u, η,
    spRes, sP15, spK]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The factor of `spRes` near `0`. -/
theorem spRes_tiny : ∀ X ∈ Set.Icc (-1 / 4096 : ℝ) (1 / 4096),
    |(qS3 - 1 / 6) + X ^ 2 * ((qS5 - 1 / 120) + X ^ 2 * ((qS7 - 1 / 5040) +
      X ^ 2 * ((qS9 - 1 / 362880) - X ^ 2 * (1 / 39916800 + X ^ 2 / 6227020800))))| ≤
      1 / 2 ^ 20 := by
  intro X hX
  interval (precision := 128) (degree := 20) (depth := 20)

/-- An ulp of a nonzero value is at least the least subnormal (as `Mathri.Pi.ulp_ge_min`). -/
theorem ulp_ge_min' {v : ℝ} (hv : v ≠ 0) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv]
  unfold cexp Model.fexpOf fltExp
  have h2 : bpow binaryRadix F32.fmt.minSubnormalExponent ≤
      bpow binaryRadix (max (magnitude binaryRadix v - (F32.fmt.fracWidth + 1 : ℕ))
        F32.fmt.minSubnormalExponent) :=
    (bpow_le_bpow_iff _ _ _).2 (le_max_right _ _)
  refine le_trans (le_of_eq ?_) h2
  simp only [bpow, binaryRadix, Radix.toReal, F32.fmt_minSub]
  norm_num

/-- **Near `0`**: the polynomial path's error by hand. -/
theorem spTiny {X : ℝ} (hX : |X| ≤ 1 / 4096) (hEQ : spEQ X ≤ 1 / 2 ^ 4) (hQ : |spQ X| ≤ 4) :
    spEY X + |spRes X| + |X| ^ 15 / spK ≤ 11 / 10 * (1 / 2 ^ 24) * |X| + 26 / 5 * η := by
  set x := |X| with hxd
  have hx0 : 0 ≤ x := abs_nonneg X
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have hη0 : 0 ≤ η := by positivity
  have hxx : |X * X| ≤ x * x := by rw [abs_mul]
  have hxxx : |X * (X * X)| ≤ x * (x * x) := by rw [abs_mul, abs_mul]
  have m0 : |(0 : ℝ)| ≤ 0 := by norm_num
  -- `a2`
  have eA := fe_mono (A := X) (ea := 0) (B := X) (eb := 0) (C := 0) (ec := 0) (a := x) (b := x)
    (c := 0) (x := 0) (y := 0) (z := 0) le_rfl le_rfl m0 le_rfl le_rfl le_rfl h0 h0
  have eA' : spEA2 X ≤ u * (x * x) + η := by
    unfold spEA2; refine eA.trans (le_of_eq ?_); ring
  have pA : 0 ≤ spEA2 X := fe_nonneg h0 h0 h0
  -- `x·a2`
  have eXA := fe_mono (A := X) (ea := 0) (B := X * X) (eb := spEA2 X) (C := 0) (ec := 0) (a := x)
    (b := x * x) (c := 0) (x := 0) (y := u * (x * x) + η) (z := 0) le_rfl hxx m0 le_rfl eA'
    le_rfl h0 pA
  have eXA' : spEXA X ≤ u * (x * (x * x) + x * (u * (x * x) + η)) + η +
      x * (u * (x * x) + η) := by
    unfold spEXA; refine eXA.trans (le_of_eq ?_); ring
  have pXA : 0 ≤ spEXA X := fe_nonneg h0 pA h0
  -- `y`
  have pQ : 0 ≤ spEQ X := by
    have p1 : 0 ≤ spE1 X := fe_nonneg pA h0 h0
    have p2 : 0 ≤ spE2 X := fe_nonneg pA p1 h0
    exact fe_nonneg pA p2 h0
  have eY := fe_mono (A := X * (X * X)) (ea := spEXA X) (B := spQ X) (eb := spEQ X) (C := X)
    (ec := 0) (a := x * (x * x)) (b := 4) (c := x) (z := 0) hxxx hQ le_rfl eXA' hEQ le_rfl pXA pQ
  have eY' : spEY X ≤ _ := eY
  -- the residual
  have hres : |spRes X| ≤ x ^ 3 * (1 / 2 ^ 20) := by
    unfold spRes
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (spRes_tiny X ⟨by linarith only [(abs_le.1 hX).1],
      (abs_le.1 hX).2⟩) (by positivity)
  -- the powers
  have hx1 : x ≤ 1 / 4096 := hX
  have p2 : x * x ≤ 1 / 2 ^ 24 := by nlinarith only [hx1, hx0]
  have p3 : x * (x * x) ≤ 1 / 2 ^ 24 * x := by nlinarith only [p2, hx0]
  have p3' : x ^ 3 ≤ 1 / 2 ^ 24 * x := by rw [pow_succ, pow_two, mul_comm]; nlinarith only [p3]
  have p15 : x ^ 15 ≤ x := by
    have : x ^ 15 ≤ x ^ 1 := pow_le_pow_of_le_one hx0 (hx1.trans (by norm_num)) (by norm_num)
    simpa using this
  have hxη : x * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hx1 hη0
  have hη : η = 1 / 2 ^ 150 := by rw [η_eq]; norm_num
  have hK : (0 : ℝ) < spK := by unfold spK; norm_num
  have h15 : x ^ 15 / spK ≤ x / 2 ^ 39 := by
    rw [div_le_div_iff₀ hK (by norm_num)]; unfold spK; nlinarith only [p15, hx0]
  -- together
  rw [hu] at eY' eXA'
  have hux : u * (x * x) ≤ 1 / 2 ^ 48 := by rw [hu]; nlinarith only [p2]
  -- `x·EA`
  have k1 : x * (1 / 2 ^ 24 * (x * x) + η) ≤ 1 / 2 ^ 24 * (1 / 2 ^ 24 * x) + 1 / 4096 * η := by
    nlinarith only [p3, hxη]
  have kXA : spEXA X ≤ 1 / 2 ^ 46 * x + (1 + 1 / 2 ^ 11) * η := by
    have : u * (x * (x * x) + x * (u * (x * x) + η)) ≤ 1 / 2 ^ 24 * (2 / 2 ^ 24 * x + η) := by
      rw [hu]; nlinarith only [p3, k1, hη0, hx0]
    rw [hu] at this
    nlinarith only [eXA', this, k1, hη0, hx0]
  have kF : (x * (x * x) + spEXA X) * (1 / 2 ^ 4) + spEXA X * 4 + 0 ≤
      (1 / 2 ^ 28 + 1 / 2 ^ 40) * x + 41 / 10 * η := by
    nlinarith only [p3, kXA, hη0, hx0]
  have kF0 : 0 ≤ (x * (x * x) + spEXA X) * (1 / 2 ^ 4) + spEXA X * 4 + 0 := by positivity
  have kA : x * (x * x) * 4 + x ≤ (1 + 4 / 2 ^ 24) * x := by nlinarith only [p3]
  nlinarith only [eY', kF, kF0, kA, hres, p3', h15, hη0, hx0, hη]

theorem spF_zero0 : spF (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 := by
  float_decide [spF, wS3, wS5, wS7, wS9]

theorem spF_zero1 : spF (ExecFloat.Binary.ofNatBits 0x80000000) =
    ExecFloat.Binary.ofNatBits 0x80000000 := by
  float_decide [spF, wS3, wS5, wS7, wS9]

/-- `±0` give `±0`. -/
theorem spF_zero : ∀ x : Binary32, Fin32 x → val x = 0 → spF x = x :=
  Mathri.Atan.zeros_of spF_zero0 spF_zero1

/-- **The polynomial path within `4` ulp** on `|x| < 1.25`. -/
theorem spF_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 5 / 4) :
    Fin32 (spF x) ∧
      |val (spF x) - Real.sinh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.sinh (val x)) := by
  obtain ⟨fy, ey, hEQ, hQ⟩ := spF_err hx h.le
  refine ⟨fy, ?_⟩
  set X := val x with hXd
  have hulp := ulp_ge (Real.sinh X)
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have e2 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [e24] at hulp
  rw [e2]
  by_cases hX0 : X = 0
  · rw [spF_zero x hx hX0, ← hXd, hX0, Real.sinh_zero, sub_zero, abs_zero]
    have : (0 : ℝ) ≤ ulp 0 := by
      have := ulp_ge 0; rw [abs_zero, mul_zero] at this; exact this
    rw [hX0, Real.sinh_zero] at hulp
    linarith only [this]
  have tay := sinh_t15 (x := X) (h.le.trans (by norm_num))
  have hK : |X| ^ 15 / 653837184000 = |X| ^ 15 / spK := by unfold spK; rfl
  rw [hK] at tay
  have tot : |val (spF x) - Real.sinh X| ≤ spEY X + |spRes X| + |X| ^ 15 / spK := by
    rw [← spRes_eq]
    have e : val (spF x) - Real.sinh X =
        (val (spF x) - (X * (X * X) * spQ X + X)) + (X * (X * X) * spQ X + X - sP15 X) -
          (Real.sinh X - sP15 X) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (val (spF x) - (X * (X * X) * spQ X + X))
      (X * (X * X) * spQ X + X - sP15 X)
    linarith only [this, ey, tay]
  have hsl : |sP15 X| - |X| ^ 15 / spK ≤ |Real.sinh X| := by
    have := abs_sub_abs_le_abs_sub (sP15 X) (Real.sinh X)
    rw [abs_sub_comm] at this; linarith only [this, tay]
  by_cases hbig : 1 / 4096 ≤ |X|
  · have hc : SpCert X := by
      rcases le_or_gt 0 X with hp | hn
      · rw [abs_of_nonneg hp] at hbig h
        exact certP_pos X ⟨hbig, h.le⟩
      · rw [abs_of_neg hn] at hbig h
        exact certP_neg X ⟨by linarith only [h], by linarith only [hbig]⟩
    unfold SpCert at hc
    have k := mul_le_mul_of_nonneg_left hsl (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 24)
    have hu0 : 0 ≤ 1 / 2 ^ 24 * |Real.sinh X| := by positivity
    linarith only [tot, hc, k, hulp, hu0]
  · push Not at hbig
    have ht := spTiny hbig.le hEQ hQ
    have hs : |X| ≤ |Real.sinh X| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg X)
    have hmin := ulp_ge_min' (v := Real.sinh X) (by
      intro h0; exact hX0 (Real.sinh_injective (h0.trans Real.sinh_zero.symm)))
    have hη : η = 1 / 2 * 2 ^ (-149 : ℤ) := by rw [η_eq]; norm_num
    have k := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 11 / 10 * (1 / 2 ^ 24))
    have k2 := mul_le_mul_of_nonneg_left hulp (by norm_num : (0 : ℝ) ≤ 11 / 10)
    have k3 := mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 26 / 10)
    rw [hη] at ht
    have k4 := (tot.trans ht).trans (add_le_add (k.trans (le_of_eq (by ring) |>.trans k2))
      (le_of_eq (by ring) |>.trans k3))
    have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    linarith only [k4, hmin, hp]

end Mathri.Sinh
