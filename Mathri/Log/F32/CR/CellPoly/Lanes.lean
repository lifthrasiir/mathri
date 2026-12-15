/-
The lanes of the CellPoly certificates of the binary32 `log` and `log2`
(`Mathri.Log.F32.CR.CellPoly.Cert`, `Mathri.Log2.F32.CR.CellPoly.Cert`): a region of the points
`μ = (±q0 + J)·2^(k-48)` of the 25-bit grid holds `e^μ` (or `2^μ`) `= A·ρ^J·2^(E0-150)`, with
constants checked by `Mathri.F32.expOK` (or `exp2OK`). These are the lanes of
`Mathri.Log.F32.Lanes` and `Mathri.Log2.F32.Lanes` with the step `2^(k-48)` in place of `2^(k+1-48)`.

* `lanesEncE`, `lanesEnc2`: the region's constants enclose `A` and `ρ = e^(2^(k-48))` (or
  `2^(2^(k-48))`, written `e^(log 2·_)`).
* `lanes_valE`, `lanes_val2`: lane `J` holds `e^μ` (or `2^μ`).
-/
module

public import Mathri.F32.ExpEncReal
public import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.Log.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo

/-- The constants of a region enclose `A = e^(±q0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k-48))`. -/
theorem lanesEncE {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (hlen : R.cLo.length = 16)
    (hcs : expListOK 96 (2 ^ k) R.cLo R.cHi = true)
    (hr : expOK 96 false (2 ^ (k + 16)) 0 0 R.rLo R.rHi = true)
    (ha : expOK 96 neg (q0 * 2 ^ k) kp kn R.aLo R.aHi = true) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp) (Real.exp (2 ^ k / 2 ^ 48)) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ hcs
  have hr := expOK_sound hr
  have ha := expOK_sound ha
  have hk : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; ring
  have er : Real.exp (expArg false (2 ^ (k + 16))) = Real.exp (2 ^ k / 2 ^ 48) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]
    have e : expArg false (2 ^ (k + 16)) = ((2 ^ 16 : ℕ) : ℝ) * (2 ^ k / 2 ^ 48) := by
      unfold expArg; push_cast; ring
    rw [e]
  simp only [pow_zero, mul_one, div_one, er] at hr
  refine ⟨(Real.exp_pos _).le, by positivity, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [hlen]; exact hr.1
  · rw [hlen]; exact hr.2

/-- The constants of a region enclose `A = 2^(±q0·2^(k-48))·2^kn/2^kp` and `ρ = 2^(2^(k-48))`. -/
theorem lanesEnc2 {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (hlen : R.cLo.length = 16)
    (hcs : exp2ListOK 96 (2 ^ k) R.cLo R.cHi = true)
    (hr : exp2OK 96 false (2 ^ (k + 16)) 0 0 R.rLo R.rHi = true)
    (ha : exp2OK 96 neg (q0 * 2 ^ k) kp kn R.aLo R.aHi = true) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp)
      (Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48))) := by
  obtain ⟨hl, hc⟩ := exp2ListOK_sound _ _ _ hcs
  have hr := exp2OK_sound hr
  have ha := exp2OK_sound ha
  have hk : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; ring
  have er : Real.exp (Real.log 2 * expArg false (2 ^ (k + 16))) =
      Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]
    have e : Real.log 2 * expArg false (2 ^ (k + 16)) =
        ((2 ^ 16 : ℕ) : ℝ) * (Real.log 2 * (2 ^ k / 2 ^ 48)) := by
      unfold expArg; push_cast; ring
    rw [e]
  simp only [pow_zero, mul_one, div_one, er] at hr
  refine ⟨(Real.exp_pos _).le, by positivity, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [hlen]; exact hr.1
  · rw [hlen]; exact hr.2

private theorem scale_one {E0 kp kn : ℕ} (hE0 : E0 + kn = 150 + kp) :
    (2 : ℝ) ^ kn * 2 ^ ((E0 : ℤ) - 150) / 2 ^ kp = 1 := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
  have : (kn : ℤ) + ((E0 : ℤ) - 150) - kp = 0 := by omega
  rw [this, zpow_zero]

/-- Lane `J` of a region holds `e^((±q0 + J)·2^(k-48))`. -/
theorem lanes_valE {E0 k q0 kp kn : ℕ} {neg : Bool} (hE0 : E0 + kn = 150 + kp) (J : ℕ) :
    Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48) =
      Real.exp (expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
        Real.exp (2 ^ k / 2 ^ 48) ^ J * 2 ^ ((E0 : ℤ) - 150) := by
  have hx : Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48) =
      Real.exp (expArg neg (q0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have e : ((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48 =
        expArg neg (q0 * 2 ^ k) + J * (2 ^ k / 2 ^ 48) := by
      unfold expArg; push_cast; ring
    rw [e]
  rw [hx]
  calc _ = Real.exp (expArg neg (q0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J *
        (2 ^ kn * 2 ^ ((E0 : ℤ) - 150) / 2 ^ kp) := by rw [scale_one hE0, mul_one]
    _ = _ := by ring

/-- Lane `J` of a region holds `2^((±q0 + J)·2^(k-48))`. -/
theorem lanes_val2 {E0 k q0 kp kn : ℕ} {neg : Bool} (hE0 : E0 + kn = 150 + kp) (J : ℕ) :
    Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48)) =
      Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
        Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J * 2 ^ ((E0 : ℤ) - 150) := by
  have hx : Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48)) =
      Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) *
        Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have e : Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48) =
        Real.log 2 * expArg neg (q0 * 2 ^ k) + J * (Real.log 2 * (2 ^ k / 2 ^ 48)) := by
      unfold expArg; push_cast; ring
    rw [e]
  rw [hx]
  calc _ = Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) *
        Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J *
        (2 ^ kn * 2 ^ ((E0 : ℤ) - 150) / 2 ^ kp) := by rw [scale_one hE0, mul_one]
    _ = _ := by ring

end Mathri.Log.F32.CR.CellPoly
