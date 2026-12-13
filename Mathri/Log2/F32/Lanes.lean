/-
The lanes of the binary32 `log2` certificates (`Mathri.Log2.F32.CR.Cert` and
`Mathri.Log2.F32.IN.Cert`): a region of the outputs `y = (±q0 + 2J)·2^(k-48)` holds
`2^y = A·ρ^J·2^(E0-150)`, with constants checked by `Mathri.F32.exp2OK`.

* `lanesEnc`: the region's constants enclose `A = 2^(±q0·2^(k-48))·2^kn/2^kp` and
  `ρ = 2^(2^(k+1-48))`, written `e^(log 2·_)`.
* `lanes_val`: lane `J` holds `2^y`.
-/
module

public import Mathri.F32.ExpEncReal
public import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.Log2.F32

open Mathri.F32 Mathri.LaneGeo

/-- The constants of a region enclose `A = 2^(±q0·2^(k-48))·2^kn/2^kp` and `ρ = 2^(2^(k+1-48))`. -/
theorem lanesEnc {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (hlen : R.cLo.length = 16)
    (hcs : exp2ListOK 96 (2 ^ (k + 1)) R.cLo R.cHi = true)
    (hr : exp2OK 96 false (2 ^ (k + 17)) 0 0 R.rLo R.rHi = true)
    (ha : exp2OK 96 neg (q0 * 2 ^ k) kp kn R.aLo R.aHi = true) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp)
      (Real.exp (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48))) := by
  obtain ⟨hl, hc⟩ := exp2ListOK_sound _ _ _ hcs
  have hr := exp2OK_sound hr
  have ha := exp2OK_sound ha
  have hk : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 ^ (k + 1) := by push_cast; ring
  have er : Real.exp (Real.log 2 * expArg false (2 ^ (k + 17))) =
      Real.exp (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]
    have e : Real.log 2 * expArg false (2 ^ (k + 17)) =
        ((2 ^ 16 : ℕ) : ℝ) * (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) := by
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

/-- Lane `J` of a region holds `2^((±q0 + 2J)·2^(k-48))`. -/
theorem lanes_val {E0 k q0 kp kn : ℕ} {neg : Bool} (hE0 : E0 + kn = 150 + kp) (J : ℕ) :
    Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)) =
      Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
        Real.exp (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) ^ J * 2 ^ ((E0 : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((E0 : ℤ) - 150) / 2 ^ kp = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((E0 : ℤ) - 150) - kp = 0 := by omega
    rw [this, zpow_zero]
  have hx : Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)) =
      Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) *
        Real.exp (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have e : Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48) =
        Real.log 2 * expArg neg (q0 * 2 ^ k) + J * (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) := by
      unfold expArg; push_cast; ring
    rw [e]
  rw [hx]
  calc _ = Real.exp (Real.log 2 * expArg neg (q0 * 2 ^ k)) *
        Real.exp (Real.log 2 * (2 ^ (k + 1) / 2 ^ 48)) ^ J *
        (2 ^ kn * 2 ^ ((E0 : ℤ) - 150) / 2 ^ kp) := by rw [hE, mul_one]
    _ = _ := by ring

end Mathri.Log2.F32
