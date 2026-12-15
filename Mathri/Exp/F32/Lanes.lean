/-
The lanes of the binary32 `exp` certificates (`Mathri.Exp.F32.CR.CellPoly.Cert` and
`Mathri.Exp.F32.IN.Cert`):
a region of `x = (±M0 + J)·2^(k-48)` holds `e^x = A·ρ^J·2^(E0-150)`, with constants checked by
`Mathri.F32.expOK`.

* `lanesEnc`: the region's constants enclose `A = e^(±M0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k-48))`.
* `lanes_val`: lane `J` holds `e^x`.
-/
module

public import Mathri.F32.ExpEncReal
public import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.Exp.F32

open Mathri.F32 Mathri.LaneGeo

/-- The constants of a region enclose `A = e^(±M0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k-48))`. -/
theorem lanesEnc {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (hlen : R.cLo.length = 16)
    (hcs : expListOK 96 (2 ^ k) R.cLo R.cHi = true)
    (hr : expOK 96 false (2 ^ (k + 16)) 0 0 R.rLo R.rHi = true)
    (ha : expOK 96 neg (M0 * 2 ^ k) kp kn R.aLo R.aHi = true) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp) (Real.exp (2 ^ k / 2 ^ 48)) := by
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
  refine ⟨(Real.exp_pos _).le, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · intro i hi; have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [hlen]; exact hr.1
  · rw [hlen]; exact hr.2

/-- The lane `J` of a region holds `e^v`. -/
theorem lanes_val {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (hE0 : R.E0 + kn = 150 + kp)
    {J : ℕ} {v : ℝ} (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) :
    Real.exp v = Real.exp (expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
      Real.exp (2 ^ k / 2 ^ 48) ^ J * 2 ^ ((R.E0 : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.E0 : ℤ) - 150) - kp = 0 := by omega
    rw [this, zpow_zero]
  have hx : Real.exp v = Real.exp (expArg neg (M0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hv]; unfold expArg; congr 1; push_cast; ring
  rw [hx]
  calc _ = Real.exp (expArg neg (M0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J *
        (2 ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp) := by rw [hE, mul_one]
    _ = _ := by ring

end Mathri.Exp.F32
