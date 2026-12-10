/-
The table-maker's dilemma of the binary32 `exp`, input by input: what each region of
`Mathri.Exp.F32.CR.Cert` says about `RN(e^x ± b(x))`.

* `Good v`: `e^v - b(v)` and `e^v + b(v)` round alike (the claim of `Mathri.TMD.ExpfTMD`).
* `good_region`: `v = (±M0 + J)·2^(k-48)`, a lane of a region outside its excepted lanes.
* `round_region`: a hard case, from its lane checked with no margin.
* `good_tiny`: `|v| ≤ 2^-25 - 2^-49`, in closed form.
-/
import Mathri.F32.ScaleReal
import Mathri.F32.ExpEncReal
import Mathri.Exp.F32.CR.Cert

namespace Mathri.Exp.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.ExpfTMD` for an input `v` outside the hard cases. -/
def Good (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.exp v - expfB v) = Model.roundAt fmt (Real.exp v + expfB v)

/-- The constants of a region enclose `A = e^(±M0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k-48))`. -/
theorem constEnc {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp) (Real.exp (2 ^ k / 2 ^ 48)) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  have hr := expOK_sound h.r
  have ha := expOK_sound h.a
  have hk : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; ring
  have er : Real.exp (expArg false (2 ^ (k + 16))) = Real.exp (2 ^ k / 2 ^ 48) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]; unfold expArg; congr 1; push_cast; ring
  simp only [pow_zero, mul_one, div_one, er] at hr
  refine ⟨(Real.exp_pos _).le, by positivity, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [h.len]; exact hr.1
  · rw [h.len]; exact hr.2

/-- The lane `J` of a region holds `e^v`. -/
theorem region_val {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J : ℕ} {v : ℝ} (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) :
    Real.exp v = Real.exp (expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
      Real.exp (2 ^ k / 2 ^ 48) ^ J * 2 ^ ((R.E0 : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.E0 : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this, zpow_zero]
  have hx : Real.exp v = Real.exp (expArg neg (M0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hv]; unfold expArg; congr 1; push_cast; ring
  rw [hx]
  calc _ = Real.exp (expArg neg (M0 * 2 ^ k)) * Real.exp (2 ^ k / 2 ^ 48) ^ J *
        (2 ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp) := by rw [hE, mul_one]
    _ = _ := by ring

/-- **A lane of a region decides its input.** -/
theorem good_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) (hexc : (J / 2 ^ 16, J % 2 ^ 16) ∉ R.exc) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) : Good v := by
  have hc := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hval := region_val h hv
  have hb : expfB v = 13 / 2 ^ 55 * Real.exp v := rfl
  have hp := Real.exp_pos v
  unfold Good; rw [hb]
  have hb0 : 0 ≤ 13 / 2 ^ 55 * Real.exp v := by positivity
  refine RegionS.good h.ok (by rw [h.C]) hc (by rwa [h.len]) (by rwa [h.len]) hval hb0
    (by rw [h.C]; norm_num) ?_
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hp]

/-- **A hard case**, from its lane checked with no margin. -/
theorem round_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J dd N E : ℕ} (hh : R.hardOK J dd N E = true) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) :
    Model.roundAt fmt (Real.exp v) = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  have hc := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  exact RegionS.round h.ok h.parts hc hh (region_val h hv)

/-- `|v| ≤ 2^-25 - 2^-49`: both ends round to 1. -/
theorem good_tiny {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 25 - 1 / 2 ^ 49) : Good v := by
  have h1 : |v| ≤ 1 := hv.trans (by norm_num)
  have he := Real.abs_exp_sub_one_sub_id_le h1
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 50 := by
    rw [← sq_abs]
    calc |v| ^ 2 ≤ (1 / 2 ^ 25) ^ 2 := by
          gcongr; linarith only [hv]
      _ = _ := by norm_num
  have hc := abs_le.1 he
  have hv' := abs_le.1 hv
  have hb : expfB v = 13 / 2 ^ 55 * Real.exp v := rfl
  have hr : ∀ z : ℝ, |z - 1| < 1 / 2 ^ 25 → Model.roundAt fmt z = 1 := fun z hz => by
    have hz' := abs_lt.1 hz
    have := roundAt_eq_pow (z := z) (K := -24) (T := 0) (by norm_num) (by norm_num)
      (by
        have := roundAt_mul_ulp (z := z) (KB := -1)
          (by norm_num; linarith only [hz'.2]) (Or.inl (by norm_num; linarith only [hz'.1]))
        rwa [show ulpE (-1) = -24 by unfold ulpE; norm_num] at this)
      (by norm_num; norm_num at hz; exact hz)
    simpa using this
  unfold Good; rw [hb, hr, hr] <;> rw [abs_lt] <;> constructor <;>
    nlinarith [hc.1, hc.2, hv'.1, hv'.2, hv2]

end Mathri.Exp.F32.CR
