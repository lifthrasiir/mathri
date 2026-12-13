/-
What a region of `Mathri.Pi.F32.CR.PiCert` says about real numbers.

* `piConst`: the constants of a passing `PiOK` enclose `cos` and `sin` at `2^i·d`, `d = π·2^-s`, and
  the block scalars at lane 0, `A = 2^kn/2^kp`.
* `pi_good`: a lane `sin(φ0 + J·d)` of a check of midpoints decides its input.
* `pi_far`: a lane of a check of points has no binary32 number within its margin.
-/
module

public import Mathri.Pi.F32.CR.PiCell
public import Mathri.Pi.F32.CR.PiEncReal

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The angle of lane 0: `π·n0·2^-s` (`sw`), or `π/2 - π·n0·2^-s`. -/
noncomputable def phi0 (sw : Bool) (s n0 : ℕ) : ℝ :=
  if sw then π * (n0 / 2 ^ s) else π / 2 - π * (n0 / 2 ^ s)

private theorem trigPiSt_sound {sw : Bool} {P s n kp kn a b c d : ℕ}
    (h : trigPiSt sw P s n kp kn a b c d = true) :
    (a : ℝ) ≤ 2 ^ P * 2 ^ kn / 2 ^ kp * sin (phi0 sw s n) ∧
      2 ^ P * 2 ^ kn / 2 ^ kp * sin (phi0 sw s n) ≤ b ∧
      (c : ℝ) ≤ 2 ^ P * 2 ^ kn / 2 ^ kp * cos (phi0 sw s n) ∧
      2 ^ P * 2 ^ kn / 2 ^ kp * cos (phi0 sw s n) ≤ d ∧
      0 ≤ phi0 sw s n ∧ phi0 sw s n ≤ π / 2 := by
  have ht : (0 : ℝ) ≤ π * (n / 2 ^ s) := mul_nonneg pi_pos.le (by positivity)
  cases sw
  · obtain ⟨e1, e2, e3, e4, e5⟩ := trigPiOK_sound h
    simp only [phi0, Bool.false_eq_true, ↓reduceIte, sin_pi_div_two_sub, cos_pi_div_two_sub]
    exact ⟨e1, e2, e3, e4, by linarith only [e5], by linarith only [ht]⟩
  · obtain ⟨e1, e2, e3, e4, e5⟩ := trigPiOK_sound h
    simp only [phi0, ↓reduceIte]
    exact ⟨e3, e4, e1, e2, ht, e5⟩

/-- **The constants of a region.** -/
private theorem piConst {R : RegionR} {pt sw : Bool} {s n0 kp kn : ℕ} (h : PiOK R pt sw s n0 kp kn) :
    ConstEncR R.C.P R.cs R.st0 R.c (2 ^ kn / 2 ^ kp) (phi0 sw s n0) (π / 2 ^ s) ∧
      phi0 sw s n0 ≤ π / 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := trigPiSt_sound h.st0
  have e : ∀ X : ℝ, 2 ^ 96 * 2 ^ kn / 2 ^ kp * X = 2 ^ R.C.P * ((2 ^ kn / 2 ^ kp) * X) := by
    intro X; rw [h.P]; ring
  simp only [e] at a1 a2 a3 a4
  refine ⟨⟨by positivity, a5, by positivity, fun i hi => ?_, ?_, a1, a2, a3, a4⟩, a6⟩
  · have := trigPiListOK_sound h.cs i hi
    rw [h.P]
    convert this using 2; push_cast; ring
  · have := trigPiQ_sound h.c
    rw [h.P]
    convert this using 1; push_cast; ring

private theorem lane_val {R : RegionR} {pt sw : Bool} {s n0 kp kn : ℕ} (h : PiOK R pt sw s n0 kp kn)
    (J : ℕ) : (2 ^ kn / 2 ^ kp : ℝ) * sin (phi0 sw s n0 + J * (π / 2 ^ s)) *
      2 ^ ((R.st0.E : ℤ) - 150) = sin (phi0 sw s n0 + J * (π / 2 ^ s)) := by
  have hE := h.E0
  have e : (2 : ℝ) ^ ((R.st0.E : ℤ) - 150) = 2 ^ kp / 2 ^ kn := by
    rw [show ((R.st0.E : ℤ) - 150) = (kp : ℤ) - kn by omega, zpow_sub₀ (by norm_num)]
    simp
  rw [e]; field_simp

/-- **A lane of a check of midpoints decides its input** `V = sin(φ0 + J·d)`. -/
theorem pi_good {R : RegionR} {sw : Bool} {s n0 kp kn : ℕ} (h : PiOK R false sw s n0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard)
    (hμ : phi0 sw s n0 + J * (π / 2 ^ s) ≤ π / 2) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ 60 * sin (phi0 sw s n0 + J * (π / 2 ^ s)))
    (hbV : b ≤ sin (phi0 sw s n0 + J * (π / 2 ^ s)) / 2 ^ 30) :
    Model.roundAt fmt (sin (phi0 sw s n0 + J * (π / 2 ^ s)) - b) =
      Model.roundAt fmt (sin (phi0 sw s n0 + J * (π / 2 ^ s)) + b) := by
  obtain ⟨hc, -⟩ := piConst h
  refine RegionR.good h.ok h.pt h.parts hc hJ hJh hμ (lane_val h J).symm hb0 ?_ ?_ hbV
  · rw [h.M]; exact hbK
  · rw [h.Kx, h.Mx]; exact hbK

/-- **A lane of a check of points** has no binary32 number within `m ≤ K/2^60·V`,
`V = sin(φ0 + J·d)`. -/
theorem pi_far {R : RegionR} {sw : Bool} {s n0 kp kn : ℕ} (h : PiOK R true sw s n0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard)
    (hμ : phi0 sw s n0 + J * (π / 2 ^ s) ≤ π / 2) {m : ℝ}
    (hm : m ≤ R.C.K / 2 ^ 60 * sin (phi0 sw s n0 + J * (π / 2 ^ s)))
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |(n : ℝ) * 2 ^ e - sin (phi0 sw s n0 + J * (π / 2 ^ s))| ≤ m) : False := by
  obtain ⟨hc, -⟩ := piConst h
  refine RegionR.far h.ok h.pt h.parts hc hJ hJh hμ (lane_val h J).symm ?_ ?_ he hn hx
  · rw [h.M]; exact hm
  · rw [h.Kx, h.Mx]; exact hm

end Mathri.Pi.F32.CR
