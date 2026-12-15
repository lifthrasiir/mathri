/-
The axiom `Mathri.TMD.expf_cell`, input by input: what each region of
`Mathri.Exp.F32.CR.CellPoly.Cert` says about the cell of the 25-bit grid that holds `e^x`.

* `CellGood v`: `e^v ± b(v)` lie in one cell (the claim of `Mathri.TMD.ExpfCell` for an input that
  is not listed); `CellIn v n`: `e^v` lies in the cell `n` (the claim for a listed one).
* `cell_region`: `v = (±M0 + J)·2^(k-48)`, a lane of a region outside its excepted lanes.
* `near_region`: a listed input, from its lane checked with no margin.
* `cell_tiny_pos`, `cell_tiny_neg`: `2^-26 ≤ |v| ≤ 2^-25 - 2^-49`, in closed form: `e^v ± b(v)` lie
  in the cell just above or just below 1.
-/
module

public import Mathri.Exp.F32.Lanes
public import Mathri.F32.ScaleCellReal
public import Mathri.Exp.F32.CR.CellPoly.Cert

@[expose] public section

namespace Mathri.Exp.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD

/-- The claim of `Mathri.TMD.ExpfCell` for an input `v` that is not listed. -/
def CellGood (v : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < Real.exp v - expfCellB v ∧ Real.exp v + expfCellB v < g25 (n + 1)

/-- The claim of `Mathri.TMD.ExpfCell` for an input `v` listed with the cell `n`. -/
def CellIn (v : ℝ) (n : ℕ) : Prop := g25 n < Real.exp v ∧ Real.exp v < g25 (n + 1)

/-- The constants of a region enclose `A = e^(±M0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k-48))`. -/
private theorem constEnc {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ}
    (h : Cert.ExpOK R neg k M0 kp kn) :
    ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp) (Real.exp (2 ^ k / 2 ^ 48)) := by
  rw [h.C]; exact lanesEnc h.len h.cs h.r h.a

/-- **A lane of a region decides its input.** -/
theorem cell_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) (hexc : (J / 2 ^ 16, J % 2 ^ 16) ∉ R.exc) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) : CellGood v :=
  RegionS.cell h.ok (constEnc h) (by rwa [h.len]) (by rwa [h.len]) (lanes_val h.E0 hv)
    (by unfold expfCellB; positivity) (by rw [h.C, expfCellB]; norm_num)

/-- **A listed input**, from its lane checked with no margin. -/
theorem near_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.ExpOK R neg k M0 kp kn)
    {J n : ℕ} (hh : R.cellNear J n = true) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) : CellIn v n :=
  RegionS.cellNear_sound (constEnc h) (expListOK_sound _ _ _ h.cs).1 hh (lanes_val h.E0 hv)

/-! ## Next to 1 -/

private theorem g25_one : g25 (127 * 2 ^ 24) = 1 := by unfold g25; norm_num

private theorem g25_one_add : g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold g25; norm_num

private theorem g25_one_sub : g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold g25; norm_num

/-- `e^v ≤ 1 + v + v²` for `|v| ≤ 2^-25`. -/
private theorem exp_le_tiny {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 25) :
    Real.exp v ≤ 1 + v + 1 / 2 ^ 50 := by
  have he := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hv.trans (by norm_num)))).2
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 50 := by
    rw [← sq_abs]
    calc |v| ^ 2 ≤ (1 / 2 ^ 25) ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
      _ = _ := by norm_num
  linarith only [he, hv2]

/-- `2^-26 ≤ v ≤ 2^-25 - 2^-49`: `e^v ± b(v)` lie in the cell `(1, 1 + 2^-24)`. -/
theorem cell_tiny_pos {v : ℝ} (h1 : 1 / 2 ^ 26 ≤ v) (h2 : v ≤ 1 / 2 ^ 25 - 1 / 2 ^ 49) :
    CellGood v := by
  refine ⟨127 * 2 ^ 24, ?_⟩
  rw [g25_one, g25_one_add, expfCellB]
  have hl := Real.add_one_le_exp v
  have hu := exp_le_tiny (v := v) (abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩)
  constructor <;> linarith only [hl, hu, h1, h2]

/-- `-(2^-25 - 2^-49) ≤ v ≤ -2^-26`: `e^v ± b(v)` lie in the cell `(1 - 2^-25, 1)`. -/
theorem cell_tiny_neg {v : ℝ} (h1 : -(1 / 2 ^ 25 - 1 / 2 ^ 49) ≤ v) (h2 : v ≤ -(1 / 2 ^ 26)) :
    CellGood v := by
  refine ⟨127 * 2 ^ 24 - 1, ?_⟩
  rw [g25_one_sub, show 127 * 2 ^ 24 - 1 + 1 = 127 * 2 ^ 24 by norm_num, g25_one, expfCellB]
  have hl := Real.add_one_le_exp v
  have hu := exp_le_tiny (v := v) (abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩)
  constructor <;> linarith only [hl, hu, h1, h2]

end Mathri.Exp.F32.CR.CellPoly
