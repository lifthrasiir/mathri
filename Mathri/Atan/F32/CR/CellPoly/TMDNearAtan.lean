/-
The axiom `Mathri.TMD.atanf_cell`, input by input: what each region of
`Mathri.Atan.F32.CR.CellPoly.CertAtan` says about `arctan v ± 2^-50·arctan v`.

* `atan_enc0`: each region starts from an enclosure of `arctan 2^(k-12)`: the first from the
  series at `2^-12` (`base_enc`), the next from the end of the one before (`CertAtan.atan_chain`).
* `cell_atan_region`: `v = (2^23 + J)·2^(k-35)`, a lane of a region outside its listed lanes.
* `near_atan_region`: a listed input, from its lane checked with no margin.
-/
module

public import Mathri.F32.CertLaneReal
public import Mathri.Atan.F32.CR.CellPoly.CertAtan
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo

private theorem ratCast_eq {a b : ℚ} (h : a = b) : (a : ℝ) = b := by rw [h]

/-- The start of block `b` of region `k`: `x = 2^(k-12) + b·2^L·2^(k-35)`. -/
private theorem xb_eq {R : RegionA} {k : ℕ} (h : CertAtan.AtanCellOK R k) (b : ℕ) :
    xb R.G b = 2 ^ k / 2 ^ 12 + b * (2 ^ R.G.L * 2 ^ k / 2 ^ 35) := by
  have h0 := ratCast_eq h.x0
  have h1 := ratCast_eq h.h
  push_cast at h0 h1
  unfold xb
  push_cast
  rw [add_div, mul_div_assoc, h0, h1]

/-- The lane `J` of region `k`: `x = Cn0/A + J·Un/(A·2^L) = (2^23 + J)·2^(k-35)`. -/
private theorem lane_eq {R : RegionA} {k : ℕ} (h : CertAtan.AtanCellOK R k) (J : ℕ) :
    (R.G.Cn0 : ℝ) / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)) =
      ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35 := by
  have h0 := ratCast_eq h.x0
  have h1 := ratCast_eq h.h
  push_cast at h0 h1 ⊢
  rw [h0, ← div_div, h1]
  field_simp
  ring

/-- `base` encloses `2^108·arctan 2^-12`, by the series `h - h³/3 + h⁵/5` within `h⁷/(1 - h²)`. -/
private theorem base_enc : TEnc (CertAtan.atan 0).C (CertAtan.atan 0).G 0 CertAtan.base := by
  obtain ⟨hok, -⟩ := CertAtan.atan_spec 0 (by norm_num)
  have hx := xb_eq hok 0
  have hsh : 150 - (CertAtan.atan 0).C.E = 12 := by rw [hok.E]; norm_num
  unfold TEnc
  rw [hx, hsh, hok.P]
  have hs := Mathri.Real.atan_series_err (h := 2 ^ 0 / 2 ^ 12) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs ⊢
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold CertAtan.base
  constructor <;> norm_num <;> linarith only [s1, s2]

/-- **The start of every region**, carried from `base` through the ends of the regions below. -/
private theorem atan_enc0 : ∀ k ≤ 37, TEnc (CertAtan.atan k).C (CertAtan.atan k).G 0
    ((CertAtan.atan k).parts.getD 0 (0, 0, (0, 0))).2.2
  | 0, _ => by rw [CertAtan.atan_start]; exact base_enc
  | k + 1, hk => by
    have ih := atan_enc0 k (by omega)
    obtain ⟨hok, -⟩ := CertAtan.atan_spec k (by omega)
    obtain ⟨hok', -⟩ := CertAtan.atan_spec (k + 1) hk
    obtain ⟨e1, e2⟩ := RegionA.cellEnd hok.ok ih
    obtain ⟨c1, c2⟩ := CertAtan.atan_chain k (by omega)
    have hx : xb (CertAtan.atan k).G (CertAtan.atan k).nb = xb (CertAtan.atan (k + 1)).G 0 := by
      rw [xb_eq hok, xb_eq hok', mul_div_assoc', mul_div_assoc', ← mul_assoc]
      have hl : ((CertAtan.atan k).nb : ℝ) * 2 ^ (CertAtan.atan k).G.L = 2 ^ 23 := by
        exact_mod_cast hok.lanes
      rw [hl]; push_cast; ring
    rw [hx, hok.P] at e1 e2
    unfold TEnc
    rw [hok'.P]
    have c1' : ((((CertAtan.atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.1 : ℕ) : ℝ) *
        2 ^ (150 - (CertAtan.atan k).C.E) ≤
        ((CertAtan.atan k).tEnd.1 : ℝ) * 2 ^ (150 - (CertAtan.atan (k + 1)).C.E) := by
      exact_mod_cast c1
    have c2' : ((CertAtan.atan k).tEnd.2 : ℝ) * 2 ^ (150 - (CertAtan.atan (k + 1)).C.E) ≤
        ((((CertAtan.atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.2 : ℕ) : ℝ) *
          2 ^ (150 - (CertAtan.atan k).C.E) := by
      exact_mod_cast c2
    set V := Real.arctan (xb (CertAtan.atan (k + 1)).G 0)
    set a : ℝ := 2 ^ (150 - (CertAtan.atan k).C.E)
    set b : ℝ := 2 ^ (150 - (CertAtan.atan (k + 1)).C.E)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    constructor
    · refine le_of_mul_le_mul_right ?_ ha
      calc _ ≤ ((CertAtan.atan k).tEnd.1 : ℝ) * b := c1'
        _ ≤ 2 ^ 96 * (a * V) * b := mul_le_mul_of_nonneg_right e1 hb.le
        _ = _ := by ring
    · refine le_of_mul_le_mul_right ?_ ha
      calc 2 ^ 96 * (b * V) * a = 2 ^ 96 * (a * V) * b := by ring
        _ ≤ ((CertAtan.atan k).tEnd.2 : ℝ) * b := mul_le_mul_of_nonneg_right e2 hb.le
        _ ≤ _ := c2'

/-- **A lane of a region outside its listed lanes**: `arctan v`, widened by `2^-50·arctan v`,
lies strictly inside one cell of the 25-bit grid, `v = (2^23 + J)·2^(k-35)`. -/
theorem cell_atan_region {k : ℕ} (hk : k ≤ 37) {J : ℕ} (hJ : J < 2 ^ 23)
    (hJh : J ∉ (CertAtan.atan k).hard) :
    ∃ n : ℕ, g25 n < Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) -
        1 / 2 ^ 50 * Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) ∧
      Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) +
        1 / 2 ^ 50 * Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) < g25 (n + 1) := by
  obtain ⟨h, -⟩ := CertAtan.atan_spec k hk
  rw [← lane_eq h]
  have hp : 0 < Real.arctan ((CertAtan.atan k).G.Cn0 / (CertAtan.atan k).G.A +
      J * ((CertAtan.atan k).G.Un / ((CertAtan.atan k).G.A * 2 ^ (CertAtan.atan k).G.L))) := by
    refine Real.arctan_pos.2 ?_
    rw [lane_eq h]; positivity
  exact RegionA.cell h.ok (atan_enc0 k hk) (by rw [h.lanes]; exact hJ) hJh (by positivity)
    (le_of_eq (by rw [h.K, h.M]; push_cast; ring))

/-- **A listed input**, from its lane checked with no margin. -/
theorem near_atan_region {k : ℕ} (hk : k ≤ 37) {J n : ℕ} (hJ : J < 2 ^ 23)
    (hh : (CertAtan.atan k).cellNear J n = true) :
    g25 n < Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) ∧
      Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) < g25 (n + 1) := by
  obtain ⟨h, -⟩ := CertAtan.atan_spec k hk
  rw [← lane_eq h]
  exact RegionA.cellNear_sound h.ok (atan_enc0 k hk) (by rw [h.lanes]; exact hJ) hh

end Mathri.Atan.F32.CR.CellPoly
