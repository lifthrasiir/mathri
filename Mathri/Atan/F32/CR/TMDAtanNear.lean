/-
The table-maker's dilemma of the binary32 `atan`, input by input: what each region of
`Mathri.Atan.F32.CR.AtanCert` says about `RN(arctan v ± 12·2^-53·|arctan v|)`.

* `atan_enc0`: each region starts from an enclosure of `arctan 2^(k-12)`: the first from the
  series at `2^-12` (`base_enc`), the next from the end of the one before (`AtanCert.atan_chain`).
* `good_atan_region`: `v = (2^23 + J)·2^(k-35)`, a lane of a region outside its hard lanes.
* `round_atan_region`: a hard case, from its lane checked with no margin.
-/
module

public import Mathri.F32.AtanReal
public import Mathri.Atan.F32.CR.AtanCert
public import Mathri.Atan.F32.CR.TMDAtanSmall
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem ratCast_eq {a b : ℚ} (h : a = b) : (a : ℝ) = b := by rw [h]

/-- The start of block `b` of region `k`: `x = 2^(k-12) + b·2^L·2^(k-35)`. -/
private theorem xb_eq {R : RegionA} {k : ℕ} (h : AtanCert.AtanOK R k) (b : ℕ) :
    xb R.G b = 2 ^ k / 2 ^ 12 + b * (2 ^ R.G.L * 2 ^ k / 2 ^ 35) := by
  have h0 := ratCast_eq h.x0
  have h1 := ratCast_eq h.h
  push_cast at h0 h1
  unfold xb
  push_cast
  rw [add_div, mul_div_assoc, h0, h1]

/-- The lane `J` of region `k`: `x = Cn0/A + J·Un/(A·2^L) = (2^23 + J)·2^(k-35)`. -/
private theorem lane_eq {R : RegionA} {k : ℕ} (h : AtanCert.AtanOK R k) (J : ℕ) :
    (R.G.Cn0 : ℝ) / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)) =
      ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35 := by
  have h0 := ratCast_eq h.x0
  have h1 := ratCast_eq h.h
  push_cast at h0 h1 ⊢
  rw [h0, ← div_div, h1]
  field_simp
  ring

/-- `base` encloses `2^108·arctan 2^-12`, by the series `h - h³/3 + h⁵/5` within `h⁷/(1 - h²)`. -/
private theorem base_enc : TEnc (AtanCert.atan 0).C (AtanCert.atan 0).G 0 AtanCert.base := by
  obtain ⟨hok, -⟩ := AtanCert.atan_spec 0 (by norm_num)
  have hx := xb_eq hok 0
  have hsh : 150 - (AtanCert.atan 0).C.E = 12 := by rw [hok.E]; norm_num
  unfold TEnc
  rw [hx, hsh, hok.P]
  have hs := Mathri.Real.atan_series_err (h := 2 ^ 0 / 2 ^ 12) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs ⊢
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold AtanCert.base
  constructor <;> norm_num <;> linarith only [s1, s2]

/-- **The start of every region**, carried from `base` through the ends of the regions below. -/
private theorem atan_enc0 : ∀ k ≤ 37, TEnc (AtanCert.atan k).C (AtanCert.atan k).G 0
    ((AtanCert.atan k).parts.getD 0 (0, 0, (0, 0))).2.2
  | 0, _ => by rw [AtanCert.atan_start]; exact base_enc
  | k + 1, hk => by
    have ih := atan_enc0 k (by omega)
    obtain ⟨hok, -⟩ := AtanCert.atan_spec k (by omega)
    obtain ⟨hok', -⟩ := AtanCert.atan_spec (k + 1) hk
    obtain ⟨e1, e2⟩ := RegionA.end_enc hok.ok ih
    obtain ⟨c1, c2⟩ := AtanCert.atan_chain k (by omega)
    have hx : xb (AtanCert.atan k).G (AtanCert.atan k).nb = xb (AtanCert.atan (k + 1)).G 0 := by
      rw [xb_eq hok, xb_eq hok', mul_div_assoc', mul_div_assoc', ← mul_assoc]
      have hl : ((AtanCert.atan k).nb : ℝ) * 2 ^ (AtanCert.atan k).G.L = 2 ^ 23 := by
        exact_mod_cast hok.lanes
      rw [hl]; push_cast; ring
    rw [hx, hok.P] at e1 e2
    unfold TEnc
    rw [hok'.P]
    have c1' : ((((AtanCert.atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.1 : ℕ) : ℝ) *
        2 ^ (150 - (AtanCert.atan k).C.E) ≤
        ((AtanCert.atan k).tEnd.1 : ℝ) * 2 ^ (150 - (AtanCert.atan (k + 1)).C.E) := by
      exact_mod_cast c1
    have c2' : ((AtanCert.atan k).tEnd.2 : ℝ) * 2 ^ (150 - (AtanCert.atan (k + 1)).C.E) ≤
        ((((AtanCert.atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.2 : ℕ) : ℝ) *
          2 ^ (150 - (AtanCert.atan k).C.E) := by
      exact_mod_cast c2
    set V := Real.arctan (xb (AtanCert.atan (k + 1)).G 0)
    set a : ℝ := 2 ^ (150 - (AtanCert.atan k).C.E)
    set b : ℝ := 2 ^ (150 - (AtanCert.atan (k + 1)).C.E)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    constructor
    · refine le_of_mul_le_mul_right ?_ ha
      calc _ ≤ ((AtanCert.atan k).tEnd.1 : ℝ) * b := c1'
        _ ≤ 2 ^ 96 * (a * V) * b := mul_le_mul_of_nonneg_right e1 hb.le
        _ = _ := by ring
    · refine le_of_mul_le_mul_right ?_ ha
      calc 2 ^ 96 * (b * V) * a = 2 ^ 96 * (a * V) * b := by ring
        _ ≤ ((AtanCert.atan k).tEnd.2 : ℝ) * b := mul_le_mul_of_nonneg_right e2 hb.le
        _ ≤ _ := c2'

/-- **A lane of a region decides its input.** -/
theorem good_atan_region {k : ℕ} (hk : k ≤ 37) {J : ℕ} (hJ : J < 2 ^ 23)
    (hJh : J ∉ (AtanCert.atan k).hard) :
    GoodAt (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35) := by
  obtain ⟨h, -⟩ := AtanCert.atan_spec k hk
  rw [← lane_eq h]
  set V := Real.arctan ((AtanCert.atan k).G.Cn0 / (AtanCert.atan k).G.A +
    J * ((AtanCert.atan k).G.Un / ((AtanCert.atan k).G.A * 2 ^ (AtanCert.atan k).G.L)))
  have hp : 0 < V := by
    refine Real.arctan_pos.2 ?_
    rw [lane_eq h]; positivity
  unfold GoodAt Mathri.TMD.atanfB; rw [abs_of_pos hp]
  refine RegionA.good h.ok h.pt (atan_enc0 k hk) (by rw [h.lanes]; exact hJ) hJh (by positivity)
    (le_of_eq (by rw [h.K, h.M]; push_cast; ring)) (le_of_eq (by rw [h.Kx, h.Mx]; push_cast; ring)) ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hp]

/-- **A hard case**, from its lane checked with no margin. -/
theorem round_atan_region {k : ℕ} (hk : k ≤ 37) {J dd N : ℕ} (hJ : J < 2 ^ 23)
    (hh : (AtanCert.atan k).hardOK J dd N = true) :
    Model.roundAt fmt (Real.arctan (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 35)) =
      N * 2 ^ ulpE (((AtanCert.atan k).C.E : ℤ) - 151 + dd) := by
  obtain ⟨h, -⟩ := AtanCert.atan_spec k hk
  rw [← lane_eq h]
  exact RegionA.round h.ok (atan_enc0 k hk) (by rw [h.lanes]; exact hJ) hh

end Mathri.Atan.F32.CR
