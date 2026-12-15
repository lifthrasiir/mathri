/-
**`atan_in`, `asin_in` and `acos_in` enclose strictly** (`Mathri.F64.EnclX`), from their promises
(`AtanSpec64In`, `AsinSpec64In`, `AcosSpec64In`, enclosures):

* `atan`: on every finite `x` but `±2^-1074`. Below `2^-27` `atan x` rounds to nearest to `x` and
  is not `x`; from `2^54` up it lies strictly between `RN(π/2)` and its successor (`pi2_ne`);
  between, the axiom `Mathri.TMD.atan_in_tmd` keeps every binary64 away. At `±2^-1074`,
  `|atan x| < 2^-1074` and the promise does not give the sign of the zero end.
* `asin`: on `[-1, 1]`. Below `2^-26` `asin x` rounds to nearest to `x` and is not `x`; at `±1`
  it is `±π/2`; between, the axiom `Mathri.TMD.asin_in_tmd`.
* `acos`: on `[-1, 1)`, under the axiom `Mathri.TMD.acos_in_tmd`, with `acos x ≥ 2^-27`. At `1`,
  `acos 1 = 0`, the promise does not state `[0, 0]`.

A zero `x` gives `[x, x]` for `atan` and `asin`, which their promises state.
-/
module

public import Mathri.Atan.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.Atan.F64.IN.TMD
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Real.ArcTiny
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **Strictly above `π/2 - 2^-54` and up to `π/2`, no binary64**: the values lie strictly between
`RN(π/2) = 7074237752028440·2^-52` and its successor. -/
theorem pi2_ne {v : ℝ} (h1 : Real.pi / 2 - 1 / 2 ^ 54 < v) (h2 : v ≤ Real.pi / 2) :
    ∀ z : Binary64, Fin64 z → val z ≠ v := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  refine ne_of_gap (a := (7074237752028440 : ℤ) * 2 ^ (-52 : ℤ)) (E := 0)
    (onGrid_of_int _ _ (by norm_num) (by norm_num)) (by rw [zpow_neg]; norm_num) ?_ ?_
  · rw [zpow_neg]; norm_num; linarith only [hp1, h1]
  · rw [zpow_neg]; norm_num; linarith only [hp2, h2]

/-- At a zero, `[x, x]` encloses `g 0 = 0` strictly. -/
private theorem zero_enclX {g : ℝ → ℝ} (hg : g 0 = 0) {x lo hi : Binary64} (h0 : val x = 0)
    (he : (lo, hi) = (x, x)) (h : Encl lo hi (g (val x))) : EnclX lo hi (g (val x)) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [h0, hg] at h ⊢
  exact ⟨h, fun hne => absurd rfl hne, fun hv => absurd hv (lt_irrefl 0),
    fun hv => absurd hv (lt_irrefl 0)⟩

/-- `|atan t| ≥ 2^-28` for `|t| ≥ 2^-27`. -/
private theorem abs_arctan_ge {t : ℝ} (h : 1 / 2 ^ 27 ≤ |t|) : 1 / 2 ^ 28 ≤ |Real.arctan t| := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact (arc_atan_lb h).trans (le_abs_self _)
  · rw [abs_of_neg h0] at h
    have := arc_atan_lb h
    rw [Real.arctan_neg] at this
    exact this.trans (neg_le_abs _)

/-- From `2^54` up, `atan t` lies strictly above `π/2 - 2^-54`. -/
private theorem arctan_big {t : ℝ} (h : 2 ^ 54 ≤ t) :
    Real.pi / 2 - 1 / 2 ^ 54 < Real.arctan t ∧ Real.arctan t ≤ Real.pi / 2 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h
  have e := Real.arctan_inv_of_pos ht
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have h1 := Real.arctan_lt_self hi
  have h2 : t⁻¹ ≤ 1 / 2 ^ 54 := by rw [one_div]; exact inv_anti₀ (by norm_num) h
  have h3 : 0 < Real.arctan t⁻¹ := Real.arctan_pos.2 hi
  constructor <;> linarith only [e, h1, h2, h3]

/-- **`atan_in` encloses `atan x` strictly** on every finite `x` but `±2^-1074`. -/
theorem atan_strict {f : Binary64 → Binary64 × Binary64} (h : AtanSpec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : |val x| ≠ 2 ^ (-1074 : ℤ)) :
    EnclX (f x).1 (f x).2 (Real.arctan (val x)) := by
  by_cases h0 : val x = 0
  · exact zero_enclX Real.arctan_zero h0 (h.2.2.2.2 x hx h0) (h.1 x hx)
  refine enclX_of_ne (h.1 x hx) ?_ ?_
  · by_cases ht : |val x| ≤ 1 / 2 ^ 27
    · refine ne_of_rn (fk_rn_tiny (onGrid_val hx) h0 (fk_atan_small ht)) ?_
      rcases lt_or_gt_of_ne h0 with hn | hp
      · exact (Real.self_lt_arctan hn).ne'
      · exact (Real.arctan_lt_self hp).ne
    by_cases hb : 2 ^ 54 ≤ |val x|
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · rw [abs_of_neg hn] at hb
        obtain ⟨b1, b2⟩ := arctan_big hb
        have := ne_neg (pi2_ne b1 b2)
        rwa [Real.arctan_neg, neg_neg] at this
      · rw [abs_of_pos hp] at hb
        obtain ⟨b1, b2⟩ := arctan_big hb
        exact pi2_ne b1 b2
    · intro z hz e
      have := Mathri.TMD.atan_in_tmd x hx (not_le.1 ht).le (not_le.1 hb) z hz
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by positivity))
  · by_cases ht : |val x| ≤ 1 / 2 ^ 27
    · have h2 := abs_ge_two_of_grid (onGrid_val hx) h0 hd
      have hs := fk_atan_small ht
      have hd' := abs_sub_abs_le_abs_sub (val x) (Real.arctan (val x))
      rw [abs_sub_comm] at hd'
      have e : (2 : ℝ) ^ (-1073 : ℤ) = 2 * 2 ^ (-1074 : ℤ) := by
        rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [e] at h2
      have hp := two_zpow_pos (-1074)
      linarith only [h2, hs, hd', hp]
    · refine le_trans ?_ (abs_arctan_ge (not_le.1 ht).le)
      rw [zpow_neg]; norm_num

/-- `acos t ≥ 2^-27` for `t ≤ 1 - 2^-53`: `1 - θ²/2 ≤ cos θ`. -/
private theorem arccos_ge_of_le {t : ℝ} (ht : t ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 27 ≤ Real.arccos t := by
  by_contra h
  rw [not_le] at h
  have h0 := Real.arccos_nonneg t
  rcases lt_or_ge t (-1) with hn | hn
  · rw [Real.arccos_of_le_neg_one hn.le] at h
    linarith only [h, Real.pi_gt_three]
  · have hc := Real.one_sub_sq_div_two_le_cos (x := Real.arccos t)
    rw [Real.cos_arccos hn (by linarith only [ht])] at hc
    have hsq : Real.arccos t ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
      rw [sq]; exact mul_le_mul h.le h.le h0 (by norm_num)
    linarith only [hc, hsq, ht]

/-- **`acos_in` encloses `acos x` strictly** on every finite `x` of `[-1, 1)`. -/
theorem acos_strict {f : Binary64 → Binary64 × Binary64} (h : AcosSpec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : |val x| ≤ 1 ∧ val x ≠ 1) :
    EnclX (f x).1 (f x).2 (Real.arccos (val x)) := by
  refine enclX_of_ne (h.1 x hx hd.1) (fun z hz e => ?_) ?_
  · have := Mathri.TMD.acos_in_tmd x hx hd.1 hd.2 z hz
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  · have h1 : val x ≤ 1 - 1 / 2 ^ 53 := by
      rcases grid_near_one (onGrid_val hx) hd.2 with hg | hg
      · have := (abs_le.1 hd.1).2
        rw [zpow_neg] at hg; norm_num at hg; linarith only [hg, this]
      · rw [zpow_neg] at hg; norm_num at hg ⊢; linarith only [hg]
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    refine le_trans ?_ (arccos_ge_of_le h1)
    rw [zpow_neg]; norm_num

/-- `asin t - t` has the sign of `t` for `0 < |t| < 2^-12`. -/
private theorem arcsin_ne_self {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 1 / 4096) : Real.arcsin t ≠ t := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h1
    have := (Mathri.Real.arcsin_tiny (neg_pos.2 hn) h1).1
    rw [Real.arcsin_neg] at this
    exact (by linarith only [this] : Real.arcsin t < t).ne
  · rw [abs_of_pos hp] at h1
    exact (Mathri.Real.arcsin_tiny hp h1).1.ne'

/-- **`asin_in` encloses `asin x` strictly** on every finite `x` of `[-1, 1]`. -/
theorem asin_strict {f : Binary64 → Binary64 × Binary64} (h : AsinSpec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : |val x| ≤ 1) :
    EnclX (f x).1 (f x).2 (Real.arcsin (val x)) := by
  by_cases h0 : val x = 0
  · exact zero_enclX Real.arcsin_zero h0 (h.2.2 x hx h0) (h.1 x hx hd)
  have hx1 := abs_le.1 hd
  refine enclX_of_ne (h.1 x hx hd) ?_ ?_
  · by_cases h1 : |val x| = 1
    · have hpi := Real.pi_pos
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h1 with e | e
      · rw [e, Real.arcsin_one]
        exact pi2_ne (by linarith only) le_rfl
      · rw [e, Real.arcsin_neg_one]
        exact ne_neg (pi2_ne (by linarith only) le_rfl)
    by_cases ht : |val x| ≤ 1 / 2 ^ 26
    · exact ne_of_rn (fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small ht))
        (arcsin_ne_self h0 (ht.trans_lt (by norm_num)))
    · intro z hz e
      have := Mathri.TMD.asin_in_tmd x hx (not_le.1 ht).le (lt_of_le_of_ne hd h1) z hz
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by positivity))
  · refine (abs_ge_of_grid (onGrid_val hx) h0).trans ?_
    have := Real.abs_sin_le_abs (x := Real.arcsin (val x))
    rwa [Real.sin_arcsin hx1.1 hx1.2] at this

end Mathri.Atan
