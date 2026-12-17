/-
`F` of the accurate path of the correctly rounded binary64 `exp10m1` on `|x| < 1/32` against the
series: within four units below `2^128·(1 + s·he9(s) + z·ho9(s))` for `x > 0`, and between five
units and one unit below `2^128·(1 + s·he9(s) - z·ho9(s))` for `x < 0`, with `z = Zr/2^128`,
`s = z²` (`asF_mem`).
-/
module

public import Mathri.Exp10m1.F64.CR.AccSReal

@[expose] public section

namespace Mathri.Exp10m1

open Finset Mathri.Exp2
open Mathri.Atan (arcE arcM)

set_option exponentiation.threshold 2000

/-- The normalized intermediate values and their bounds, `ε = 2^-128`. -/
private theorem as_norm {w : ℕ} (hE2 : arcE w ≤ 1529) :
    let ε : ℝ := 1 / 2 ^ 128
    let z := zr w / 2 ^ 128
    let t := (asZ w : ℝ) / 2 ^ 128
    let u := (asU w : ℝ) / 2 ^ 128
    t ≤ z ∧ z - ε - 2 * ε * z ≤ t ∧ 0 ≤ t ∧ u ≤ t * t ∧ t * t - ε ≤ u ∧ 0 ≤ u ∧
      (asUe w : ℝ) / 2 ^ 128 ≤ u * ((a64Hor (asU w) asCe : ℕ) / 2 ^ 128) ∧
      u * ((a64Hor (asU w) asCe : ℕ) / 2 ^ 128) - ε ≤ (asUe w : ℝ) / 2 ^ 128 ∧
      (asZo w : ℝ) / 2 ^ 128 ≤ t * ((a64Hor (asU w) asCo : ℕ) / 2 ^ 128) ∧
      t * ((a64Hor (asU w) asCo : ℕ) / 2 ^ 128) - ε ≤ (asZo w : ℝ) / 2 ^ 128 := by
  intro ε z t u
  obtain ⟨z1, z2⟩ := asZ_mem hE2
  have h : (0 : ℝ) < 2 ^ 128 := by positivity
  have hc : ((2 ^ 128 : ℕ) : ℝ) = 2 ^ 128 := by norm_num
  obtain ⟨u1, u2⟩ := ndiv_mem (asZ w * asZ w) (2 ^ 128) (by positivity)
  obtain ⟨e1, e2⟩ := ndiv_mem (asU w * a64Hor (asU w) asCe) (2 ^ 128) (by positivity)
  obtain ⟨o1, o2⟩ := ndiv_mem (asZ w * a64Hor (asU w) asCo) (2 ^ 128) (by positivity)
  rw [hc, Nat.cast_mul] at u1 u2 e1 e2 o1 o2
  have hU : asU w = asZ w * asZ w / 2 ^ 128 := rfl
  have hUe : asUe w = asU w * a64Hor (asU w) asCe / 2 ^ 128 := rfl
  have hZo : asZo w = asZ w * a64Hor (asU w) asCo / 2 ^ 128 := rfl
  rw [← hU] at u1 u2
  rw [← hUe] at e1 e2
  rw [← hZo] at o1 o2
  have ht : t = (asZ w : ℝ) / 2 ^ 128 := rfl
  have hu : u = (asU w : ℝ) / 2 ^ 128 := rfl
  have hz : z = zr w / 2 ^ 128 := rfl
  refine ⟨?_, ?_, by positivity, ?_, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [ht, hz]; exact div_le_div_of_nonneg_right z1 h.le
  · rw [ht, hz, le_div_iff₀ h]
    have : (zr w / 2 ^ 128 - 1 / 2 ^ 128 - 2 * (1 / 2 ^ 128) * (zr w / 2 ^ 128)) * 2 ^ 128 =
        zr w - 1 - zr w / 2 ^ 127 := by field_simp
    rw [this]; exact z2
  · rw [hu, ht, div_le_iff₀ h]
    have : (asZ w : ℝ) / 2 ^ 128 * ((asZ w : ℝ) / 2 ^ 128) * 2 ^ 128 = (asZ w : ℝ) * asZ w / 2 ^ 128 := by
      field_simp
    rw [this]; exact u1
  · rw [hu, ht, le_div_iff₀ h]
    have : ((asZ w : ℝ) / 2 ^ 128 * ((asZ w : ℝ) / 2 ^ 128) - 1 / 2 ^ 128) * 2 ^ 128 =
        (asZ w : ℝ) * asZ w / 2 ^ 128 - 1 := by field_simp
    rw [this]; exact u2
  · rw [hu, div_le_iff₀ h]
    have : (asU w : ℝ) / 2 ^ 128 * ((a64Hor (asU w) asCe : ℕ) / 2 ^ 128) * 2 ^ 128 =
        (asU w : ℝ) * (a64Hor (asU w) asCe : ℕ) / 2 ^ 128 := by field_simp
    rw [this]; exact e1
  · rw [hu, le_div_iff₀ h]
    have : ((asU w : ℝ) / 2 ^ 128 * ((a64Hor (asU w) asCe : ℕ) / 2 ^ 128) - 1 / 2 ^ 128) * 2 ^ 128 =
        (asU w : ℝ) * (a64Hor (asU w) asCe : ℕ) / 2 ^ 128 - 1 := by field_simp
    rw [this]; exact e2
  · rw [ht, div_le_iff₀ h]
    have : (asZ w : ℝ) / 2 ^ 128 * ((a64Hor (asU w) asCo : ℕ) / 2 ^ 128) * 2 ^ 128 =
        (asZ w : ℝ) * (a64Hor (asU w) asCo : ℕ) / 2 ^ 128 := by field_simp
    rw [this]; exact o1
  · rw [ht, le_div_iff₀ h]
    have : ((asZ w : ℝ) / 2 ^ 128 * ((a64Hor (asU w) asCo : ℕ) / 2 ^ 128) - 1 / 2 ^ 128) * 2 ^ 128 =
        (asZ w : ℝ) * (a64Hor (asU w) asCo : ℕ) / 2 ^ 128 - 1 := by field_simp
    rw [this]; exact o2

/-- **`F` against the series.** -/
theorem asF_mem {w : ℕ} (hE2 : arcE w ≤ 1529) (hz : zr w ≤ 29 / 400 * 2 ^ 128) :
    let z := zr w / 2 ^ 128
    let s := z ^ 2
    (1 + s * he9 s + z * ho9 s - 4 / 2 ^ 128 ≤ (asF false w : ℝ) / 2 ^ 128 ∧
      (asF false w : ℝ) / 2 ^ 128 ≤ 1 + s * he9 s + z * ho9 s) ∧
    (1 + s * he9 s - z * ho9 s - 5 / 2 ^ 128 ≤ (asF true w : ℝ) / 2 ^ 128 ∧
      (asF true w : ℝ) / 2 ^ 128 ≤ 1 + s * he9 s - z * ho9 s - 1 / 2 ^ 128) := by
  intro z s
  obtain ⟨tz, tz2, t0, ut, ut2, u0, ue1, ue2, zo1, zo2⟩ := as_norm hE2
  change _ ≤ z at tz
  change z - 1 / 2 ^ 128 - 2 * (1 / 2 ^ 128) * z ≤ _ at tz2
  have hs : s = z * z := by show z ^ 2 = z * z; ring
  have hz1 : z ≤ 29 / 400 := by
    show zr w / 2 ^ 128 ≤ 29 / 400
    rw [div_le_iff₀ (by positivity)]; exact hz
  clear_value s z
  generalize hε : (1 : ℝ) / 2 ^ 128 = ε at *
  have hε0 : 0 < ε := by rw [← hε]; positivity
  have e4 : (4 : ℝ) / 2 ^ 128 = 4 * ε := by rw [← hε]; ring
  have e5 : (5 : ℝ) / 2 ^ 128 = 5 * ε := by rw [← hε]; ring
  have hU := asU_lt hE2
  obtain ⟨h1, h2, g1, g2⟩ := asHor_mem hU
  rw [e4] at h2 g2
  generalize ht : (asZ w : ℝ) / 2 ^ 128 = t at *
  generalize hu : (asU w : ℝ) / 2 ^ 128 = u at *
  generalize hh : ((a64Hor (asU w) asCe : ℕ) : ℝ) / 2 ^ 128 = h at *
  generalize hg : ((a64Hor (asU w) asCo : ℕ) : ℝ) / 2 ^ 128 = g at *
  -- `u ≤ s ≤ 1/190`, `s - u ≤ 7/6 ε`
  have hzt : z - t ≤ ε + 2 * ε * z := by linarith only [tz2]
  have hz0 : 0 ≤ z := t0.trans tz
  have hts : t * t ≤ s := by rw [hs]; exact mul_le_mul tz tz t0 hz0
  have hus : u ≤ s := ut.trans hts
  have hs0 : 0 ≤ s := by rw [hs]; exact mul_nonneg hz0 hz0
  have hs1 : s ≤ 1 / 190 := by rw [hs]; nlinarith only [hz1, hz0]
  have hsu' : s - u ≤ 7 / 6 * ε := by
    have e : s - t * t = (z - t) * (z + t) := by rw [hs]; ring
    have h3 : (z - t) * (z + t) ≤ (ε + 2 * ε * z) * (2 * z) :=
      mul_le_mul hzt (by linarith only [tz] : z + t ≤ 2 * z) (by linarith only [t0, tz]) (by positivity)
    have h4 : (ε + 2 * ε * z) * (2 * z) ≤ ε * (1 / 6) := by
      have : (1 + 2 * z) * (2 * z) ≤ 1 / 6 := by nlinarith only [hz1, hz0]
      nlinarith only [this, hε0]
    linarith only [e, h3, h4, ut2]
  obtain ⟨he1, he2⟩ := he9_lip u0 hus hs1
  obtain ⟨ho1, ho2⟩ := ho9_lip u0 hus hs1
  obtain ⟨-, hm2⟩ := he9_mem hs0 hs1
  obtain ⟨-, om2⟩ := ho9_mem hs0 hs1
  obtain ⟨hu1, -⟩ := he9_mem u0 (hus.trans hs1)
  obtain ⟨ou1, -⟩ := ho9_mem u0 (hus.trans hs1)
  have hu1' : u ≤ 1 / 190 := hus.trans hs1
  generalize hue : (asUe w : ℝ) / 2 ^ 128 = ue at *
  generalize hzo : (asZo w : ℝ) / 2 ^ 128 = zo at *
  -- the even part
  have E1 : ue ≤ s * he9 s := by
    have a := mul_le_mul_of_nonneg_left h1 u0
    have b := mul_le_mul hus he1 (by linarith only [hu1]) hs0
    linarith only [ue1, a, b]
  have E2 : s * he9 s - 5 / 4 * ε ≤ ue := by
    have a := mul_le_mul_of_nonneg_left h2 u0
    have b : s * he9 s - u * he9 u = (s - u) * he9 s + u * (he9 s - he9 u) := by ring
    have c1 := mul_le_mul_of_nonneg_left hm2 (by linarith only [hus] : (0 : ℝ) ≤ s - u)
    have c2 := mul_le_mul_of_nonneg_left he2 u0
    have c3 : (s - u) * (1 / 6 + 1 / 1000) ≤ 7 / 6 * ε * (1 / 6 + 1 / 1000) :=
      mul_le_mul_of_nonneg_right hsu' (by norm_num)
    have c4 : u * ((s - u) / 100) ≤ 1 / 190 * (7 / 6 * ε / 100) :=
      mul_le_mul hu1' (by linarith only [hsu']) (by linarith only [hus]) (by norm_num)
    have c5 : u * (4 * ε) ≤ 1 / 190 * (4 * ε) := mul_le_mul_of_nonneg_right hu1' (by positivity)
    linarith only [ue2, a, b, c1, c2, c3, c4, c5, hε0]
  -- the odd part
  have O1 : zo ≤ z * ho9 s := by
    have a := mul_le_mul_of_nonneg_left g1 t0
    have b := mul_le_mul tz ho1 (by linarith only [ou1]) hz0
    linarith only [zo1, a, b]
  have O2 : z * ho9 s - 2 * ε ≤ zo := by
    have a := mul_le_mul_of_nonneg_left g2 t0
    have b : z * ho9 s - t * ho9 u = (z - t) * ho9 s + t * (ho9 s - ho9 u) := by ring
    have c1 := mul_le_mul_of_nonneg_left om2 (by linarith only [tz] : (0 : ℝ) ≤ z - t)
    have c2 := mul_le_mul_of_nonneg_left ho2 t0
    have c3 : (z - t) * (1 / 2 + 1 / 1000) ≤ (ε + 2 * ε * (29 / 400)) * (1 / 2 + 1 / 1000) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      have : 2 * ε * z ≤ 2 * ε * (29 / 400) := mul_le_mul_of_nonneg_left hz1 (by positivity)
      linarith only [hzt, this]
    have c4 : t * ((s - u) / 20) ≤ 29 / 400 * (7 / 6 * ε / 20) :=
      mul_le_mul (tz.trans hz1) (by linarith only [hsu']) (by linarith only [hus]) (by norm_num)
    have c5 : t * (4 * ε) ≤ 29 / 400 * (4 * ε) := mul_le_mul_of_nonneg_right (tz.trans hz1) (by positivity)
    linarith only [zo2, a, b, c1, c2, c3, c4, c5, hε0]
  -- assemble
  have hF0 : (asF false w : ℝ) / 2 ^ 128 = 1 + ue + zo := by
    rw [← hue, ← hzo]
    unfold asF; simp only [Bool.false_eq_true, ite_false]; push_cast
    field_simp; norm_num
  have hzo' : asZo w + 3 ≤ 2 ^ 128 + asUe w := by
    have : zo ≤ 1 / 2 := by nlinarith only [O1, hz1, om2, hz0]
    rw [← hzo, div_le_iff₀ (by positivity)] at this
    have : asZo w ≤ 2 ^ 127 := by exact_mod_cast (show (asZo w : ℝ) ≤ 2 ^ 127 by linarith only [this])
    omega
  have hF1 : (asF true w : ℝ) / 2 ^ 128 = 1 + ue - zo - 3 * ε := by
    rw [← hue, ← hzo, ← hε]
    unfold asF; simp only [ite_true]
    rw [Nat.cast_sub hzo']; push_cast
    field_simp; ring
  rw [hF0, hF1, e4, e5]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [E2, O2, hε0]
  · linarith only [E1, O1]
  · linarith only [E2, O1, hε0]
  · linarith only [E1, O2, hε0]

end Mathri.Exp10m1
