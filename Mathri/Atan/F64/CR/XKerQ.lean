/-
The quotient of the extended binary64 `atan_cr` core with FMA (`Mathri.Atan.a64KX`) on real
numbers: `H = n/D`, `D = 1 + a·t ≥ 1`, from `dh = RN(D)`, `dl = RN(D - dh)`, `zh = RN(n/dh)`,
`R = RN(1/dh)` and `zl = RN(R·RN(RN(n - zh·dh) - RN(zh·dl)))`:

* `zh` is within `2^-50·|H|` of `H` (`kx_zh`);
* `zh + zl` is within `2^-97·|H|` of `H` (`kx_quot`): with `ρ = n - zh·D`, `H = zh + ρ/D`, the
  residual `r` is within `2^-100·|H|·D` of `ρ` and `R·D` within `2^-50` of `1`.

Every rounding is `|x - z| ≤ 2^-53·|z| + 2^-200` (`Mathri.F64.weaken_η`).
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The denominator: `g = D/dh` within `2^-51` of `1`, `D ≤ 2·dh`. -/
private theorem kx_den {D dh : ℝ} (hD1 : 1 ≤ D) (hdh1 : 1 ≤ dh)
    (ed : |dh - D| ≤ 1 / 9007199254740992 * |D| + 1 / 2 ^ 200) :
    D ≤ 2 * dh ∧ |D / dh - 1| ≤ 1 / 2 ^ 51 := by
  rw [abs_of_pos (show (0 : ℝ) < D by linarith only [hD1])] at ed
  obtain ⟨e1, e2⟩ := abs_le.1 ed
  have hdh0 : 0 < dh := by linarith only [hdh1]
  have h2 : D ≤ 2 * dh := by linarith only [e1, hD1]
  refine ⟨h2, ?_⟩
  rw [show D / dh - 1 = (D - dh) / dh by field_simp, abs_div, abs_of_pos hdh0,
    div_le_iff₀ hdh0]
  rw [abs_le]
  constructor <;> linarith only [e1, e2, h2, hD1, hdh1]

/-- **`zh` against `H = n/D`.** -/
theorem kx_zh {D n dh zh : ℝ} (hD1 : 1 ≤ D) (hdh1 : 1 ≤ dh)
    (ed : |dh - D| ≤ 1 / 9007199254740992 * |D| + 1 / 2 ^ 200)
    (ez : |zh - n / dh| ≤ 1 / 9007199254740992 * |n / dh| + 1 / 2 ^ 200) :
    |zh - n / D| ≤ |n / D| / 2 ^ 50 + 1 / 2 ^ 200 := by
  obtain ⟨-, hg⟩ := kx_den hD1 hdh1 ed
  have hD0 : 0 < D := by linarith only [hD1]
  have hdh0 : 0 < dh := by linarith only [hdh1]
  have e : n / dh = n / D * (D / dh) := by field_simp
  rw [e] at ez
  set H := n / D
  set g := D / dh
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have hHa := abs_nonneg H
  have hg0 : 0 ≤ g := by linarith only [g1]
  have hHg : |H * g| ≤ |H| * (1 + 1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hg0]
    exact mul_le_mul_of_nonneg_left (by linarith only [g2]) hHa
  have hd : |H * g - H| ≤ |H| / 2 ^ 51 := by
    rw [show H * g - H = H * (g - 1) by ring, abs_mul]
    have := mul_le_mul_of_nonneg_left hg hHa
    linarith only [this]
  rw [show zh - H = (zh - H * g) + (H * g - H) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [ez, hHg, hd, hHa]

set_option maxHeartbeats 400000 in
/-- The residual `r` against `ρ = n - zh·D`, divided by `D`: within `2^-100·|H|` of
`H - zh`. -/
private theorem kx_res {D n dh dl zh r1 q r : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ 2 ^ 17)
    (hdh1 : 1 ≤ dh) (hH2 : |n / D| ≤ 2)
    (ed : |dh - D| ≤ 1 / 9007199254740992 * |D| + 1 / 2 ^ 200)
    (edl : |dl - (D - dh)| ≤ 1 / 9007199254740992 * |D - dh| + 1 / 2 ^ 200)
    (ez : |zh - n / dh| ≤ 1 / 9007199254740992 * |n / dh| + 1 / 2 ^ 200)
    (e1 : |r1 - (n - zh * dh)| ≤ 1 / 9007199254740992 * |n - zh * dh| + 1 / 2 ^ 200)
    (eq : |q - zh * dl| ≤ 1 / 9007199254740992 * |zh * dl| + 1 / 2 ^ 200)
    (er : |r - (r1 - q)| ≤ 1 / 9007199254740992 * |r1 - q| + 1 / 2 ^ 200) :
    |r / D - (n / D - zh)| ≤ |n / D| / 2 ^ 100 + 1 / 2 ^ 170 := by
  have hzH := kx_zh hD1 hdh1 ed ez
  obtain ⟨h2D, -⟩ := kx_den hD1 hdh1 ed
  have hD0 : 0 < D := by linarith only [hD1]
  have hdh0 : 0 < dh := by linarith only [hdh1]
  rw [abs_of_pos hD0] at ed
  have hdh2 : dh ≤ 2 * D := by have := (abs_le.1 ed).2; linarith only [this, hD1]
  set H := n / D with hHd
  have hn : n = H * D := by rw [hHd]; field_simp
  have hHa := abs_nonneg H
  -- `|zh| ≤ 2|H| + 2^-200`
  have hzh : |zh| ≤ 2 * |H| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hzH; linarith only [this, hHa]
  -- `n - zh·dh`
  have hw : |n - zh * dh| ≤ 1 / 9007199254740992 * (|H| * D) + 2 * D / 2 ^ 200 := by
    have e : n - zh * dh = -(dh * (zh - n / dh)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hdh0]
    have k1 := mul_le_mul_of_nonneg_left ez hdh0.le
    have k2 : dh * |n / dh| = |H| * D := by
      rw [abs_div, abs_of_pos hdh0, hn, abs_mul, abs_of_pos hD0]; field_simp
    have k3 : dh / 2 ^ 200 ≤ 2 * D / 2 ^ 200 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith only [hdh2]
    nlinarith only [k1, k2, k3]
  -- `ε = dl - (D - dh)`, `|dl| ≤ D/2^51`
  have hε : |dl - (D - dh)| ≤ D / 2 ^ 105 + 2 / 2 ^ 200 := by
    have : |D - dh| ≤ 1 / 9007199254740992 * D + 1 / 2 ^ 200 := by rwa [abs_sub_comm]
    linarith only [edl, this, hD1]
  have hdl : |dl| ≤ D / 2 ^ 51 := by
    have := abs_le_of_sub hε
    have k : |D - dh| ≤ 1 / 9007199254740992 * D + 1 / 2 ^ 200 := by rwa [abs_sub_comm]
    linarith only [this, k, hD1]
  -- the products with `zh`
  have hzε : |zh * (dl - (D - dh))| ≤ |H| * D / 2 ^ 104 + 1 / 2 ^ 180 := by
    have k := pm hzh hε
    have k2 : (2 * |H| + 1 / 2 ^ 200) * (D / 2 ^ 105 + 2 / 2 ^ 200) ≤
        |H| * D / 2 ^ 104 + 1 / 2 ^ 180 := by
      nlinarith only [hHa, hH2, hD1, hD2]
    linarith only [k, k2]
  have hzd : |zh * dl| ≤ |H| * D / 2 ^ 50 + 1 / 2 ^ 180 := by
    have k := pm hzh hdl
    have k2 : (2 * |H| + 1 / 2 ^ 200) * (D / 2 ^ 51) ≤ |H| * D / 2 ^ 50 + 1 / 2 ^ 180 := by
      nlinarith only [hHa, hD1, hD2]
    linarith only [k, k2]
  -- `ρ = n - zh·D = D·(H - zh)`
  have hρ : |n - zh * D| ≤ |H| * D / 2 ^ 50 + D / 2 ^ 200 := by
    rw [show n - zh * D = D * (H - zh) by rw [hn]; ring, abs_mul, abs_of_pos hD0, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hzH hD0.le
    linarith only [this]
  -- `r1 - q = ρ - zh·ε + (r1 - (n - zh·dh)) - (q - zh·dl)`
  have hE : |r1 - q - (n - zh * D)| ≤ |H| * D / 2 ^ 101 + 1 / 2 ^ 175 := by
    have e : r1 - q - (n - zh * D) = (r1 - (n - zh * dh)) - (q - zh * dl) -
        zh * (dl - (D - dh)) := by ring
    rw [e]
    have k := abs_add_le (r1 - (n - zh * dh) - (q - zh * dl)) (-(zh * (dl - (D - dh))))
    rw [← sub_eq_add_neg, abs_neg] at k
    have k2 := abs_sub (r1 - (n - zh * dh)) (q - zh * dl)
    have hHD := mul_nonneg hHa hD0.le
    linarith only [k, k2, e1, eq, hzε, hzd, hw, hHD, hD2]
  have hr : |r - (n - zh * D)| ≤ |H| * D / 2 ^ 100 + 1 / 2 ^ 170 := by
    have k : |r1 - q| ≤ |H| * D / 2 ^ 49 + 1 / 2 ^ 170 := by
      have := abs_le_of_sub hE
      have hHD := mul_nonneg hHa hD0.le
      linarith only [this, hρ, hHD, hD2]
    rw [show r - (n - zh * D) = (r - (r1 - q)) + (r1 - q - (n - zh * D)) by ring]
    refine (abs_add_le _ _).trans ?_
    have hHD := mul_nonneg hHa hD0.le
    linarith only [er, k, hE, hHD]
  -- divided by `D`
  rw [show r / D - (H - zh) = (r - (n - zh * D)) / D by rw [hn]; field_simp, abs_div,
    abs_of_pos hD0, div_le_iff₀ hD0]
  have : 1 / 2 ^ 170 ≤ 1 / 2 ^ 170 * D := by linarith only [hD1]
  nlinarith only [hr, this]

set_option maxHeartbeats 400000 in
/-- **The quotient** `zh + zl` against `H = n/D`. -/
theorem kx_quot {D n dh dl zh R r1 q r zl : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ 2 ^ 17)
    (hdh1 : 1 ≤ dh) (hH2 : |n / D| ≤ 2)
    (ed : |dh - D| ≤ 1 / 9007199254740992 * |D| + 1 / 2 ^ 200)
    (edl : |dl - (D - dh)| ≤ 1 / 9007199254740992 * |D - dh| + 1 / 2 ^ 200)
    (ez : |zh - n / dh| ≤ 1 / 9007199254740992 * |n / dh| + 1 / 2 ^ 200)
    (eR : |R - 1 / dh| ≤ 1 / 9007199254740992 * |1 / dh| + 1 / 2 ^ 200)
    (e1 : |r1 - (n - zh * dh)| ≤ 1 / 9007199254740992 * |n - zh * dh| + 1 / 2 ^ 200)
    (eq : |q - zh * dl| ≤ 1 / 9007199254740992 * |zh * dl| + 1 / 2 ^ 200)
    (er : |r - (r1 - q)| ≤ 1 / 9007199254740992 * |r1 - q| + 1 / 2 ^ 200)
    (ezl : |zl - R * r| ≤ 1 / 9007199254740992 * |R * r| + 1 / 2 ^ 200) :
    |zh + zl - n / D| ≤ |n / D| / 2 ^ 97 + 1 / 2 ^ 160 := by
  have hzH := kx_zh hD1 hdh1 ed ez
  have hres := kx_res hD1 hD2 hdh1 hH2 ed edl ez e1 eq er
  obtain ⟨h2D, hg⟩ := kx_den hD1 hdh1 ed
  have hD0 : 0 < D := by linarith only [hD1]
  have hdh0 : 0 < dh := by linarith only [hdh1]
  set H := n / D with hHd
  have hHa := abs_nonneg H
  -- `R·D` within `2^-50` of `1`
  have hRD : |R * D - 1| ≤ 1 / 2 ^ 50 := by
    have e : R * D - 1 = (R - 1 / dh) * D + (D / dh - 1) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hD0]
    have k := mul_le_mul_of_nonneg_right eR hD0.le
    have k2 : |1 / dh| * D ≤ 2 := by
      rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ hdh0]
      exact h2D
    have k3 : 1 / 2 ^ 200 * D ≤ 1 / 2 ^ 183 := by linarith only [hD2]
    nlinarith only [k, k2, k3, hg]
  -- `zl` against `R·D·(r/D)`
  set ρ := H - zh with hρd
  set s := r / D with hsd
  have hRr : R * r = R * D * s := by rw [hsd]; field_simp
  rw [hRr] at ezl
  have hρa : |ρ| ≤ |H| / 2 ^ 50 + 1 / 2 ^ 200 := by rw [hρd, abs_sub_comm]; exact hzH
  have hs : |s| ≤ |H| / 2 ^ 49 + 1 / 2 ^ 169 := by
    have := abs_le_of_sub hres; linarith only [this, hρa, hHa]
  have hRD2 : |R * D| ≤ 2 := by have := abs_le_of_sub hRD; linarith only [this]
  have hRs : |R * D * s| ≤ |H| / 2 ^ 48 + 1 / 2 ^ 167 := by
    have := pm hRD2 hs; linarith only [this]
  -- `zh + zl - H = (zl - R·D·s) + R·D·(s - ρ) + (R·D - 1)·ρ`
  have e : zh + zl - H = (zl - R * D * s) + R * D * (s - ρ) + (R * D - 1) * ρ := by
    rw [hρd]; ring
  rw [e]
  have k1 := pm hRD2 hres
  have k2 := pm hRD hρa
  have k3 := abs_add_le (zl - R * D * s + R * D * (s - ρ)) ((R * D - 1) * ρ)
  have k4 := abs_add_le (zl - R * D * s) (R * D * (s - ρ))
  linarith only [ezl, hRs, hHa, k1, k2, k3, k4]

end Mathri.Atan
