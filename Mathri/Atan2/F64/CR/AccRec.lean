/-
The reciprocal of the binary64 `atan2` accurate path: five Newton steps `R ← R·(2F - D·R/F)/F`
from the seed `RD` bring `R·D/F²` within `2^-252` of `1` (`bRec_iter`), and
`r = Y1·R/2^263` is then within `ρ·9 + 1` of `ρ·F`, `ρ = Y1/X1` (`bR_spec`). As
`Mathri.Atan.arcR_spec`, at `F = 2^254`.
-/
module

public import Mathri.Atan2.F64.CR.AccInst
public import Mathri.Atan.F64.CR.AccThetaRec

@[expose] public section

namespace Mathri.Atan2

open Mathri.Atan (nd_le2 nd_gt2 rec_step_real)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- A Newton step: `|R'·D/F² - 1| ≤ ε'` from `|R·D/F² - 1| ≤ ε`, `ε² + 2/F ≤ ε'`. -/
private theorem b_rec_step {Dd R : ℕ} (hD : Dd ≤ 2 ^ 254) {ε ε' : ℝ} (hε1 : ε ≤ 1 / 2)
    (hε' : ε ^ 2 + 2 / 2 ^ 254 ≤ ε')
    (h : |(R : ℝ) * Dd / ((2 : ℝ) ^ 254) ^ 2 - 1| ≤ ε) :
    |(bRecStep Dd R : ℝ) * Dd / ((2 : ℝ) ^ 254) ^ 2 - 1| ≤ ε' := by
  have hF : (0 : ℝ) < 2 ^ 254 := by positivity
  have ha1 := nd_le2 (Dd * R) 254
  have ha2 := nd_gt2 (Dd * R) 254
  rw [Nat.cast_mul] at ha1 ha2
  have hDR : (Dd : ℝ) * R ≤ 3 / 2 * ((2 : ℝ) ^ 254) ^ 2 := by
    have := (abs_le.mp h).2
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at this
    linarith only [this, hε1]
  have hale : Dd * R / 2 ^ 254 ≤ 2 * 2 ^ 254 := by
    have : ((Dd * R / 2 ^ 254 : ℕ) : ℝ) ≤ 2 * 2 ^ 254 := by
      have h2 : ((Dd * R / 2 ^ 254 : ℕ) : ℝ) * 2 ^ 254 ≤ 2 * 2 ^ 254 * 2 ^ 254 := by
        nlinarith only [ha1, hDR, hF]
      exact le_of_mul_le_mul_right h2 hF
    exact_mod_cast this
  unfold bRecStep
  have hc1 := nd_le2 (R * (2 * bF - Dd * R / bF)) 254
  have hc2 := nd_gt2 (R * (2 * bF - Dd * R / bF)) 254
  have hcast : ((2 * bF : ℕ) : ℝ) = 2 * 2 ^ 254 := by rw [Nat.cast_mul, Nat.cast_pow]; norm_num
  rw [Nat.cast_mul, Nat.cast_sub (hale : Dd * R / bF ≤ 2 * bF), hcast] at hc1 hc2
  exact le_trans (rec_step_real hF (Nat.cast_nonneg _)
    (by exact_mod_cast hD) ha1 ha2 hc1 hc2 h hε1) hε'

/-- The seed `RD[i]·2^242` of `D ∈ [2^252, 2^254)`, `i = D/2^244`, is within `1/500`. -/
private theorem b_rec_seed {D : A2AccData} (hD : A2AccInst D) {Dd : ℕ} (h1 : 2 ^ 252 ≤ Dd)
    (h2 : Dd < 2 ^ 254) :
    |((D.RD.getD (Dd / 2 ^ 244 % 1024) 0 * 2 ^ 242 : ℕ) : ℝ) * Dd / ((2 : ℝ) ^ 254) ^ 2 - 1| ≤
      1 / 500 := by
  have hi1 : 256 ≤ Dd / 2 ^ 244 := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have hi2 : Dd / 2 ^ 244 < 1024 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  have hmod : Dd / 2 ^ 244 % 1024 = Dd / 2 ^ 244 := Nat.mod_eq_of_lt hi2
  rw [hmod]
  have hr := hD.rd _ hi1 hi2
  have hl := nd_le2 Dd 244
  have hh := nd_gt2 Dd 244
  generalize Dd / 2 ^ 244 = i at hr hl hh
  generalize D.RD.getD i 0 = q at hr
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have e : ((q * 2 ^ 242 : ℕ) : ℝ) * Dd / ((2 : ℝ) ^ 254) ^ 2 - 1 =
      (q * ((Dd : ℝ) / 2 ^ 244 / 1024) - 2 ^ 12) / 2 ^ 12 := by
    push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12), div_le_iff₀ (by positivity),
    abs_le]
  have hS : (0 : ℝ) < 2 ^ 244 := by positivity
  have hl' : (i : ℝ) / 1024 ≤ (Dd : ℝ) / 2 ^ 244 / 1024 := by
    rw [div_le_div_iff_of_pos_right (by norm_num), le_div_iff₀ hS]; exact hl
  have hh' : (Dd : ℝ) / 2 ^ 244 / 1024 ≤ (i + 1) / 1024 := by
    rw [div_le_div_iff_of_pos_right (by norm_num), div_le_iff₀ hS]; linarith only [hh]
  have m1 := mul_le_mul_of_nonneg_left hl' hq0
  have m2 := mul_le_mul_of_nonneg_left hh' hq0
  constructor <;> linarith only [m1, m2, hr.1, hr.2]

/-- Five Newton steps: `R·D/F²` within `2^-252` of `1`. -/
private theorem bRec_iter {D : A2AccData} (hD : A2AccInst D) {Dd : ℕ} (h1 : 2 ^ 252 ≤ Dd)
    (h2 : Dd < 2 ^ 254) :
    |((bRec D Dd : ℕ) : ℝ) * Dd / ((2 : ℝ) ^ 254) ^ 2 - 1| ≤ 1 / 2 ^ 252 := by
  have h0 := b_rec_seed hD h1 h2
  unfold bRec
  generalize D.RD.getD (Dd / 2 ^ 244 % 1024) 0 * 2 ^ 242 = R0 at h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hD' : Dd ≤ 2 ^ 254 := h2.le
  have s1 := b_rec_step (ε' := 1 / 249000) hD' (by norm_num) (by norm_num) h0
  have s2 := b_rec_step (ε' := 1 / (59 * 10 ^ 9)) hD' (by norm_num) (by norm_num) s1
  have s3 := b_rec_step (ε' := 1 / (34 * 10 ^ 20)) hD' (by norm_num) (by norm_num) s2
  have s4 := b_rec_step (ε' := 1 / 10 ^ 43) hD' (by norm_num) (by norm_num) s3
  exact b_rec_step hD' (by norm_num) (by norm_num) s4

/-- `r = Y1·R/2^263` within `ρ·9 + 1` of `ρ·F`, `ρ = Y1/X1`. -/
theorem bR_spec {D : A2AccData} (hD : A2AccInst D) {X1 : ℕ} (h1 : 2 ^ 261 ≤ X1)
    (h2 : X1 < 2 ^ 263) (Y1 : ℕ) :
    |((Y1 * bRec D (X1 / 2 ^ 9) / 2 ^ 263 : ℕ) : ℝ) - (Y1 : ℝ) / X1 * 2 ^ 254| ≤
      (Y1 : ℝ) / X1 * 9 + 1 := by
  have hd1 : 2 ^ 252 ≤ X1 / 2 ^ 9 := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have hd2 : X1 / 2 ^ 9 < 2 ^ 254 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  have hR := bRec_iter hD hd1 hd2
  have hl := nd_le2 X1 9
  have hh := nd_gt2 X1 9
  have hd1' : (2 : ℝ) ^ 252 ≤ (X1 / 2 ^ 9 : ℕ) := by exact_mod_cast hd1
  generalize X1 / 2 ^ 9 = Dd at hR hl hh hd1' ⊢
  generalize bRec D Dd = R at hR ⊢
  have hr1 := nd_le2 (Y1 * R) 263
  have hr2 := nd_gt2 (Y1 * R) 263
  rw [Nat.cast_mul] at hr1 hr2
  generalize ((Y1 * R / 2 ^ 263 : ℕ) : ℝ) = r at hr1 hr2 ⊢
  have hX1 : (0 : ℝ) < X1 := by
    have : 0 < X1 := by omega
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ Y1 := Nat.cast_nonneg _
  generalize (R : ℝ) = R at *
  generalize (Dd : ℝ) = Dd at *
  generalize (X1 : ℝ) = X at *
  generalize (Y1 : ℝ) = Y at *
  have hF : (0 : ℝ) < 2 ^ 254 := by positivity
  have hε : (1 : ℝ) / 2 ^ 252 = 4 / 2 ^ 254 := by norm_num
  rw [hε] at hR
  generalize hFF : (2 : ℝ) ^ 254 = F at *
  have h4 : (2 : ℝ) ^ 252 = F / 4 := by rw [← hFF]; norm_num
  rw [h4] at hd1'
  have h263 : (2 : ℝ) ^ 263 = F * 2 ^ 9 := by rw [← hFF]; norm_num
  rw [h263] at hr1 hr2
  -- `e = R·Dd/F²`
  have he := abs_le.mp hR
  have hF2 : 0 < F ^ 2 := by positivity
  have he1 : F ^ 2 - 4 * F ≤ R * Dd := by
    have := he.1
    rw [le_sub_iff_add_le, le_div_iff₀ hF2] at this
    have e2 : (-(4 / F) + 1) * F ^ 2 = F ^ 2 - 4 * F := by field_simp; ring
    linarith only [this, e2]
  have he2 : R * Dd ≤ F ^ 2 + 4 * F := by
    have := he.2
    rw [sub_le_iff_le_add, div_le_iff₀ hF2] at this
    have e2 : (4 / F + 1) * F ^ 2 = F ^ 2 + 4 * F := by field_simp; ring
    linarith only [this, e2]
  have hF8 : 16 ≤ F := by rw [← hFF]; norm_num
  have hR5 : R ≤ 5 * F := by
    have m := mul_le_mul_of_nonneg_left hd1' hR0
    have m2 : 16 * F ≤ F * F := mul_le_mul_of_nonneg_right hF8 hF.le
    have : F * R ≤ F * (5 * F) := by
      have e3 : R * (F / 4) * 4 = F * R := by ring
      nlinarith only [m, he2, m2, e3]
    exact le_of_mul_le_mul_left this hF
  have hP1 : 2 ^ 9 * (F ^ 2 - 4 * F) ≤ X * R := by
    have := mul_le_mul_of_nonneg_right hl hR0
    linarith only [this, he1]
  have hP2 : X * R ≤ 2 ^ 9 * (F ^ 2 + 4 * F + 5 * F) := by
    have := mul_le_mul_of_nonneg_right hh.le hR0
    linarith only [this, he2, hR5]
  obtain ⟨ρ, rfl⟩ : ∃ ρ, Y = ρ * X := ⟨Y / X, by field_simp⟩
  have hρ : 0 ≤ ρ := by
    by_contra hn
    have : ρ * X < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hX1
    linarith only [this, hY0]
  rw [mul_div_assoc, div_self hX1.ne', mul_one]
  have m1 := mul_le_mul_of_nonneg_left hP1 hρ
  have m2 := mul_le_mul_of_nonneg_left hP2 hρ
  have hF9 : 0 < F * 2 ^ 9 := by positivity
  have hu : r * (F * 2 ^ 9) ≤ (ρ * (F + 9)) * (F * 2 ^ 9) := by
    nlinarith only [hr1, m2]
  have hl' : (ρ * (F - 4) - 1) * (F * 2 ^ 9) < r * (F * 2 ^ 9) := by
    nlinarith only [hr2, m1]
  have hu' := le_of_mul_le_mul_right hu hF9
  have hl'' := lt_of_mul_lt_mul_right hl' hF9.le
  rw [abs_le]
  constructor <;> nlinarith only [hu', hl'', hρ, hF]

end Mathri.Atan2
