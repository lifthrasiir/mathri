/-
The reciprocal of the binary64 `atan`/`asin`/`acos` accurate path: four Newton steps
`R ← R·(2F - D·R/F)/F` from the seed `RD` bring `R·D/F²` within `10^-43` of `1`, and
`r = Y1·R/2^199` is then within `ρ·(F/10^43 + 5) + 1` of `ρ·F`, `ρ = Y1/X1`.
-/
module

public import Mathri.Atan.F64.CR.AccThetaJ

@[expose] public section

namespace Mathri.Atan

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## A Newton step -/

/-- A Newton step on real numbers: `|e' - 1| ≤ (e - 1)² + 2/F` for `e = R·D/F²`, from the
truncations `a ≈ D·R/F` and `c ≈ R·(2F - a)/F`. -/
theorem rec_step_real {F R Dd a c ε : ℝ} (hF : 0 < F) (hD0 : 0 ≤ Dd) (hD : Dd ≤ F)
    (ha1 : a * F ≤ Dd * R) (ha2 : Dd * R < a * F + F)
    (hc1 : c * F ≤ R * (2 * F - a)) (hc2 : R * (2 * F - a) < c * F + F)
    (hε : |R * Dd / F ^ 2 - 1| ≤ ε) (hε1 : ε ≤ 1 / 2) :
    |c * Dd / F ^ 2 - 1| ≤ ε ^ 2 + 2 / F := by
  have hF3 : 0 < F ^ 3 := by positivity
  have hk1 : c * Dd / F ^ 2 ≤ R * Dd / F ^ 2 * (2 - a / F) := by
    have e : c * Dd / F ^ 2 - R * Dd / F ^ 2 * (2 - a / F) =
        (c * F - R * (2 * F - a)) * Dd / F ^ 3 := by
      field_simp
    have : (c * F - R * (2 * F - a)) * Dd / F ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc1]) hD0) hF3.le
    linarith only [e, this]
  have hk2 : R * Dd / F ^ 2 * (2 - a / F) - 1 / F ≤ c * Dd / F ^ 2 := by
    have e : c * Dd / F ^ 2 - R * Dd / F ^ 2 * (2 - a / F) + Dd / F ^ 2 =
        (c * F + F - R * (2 * F - a)) * Dd / F ^ 3 := by
      field_simp; ring
    have h0 : 0 ≤ (c * F + F - R * (2 * F - a)) * Dd / F ^ 3 :=
      div_nonneg (mul_nonneg (by linarith only [hc2]) hD0) hF3.le
    have h1 : Dd / F ^ 2 ≤ 1 / F := by
      rw [div_le_div_iff₀ (by positivity) hF]
      have : Dd * F ≤ F * F := mul_le_mul_of_nonneg_right hD hF.le
      linarith only [this]
    linarith only [e, h0, h1]
  have ht1 : a / F ≤ R * Dd / F ^ 2 := by
    have e : a / F - R * Dd / F ^ 2 = (a * F - Dd * R) / F ^ 2 := by field_simp
    have : (a * F - Dd * R) / F ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [ha1]) (by positivity)
    linarith only [e, this]
  have ht2 : R * Dd / F ^ 2 - 1 / F ≤ a / F := by
    have e : a / F - R * Dd / F ^ 2 + 1 / F = (a * F + F - Dd * R) / F ^ 2 := by
      field_simp; ring
    have : 0 ≤ (a * F + F - Dd * R) / F ^ 2 := div_nonneg (by linarith only [ha2]) (by positivity)
    linarith only [e, this]
  generalize R * Dd / F ^ 2 = e at *
  generalize a / F = t at *
  have he0 : 0 ≤ e := by have := abs_le.mp hε; linarith only [this.1, hε1]
  have he1 : e ≤ 3 / 2 := by have := abs_le.mp hε; linarith only [this.2, hε1]
  have hm1 : 0 ≤ e * (e - t) := mul_nonneg he0 (by linarith only [ht1])
  have hm2 : e * (e - t) ≤ e * (1 / F) := mul_le_mul_of_nonneg_left (by linarith only [ht2]) he0
  have hm3 : e * (1 / F) ≤ 3 / 2 * (1 / F) := mul_le_mul_of_nonneg_right he1 (by positivity)
  have hsq : (e - 1) ^ 2 ≤ ε ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hε 2
    rwa [sq_abs] at this
  have hF1 : 0 ≤ 1 / F := by positivity
  have key : e * (2 - t) - 1 = -(e - 1) ^ 2 + e * (e - t) := by ring
  rw [show 2 / F = 2 * (1 / F) by ring]
  generalize 1 / F = w at *
  generalize c * Dd / F ^ 2 = k at *
  rw [abs_le]
  constructor
  · linarith only [hk2, hsq, hm1, key, hF1]
  · linarith only [hk1, hm2, hm3, hF1, key, sq_nonneg (e - 1), sq_nonneg ε]

/-- A Newton step: `|R'·D/F² - 1| ≤ ε'` from `|R·D/F² - 1| ≤ ε`, `ε² + 2/F ≤ ε'`. -/
theorem rec_step {Dd R : ℕ} (hD : Dd ≤ 2 ^ 190) {ε ε' : ℝ} (hε1 : ε ≤ 1 / 2)
    (hε' : ε ^ 2 + 2 / 2 ^ 190 ≤ ε')
    (h : |(R : ℝ) * Dd / ((2 : ℝ) ^ 190) ^ 2 - 1| ≤ ε) :
    |(arcRecStep Dd R : ℝ) * Dd / ((2 : ℝ) ^ 190) ^ 2 - 1| ≤ ε' := by
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  have ha1 := nd_le2 (Dd * R) 190
  have ha2 := nd_gt2 (Dd * R) 190
  rw [Nat.cast_mul] at ha1 ha2
  have hDR : (Dd : ℝ) * R ≤ 3 / 2 * ((2 : ℝ) ^ 190) ^ 2 := by
    have := (abs_le.mp h).2
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at this
    linarith only [this, hε1]
  have hale : Dd * R / 2 ^ 190 ≤ 2 * 2 ^ 190 := by
    have : ((Dd * R / 2 ^ 190 : ℕ) : ℝ) ≤ 2 * 2 ^ 190 := by
      have h2 : ((Dd * R / 2 ^ 190 : ℕ) : ℝ) * 2 ^ 190 ≤ 2 * 2 ^ 190 * 2 ^ 190 := by
        nlinarith only [ha1, hDR, hF]
      exact le_of_mul_le_mul_right h2 hF
    exact_mod_cast this
  unfold arcRecStep
  have hc1 := nd_le2 (R * (2 * aF - Dd * R / aF)) 190
  have hc2 := nd_gt2 (R * (2 * aF - Dd * R / aF)) 190
  have hcast : ((2 * aF : ℕ) : ℝ) = 2 * 2 ^ 190 := by rw [Nat.cast_mul, Nat.cast_pow]; norm_num
  rw [Nat.cast_mul, Nat.cast_sub (hale : Dd * R / aF ≤ 2 * aF), hcast] at hc1 hc2
  refine le_trans (rec_step_real hF (Nat.cast_nonneg _)
    (by exact_mod_cast hD) ha1 ha2 hc1 hc2 h hε1) hε'

/-! ## The seed and the iteration -/

/-- The seed `RD[i]·2^178` of `D ∈ [2^188, 2^190)`, `i = D/2^180`, is within `1/500`. -/
theorem rec_seed {D : ArcAccData} (hD : ArcAccInst D) {Dd : ℕ} (h1 : 2 ^ 188 ≤ Dd)
    (h2 : Dd < 2 ^ 190) :
    |((D.RD.getD (Dd / 2 ^ 180 % 1024) 0 * 2 ^ 178 : ℕ) : ℝ) * Dd / ((2 : ℝ) ^ 190) ^ 2 - 1| ≤
      1 / 500 := by
  have hi1 : 256 ≤ Dd / 2 ^ 180 := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have hi2 : Dd / 2 ^ 180 < 1024 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  have hmod : Dd / 2 ^ 180 % 1024 = Dd / 2 ^ 180 := Nat.mod_eq_of_lt hi2
  rw [hmod]
  have hr := hD.rd _ hi1 hi2
  have hl := nd_le2 Dd 180
  have hh := nd_gt2 Dd 180
  generalize Dd / 2 ^ 180 = i at hr hl hh
  generalize D.RD.getD i 0 = q at hr
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have e : ((q * 2 ^ 178 : ℕ) : ℝ) * Dd / ((2 : ℝ) ^ 190) ^ 2 - 1 =
      (q * ((Dd : ℝ) / 2 ^ 180 / 1024) - 2 ^ 12) / 2 ^ 12 := by
    push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12), div_le_iff₀ (by positivity),
    abs_le]
  have hS : (0 : ℝ) < 2 ^ 180 := by positivity
  have hl' : (i : ℝ) / 1024 ≤ (Dd : ℝ) / 2 ^ 180 / 1024 := by
    rw [div_le_div_iff_of_pos_right (by norm_num), le_div_iff₀ hS]; exact hl
  have hh' : (Dd : ℝ) / 2 ^ 180 / 1024 ≤ (i + 1) / 1024 := by
    rw [div_le_div_iff_of_pos_right (by norm_num), div_le_iff₀ hS]; linarith only [hh]
  have m1 := mul_le_mul_of_nonneg_left hl' hq0
  have m2 := mul_le_mul_of_nonneg_left hh' hq0
  constructor <;> linarith only [m1, m2, hr.1, hr.2]

/-- Four Newton steps: `R·D/F²` within `10^-43` of `1`. -/
theorem rec_iter {D : ArcAccData} (hD : ArcAccInst D) {Dd : ℕ} (h1 : 2 ^ 188 ≤ Dd)
    (h2 : Dd < 2 ^ 190) :
    |(((arcRecStep Dd)^[4] (D.RD.getD (Dd / 2 ^ 180 % 1024) 0 * 2 ^ 178) : ℕ) : ℝ) * Dd /
      ((2 : ℝ) ^ 190) ^ 2 - 1| ≤ 1 / 10 ^ 43 := by
  have h0 := rec_seed hD h1 h2
  generalize D.RD.getD (Dd / 2 ^ 180 % 1024) 0 * 2 ^ 178 = R0 at h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hD' : Dd ≤ 2 ^ 190 := h2.le
  have s1 := rec_step (ε' := 1 / 249000) hD' (by norm_num) (by norm_num) h0
  have s2 := rec_step (ε' := 1 / (59 * 10 ^ 9)) hD' (by norm_num) (by norm_num) s1
  have s3 := rec_step (ε' := 1 / (34 * 10 ^ 20)) hD' (by norm_num) (by norm_num) s2
  exact rec_step hD' (by norm_num) (by norm_num) s3

/-! ## The quotient -/

/-- `r = Y1·R/2^199` within `ρ·(F/10^43 + 5) + 1` of `ρ·F`, `ρ = Y1/X1`. -/
theorem arcR_spec {D : ArcAccData} (hD : ArcAccInst D) {X1 : ℕ} (h1 : 2 ^ 197 ≤ X1)
    (h2 : X1 < 2 ^ 199) (Y1 : ℕ) :
    |((Y1 * (arcRecStep (X1 / 2 ^ 9))^[4]
        (D.RD.getD (X1 / 2 ^ 9 / 2 ^ 180 % 1024) 0 * 2 ^ 178) / 2 ^ 199 : ℕ) : ℝ) -
      (Y1 : ℝ) / X1 * 2 ^ 190| ≤ (Y1 : ℝ) / X1 * (2 ^ 190 / 10 ^ 43 + 5) + 1 := by
  have hd1 : 2 ^ 188 ≤ X1 / 2 ^ 9 := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have hd2 : X1 / 2 ^ 9 < 2 ^ 190 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  have hR := rec_iter hD hd1 hd2
  have hl := nd_le2 X1 9
  have hh := nd_gt2 X1 9
  have hd1' : (2 : ℝ) ^ 188 ≤ (X1 / 2 ^ 9 : ℕ) := by exact_mod_cast hd1
  generalize X1 / 2 ^ 9 = Dd at hR hl hh hd1' ⊢
  generalize (arcRecStep Dd)^[4] (D.RD.getD (Dd / 2 ^ 180 % 1024) 0 * 2 ^ 178) = R at hR ⊢
  have hr1 := nd_le2 (Y1 * R) 199
  have hr2 := nd_gt2 (Y1 * R) 199
  rw [Nat.cast_mul] at hr1 hr2
  generalize ((Y1 * R / 2 ^ 199 : ℕ) : ℝ) = r at hr1 hr2 ⊢
  have hX1 : (0 : ℝ) < X1 := by have : 0 < X1 := by omega
                                exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ Y1 := Nat.cast_nonneg _
  generalize (R : ℝ) = R at *
  generalize (Dd : ℝ) = Dd at *
  generalize (X1 : ℝ) = X at *
  generalize (Y1 : ℝ) = Y at *
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  generalize hFF : (2 : ℝ) ^ 190 = F at *
  have h4 : (2 : ℝ) ^ 188 = F / 4 := by rw [← hFF]; norm_num
  rw [h4] at hd1'
  have h199 : (2 : ℝ) ^ 199 = F * 2 ^ 9 := by rw [← hFF]; norm_num
  rw [h199] at hr1 hr2
  -- `e = R·Dd/F²`
  have he := abs_le.mp hR
  have hF2 : 0 < F ^ 2 := by positivity
  have he1 : F ^ 2 * (1 - 1 / 10 ^ 43) ≤ R * Dd := by
    have := he.1
    rw [le_sub_iff_add_le, le_div_iff₀ hF2] at this
    linarith only [this]
  have he2 : R * Dd ≤ F ^ 2 * (1 + 1 / 10 ^ 43) := by
    have := he.2
    rw [sub_le_iff_le_add, div_le_iff₀ hF2] at this
    linarith only [this]
  have hR5 : R ≤ 5 * F := by
    have m := mul_le_mul_of_nonneg_left hd1' hR0
    have : F * R ≤ F * (5 * F) := by nlinarith only [m, he2, hF]
    exact le_of_mul_le_mul_left this hF
  have hP1 : 2 ^ 9 * (F ^ 2 * (1 - 1 / 10 ^ 43)) ≤ X * R := by
    have := mul_le_mul_of_nonneg_right hl hR0
    linarith only [this, he1]
  have hP2 : X * R ≤ 2 ^ 9 * (F ^ 2 * (1 + 1 / 10 ^ 43) + 5 * F) := by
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
  have hu : r * (F * 2 ^ 9) ≤ (ρ * (F * (1 + 1 / 10 ^ 43) + 5)) * (F * 2 ^ 9) := by
    nlinarith only [hr1, m2]
  have hl' : (ρ * (F * (1 - 1 / 10 ^ 43)) - 1) * (F * 2 ^ 9) < r * (F * 2 ^ 9) := by
    nlinarith only [hr2, m1]
  have hu' := le_of_mul_le_mul_right hu hF9
  have hl'' := lt_of_mul_lt_mul_right hl' hF9.le
  rw [abs_le]
  constructor <;> nlinarith only [hu', hl'', hρ, hF]

end Mathri.Atan
