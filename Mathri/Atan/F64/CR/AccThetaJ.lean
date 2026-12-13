/-
The rotation of the binary64 `atan`/`asin`/`acos` accurate path: the index `j = arcJ D X Y`
satisfies `j·X ≤ 128·Y < (j + 1.27)·X` and `j < 128`, and with `X1 = 128·X + j·Y`,
`Y1 = 128·Y - j·X`, `arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`.
-/
module

public import Mathri.Atan.F64.CR.AccInst

@[expose] public section

namespace Mathri.Atan

set_option maxRecDepth 20000

/-! ## Truncated quotients on real numbers -/

private theorem nd_le (a d : ℕ) : ((a / d : ℕ) : ℝ) * d ≤ a := by exact_mod_cast Nat.div_mul_le_self a d

private theorem nd_gt (a d : ℕ) (hd : 0 < d) : (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by
  exact_mod_cast Nat.lt_div_mul_add (a := a) hd

theorem nd_le2 (a k : ℕ) : ((a / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a (2 ^ k)

theorem nd_gt2 (a k : ℕ) : (a : ℝ) < ((a / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by
  exact_mod_cast Nat.lt_div_mul_add (a := a) (show 0 < 2 ^ k by positivity)

/-! ## The index -/

/-- The index bounds on real numbers: `x`, `y` the leading parts of `X`, `Y`, `Q = ⌊2^24/(x+1)⌋`,
`J = ⌊y·Q/2^17⌋`, and `X`, `Y` in units of `2^180`. -/
theorem arcJ_real {x y Q J X Y : ℝ} (hq1 : Q * (x + 1) ≤ 2 ^ 24) (hq2 : 2 ^ 24 < (Q + 1) * (x + 1))
    (hj1 : J * 2 ^ 17 ≤ y * Q) (hj2 : y * Q < J * 2 ^ 17 + 2 ^ 17) (hx1 : 1024 ≤ x) (hx2 : x < 2048)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hXl : x ≤ X) (hXh : X < x + 1)
    (hYl : y ≤ Y) (hYh : Y < y + 1) (hJ0 : 0 ≤ J) (hQ0 : 0 ≤ Q) :
    J * X ≤ 128 * Y ∧ 12800 * Y < (100 * J + 127) * X ∧ J < 128 := by
  have hX0 : 0 ≤ X := by linarith only [hXl, hx1]
  have hyQ : 0 ≤ y * Q := mul_nonneg hy0 hQ0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : J * 2 ^ 17 * X ≤ y * Q * X := mul_le_mul_of_nonneg_right hj1 hX0
    have h2 : y * Q * X ≤ y * Q * (x + 1) := mul_le_mul_of_nonneg_left hXh.le hyQ
    have h3 : y * (Q * (x + 1)) ≤ y * 2 ^ 24 := mul_le_mul_of_nonneg_left hq1 hy0
    have e : y * Q * (x + 1) = y * (Q * (x + 1)) := by ring
    rw [e] at h2
    linarith only [h1, h2, h3, hYl]
  · have hQx : 2 ^ 24 - Q - x - 1 < Q * x := by linarith only [hq2]
    have hQ : Q ≤ 16369 := by nlinarith only [hq1, hx1, hQ0]
    have h1 : y * (2 ^ 24 - 16369 - x - 1) ≤ y * (Q * x) := by
      apply mul_le_mul_of_nonneg_left _ hy0; linarith only [hQx, hQ]
    have h2 : y * x ≤ y * 2048 := mul_le_mul_of_nonneg_left hx2.le hy0
    have h3 : (y * Q - 2 ^ 17) * x ≤ J * 2 ^ 17 * x :=
      mul_le_mul_of_nonneg_right (by linarith only [hj2]) (by linarith only [hx1])
    have h4 : (100 * J + 127) * (x) ≤ (100 * J + 127) * X :=
      mul_le_mul_of_nonneg_left hXl (by linarith only [hJ0])
    linarith only [h1, h2, h3, h4, hYh, hyx, hx1]
  · have h1 : y * Q ≤ x * Q := mul_le_mul_of_nonneg_right hyx hQ0
    have hQ1 : 1 ≤ Q := by nlinarith only [hq1, hq2, hx2, hQ0]
    nlinarith only [h1, hq1, hj1, hQ1]

/-- `j·X ≤ 128·Y`, `128·Y < (j + 1.27)·X` and `j < 128`. -/
theorem arcJ_spec {D : ArcAccData} (hD : ArcAccInst D) {X Y : ℕ} (hX : aF ≤ X) (hX2 : X < 2 * aF)
    (hYX : Y ≤ X) :
    arcJ D X Y * X ≤ 128 * Y ∧ 12800 * Y < (100 * arcJ D X Y + 127) * X ∧ arcJ D X Y < 128 := by
  have hx1 : 1024 ≤ X / 2 ^ 180 :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (le_trans (by norm_num [aF]) hX)
  have hx2 : X / 2 ^ 180 < 2048 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (lt_of_lt_of_le hX2 (by norm_num [aF]))
  have hyx : Y / 2 ^ 180 ≤ X / 2 ^ 180 := Nat.div_le_div_right hYX
  have hq := hD.q (X / 2 ^ 180 % 1024) (Nat.mod_lt _ (by norm_num))
  have hm : X / 2 ^ 180 % 1024 + 1025 = X / 2 ^ 180 + 1 := by omega
  rw [hm] at hq
  have hJ : arcJ D X Y = Y / 2 ^ 180 * D.Q.getD (X / 2 ^ 180 % 1024) 0 / 2 ^ 17 := rfl
  generalize D.Q.getD (X / 2 ^ 180 % 1024) 0 = Q at hq hJ
  have hj1 := nd_le2 (Y / 2 ^ 180 * Q) 17
  have hj2 := nd_gt2 (Y / 2 ^ 180 * Q) 17
  have hXl := nd_le2 X 180
  have hXh := nd_gt2 X 180
  have hYl := nd_le2 Y 180
  have hYh := nd_gt2 Y 180
  rw [← hJ] at hj1 hj2
  generalize arcJ D X Y = J at hj1 hj2 ⊢
  generalize X / 2 ^ 180 = x at *
  generalize Y / 2 ^ 180 = y at *
  have hS : (0 : ℝ) < 2 ^ 180 := by positivity
  rw [Nat.cast_mul] at hj1 hj2
  have hXl' : (x : ℝ) ≤ X / 2 ^ 180 := (le_div_iff₀ hS).2 hXl
  have hXh' : (X : ℝ) / 2 ^ 180 < x + 1 := (div_lt_iff₀ hS).2 (by linarith only [hXh])
  have hYl' : (y : ℝ) ≤ Y / 2 ^ 180 := (le_div_iff₀ hS).2 hYl
  have hYh' : (Y : ℝ) / 2 ^ 180 < y + 1 := (div_lt_iff₀ hS).2 (by linarith only [hYh])
  have h := arcJ_real (x := x) (y := y) (Q := Q) (J := J) (X := X / 2 ^ 180) (Y := Y / 2 ^ 180)
    (by exact_mod_cast hq.1) (by exact_mod_cast hq.2) hj1 hj2 (by exact_mod_cast hx1)
    (by exact_mod_cast hx2) (by positivity) (by exact_mod_cast hyx)
    hXl' hXh' hYl' hYh' (by positivity)
    (by positivity)
  obtain ⟨h1, h2, h3⟩ := h
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hS] at h1
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-! ## The rotation -/

/-- `arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`. -/
theorem arc_rot {j : ℕ} (hj : j < 128) {X Y X1 Y1 : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
    (hX1 : X1 = 128 * X + j * Y) (hY1 : Y1 = 128 * Y - j * X) (hY10 : 0 ≤ Y1) (hρ : Y1 / X1 < 1) :
    Real.arctan (Y / X) = Real.arctan (j / 128) + Real.arctan (Y1 / X1) := by
  have hj' : (j : ℝ) < 128 := by exact_mod_cast hj
  have hX10 : 0 < X1 := by rw [hX1]; positivity
  have hρ0 : 0 ≤ Y1 / X1 := div_nonneg hY10 hX10.le
  have hp : (j : ℝ) / 128 * (Y1 / X1) < 1 := by
    have : (j : ℝ) / 128 * (Y1 / X1) ≤ 1 * (Y1 / X1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hj']) hρ0
    linarith only [this, hρ]
  rw [Real.arctan_add hp]
  congr 1
  have hd : 0 < 1 - (j : ℝ) / 128 * (Y1 / X1) := by linarith only [hp]
  symm
  rw [div_eq_div_iff hd.ne' hX.ne']
  field_simp
  rw [hX1, hY1]
  ring

end Mathri.Atan
