/-
Crude bounds on the Newton steps of the binary64 `atan`/`asin`/`acos` accurate path
(`Mathri.Atan.arcRecStep`, `Mathri.Atan.arcRsqStep`), from the floors alone, whatever the start:
they size the limbs of the word program.

* reciprocal: `4·D·R' ≤ (2F + 1)²`, the maximum of `R·(2F - D·R/F)·4D/F`; so `R' < 2^193` for
  `D ≥ 2^188`;
* reciprocal square root: `y' < 2^192` for `wt ≥ 2^188`, from the maximum `4F³` of
  `e·(3F - e)²` on `[0, 3F]`.
-/
module

public import Mathri.Atan.F64.CR.Acc

@[expose] public section

namespace Mathri.Atan

/-! ## The reciprocal -/

private theorem amgm4 (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
  have e : ((a : ℤ) + b) ^ 2 - 4 * a * b = ((a : ℤ) - b) ^ 2 := by ring
  zify; linarith

/-- `4·D·R' ≤ (2F + 1)²` for a Newton step `R' = R·(2F - ⌊D·R/F⌋)/F` of `1/D`. -/
theorem rec_fine_gen {F Dd R : ℕ} (hF : 0 < F) :
    4 * Dd * (R * (2 * F - Dd * R / F) / F) ≤ (2 * F + 1) ^ 2 := by
  set e := Dd * R / F with he
  set d := 2 * F - e with hd
  have h1 : R * d / F * F ≤ R * d := Nat.div_mul_le_self _ _
  have h2 : Dd * R < (e + 1) * F := by
    have := Nat.lt_div_mul_add (a := Dd * R) hF; rw [he]; linarith
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0]; simp
  have hde : d + e = 2 * F := by omega
  have h3 : Dd * R * d ≤ (e + 1) * F * d := Nat.mul_le_mul_right _ h2.le
  have h4 : 4 * Dd * (R * d / F) * F ≤ 4 * ((e + 1) * d) * F := by
    calc 4 * Dd * (R * d / F) * F = 4 * Dd * (R * d / F * F) := by ring
      _ ≤ 4 * Dd * (R * d) := Nat.mul_le_mul_left _ h1
      _ = 4 * (Dd * R * d) := by ring
      _ ≤ 4 * ((e + 1) * F * d) := Nat.mul_le_mul_left _ h3
      _ = 4 * ((e + 1) * d) * F := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 hF
  have h6 := amgm4 (e + 1) d
  rw [show e + 1 + d = 2 * F + 1 by omega] at h6
  linarith

theorem rec_fine (Dd R : ℕ) : 4 * Dd * arcRecStep Dd R ≤ (2 * aF + 1) ^ 2 :=
  rec_fine_gen (by norm_num)

/-- A step from `D ≥ 2^188` lands below `2^193`. -/
theorem rec_lt {Dd R : ℕ} (hD : 2 ^ 188 ≤ Dd) : arcRecStep Dd R < 2 ^ 193 := by
  have h := rec_fine Dd R
  by_contra hc
  have : 4 * 2 ^ 188 * 2 ^ 193 ≤ 4 * Dd * arcRecStep Dd R :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) (not_lt.1 hc)
  have : (2 * aF + 1) ^ 2 < 4 * 2 ^ 188 * 2 ^ 193 := by norm_num [aF]
  omega

/-- `r = Y1·R/2^199 < 2^191` for `Y1 ≤ X1`, `D = ⌊X1/2^9⌋ ≥ 2^188` and `4·D·R ≤ (2F + 1)²`. -/
theorem rec_r_lt {X1 Y1 R : ℕ} (hY : Y1 ≤ X1)
    (hR : 4 * (X1 / 2 ^ 9) * R ≤ (2 * aF + 1) ^ 2) (hR2 : R < 2 ^ 193) : Y1 * R / 2 ^ 199 < 2 ^ 191 := by
  set Dd := X1 / 2 ^ 9
  have hX : X1 < (Dd + 1) * 2 ^ 9 := by
    have := Nat.lt_div_mul_add (a := X1) (b := 2 ^ 9) (by norm_num); simp only [Dd]; linarith
  have h1 : Y1 * R ≤ X1 * R := Nat.mul_le_mul_right _ hY
  have h2 : X1 * R ≤ (Dd + 1) * 2 ^ 9 * R := Nat.mul_le_mul_right _ hX.le
  have h3 : (Dd + 1) * 2 ^ 9 * R = 2 ^ 7 * (4 * Dd * R) + 2 ^ 9 * R := by ring
  have h4 : 2 ^ 7 * (4 * Dd * R) + 2 ^ 9 * R ≤ 2 ^ 7 * (2 * aF + 1) ^ 2 + 2 ^ 9 * 2 ^ 193 := by
    have := Nat.mul_le_mul_left (2 ^ 9) hR2.le
    have := Nat.mul_le_mul_left (2 ^ 7) hR
    omega
  have h5 : 2 ^ 7 * (2 * aF + 1) ^ 2 + 2 ^ 9 * 2 ^ 193 < 2 ^ 191 * 2 ^ 199 := by norm_num [aF]
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  omega

/-! ## The reciprocal square root -/

/-- `e·(3F - e)² ≤ 4F³` on `[0, 3F]`: `4F³ - e(3F - e)² = (F - e)²(4F - e)`. -/
private theorem cubic_max {F e : ℤ} (h0 : 0 ≤ e) (h1 : e ≤ 3 * F) : e * (3 * F - e) ^ 2 ≤ 4 * F ^ 3 := by
  have h : 0 ≤ (F - e) ^ 2 * (4 * F - e) := mul_nonneg (sq_nonneg _) (by linarith)
  have e' : 4 * F ^ 3 - e * (3 * F - e) ^ 2 = (F - e) ^ 2 * (4 * F - e) := by ring
  linarith

private theorem rsq_core {F y q e d wt : ℕ} (hF : 1 ≤ F) (hwt : F ≤ 4 * wt) (hq : y * y < (q + 1) * F)
    (he : wt * q < (e + 1) * F) (hd : d + e = 3 * F) : y * d < 8 * F ^ 2 := by
  -- `q < 4(e + 1)`
  have hq4 : q + 1 ≤ 4 * (e + 1) := by
    have h1 : F * q ≤ 4 * wt * q := Nat.mul_le_mul_right _ hwt
    have h2 : 4 * (wt * q) < 4 * ((e + 1) * F) := Nat.mul_lt_mul_of_pos_left he (by norm_num)
    have h3 : F * q < F * (4 * (e + 1)) := by
      calc F * q ≤ 4 * wt * q := h1
        _ = 4 * (wt * q) := by ring
        _ < 4 * ((e + 1) * F) := h2
        _ = F * (4 * (e + 1)) := by ring
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hy : y * y < 4 * (e + 1) * F :=
    lt_of_lt_of_le hq (Nat.mul_le_mul_right _ hq4)
  have hc := cubic_max (F := (F : ℤ)) (e := (e : ℤ)) (by positivity) (by omega)
  have hdd : (d : ℤ) = 3 * F - e := by omega
  rw [← hdd] at hc
  have hd2 : (d : ℤ) ^ 2 ≤ 9 * F ^ 2 := by
    have : (d : ℤ) ≤ 3 * F := by omega
    calc (d : ℤ) ^ 2 ≤ (3 * F) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 9 * F ^ 2 := by ring
  -- `(y·d)² < 4(e + 1)F·d² ≤ 4F(4F³ + 9F²) ≤ 64F⁴`
  have hyd : ((y * d : ℕ) : ℤ) ^ 2 < (8 * F ^ 2 : ℤ) ^ 2 := by
    push_cast
    have hy' : ((y : ℤ) * y) < 4 * (e + 1) * F := by exact_mod_cast hy
    have hF' : (1 : ℤ) ≤ F := by exact_mod_cast hF
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0]; push_cast; rw [mul_zero, zero_pow two_ne_zero]; positivity
    have hdpos : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
    have h1 : (y : ℤ) * y * d ^ 2 < 4 * (e + 1) * F * d ^ 2 := mul_lt_mul_of_pos_right hy' hdpos
    have h2 : 4 * ((e : ℤ) + 1) * F * d ^ 2 ≤ 4 * F * (4 * F ^ 3 + 9 * F ^ 2) := by
      have : ((e : ℤ) + 1) * d ^ 2 ≤ 4 * F ^ 3 + 9 * F ^ 2 := by
        have : ((e : ℤ) + 1) * d ^ 2 = e * d ^ 2 + d ^ 2 := by ring
        linarith
      have hF0 : (0 : ℤ) ≤ 4 * F := by positivity
      calc 4 * ((e : ℤ) + 1) * (F : ℤ) * (d : ℤ) ^ 2 = 4 * (F : ℤ) * (((e : ℤ) + 1) * (d : ℤ) ^ 2) := by ring
        _ ≤ 4 * (F : ℤ) * (4 * (F : ℤ) ^ 3 + 9 * (F : ℤ) ^ 2) := mul_le_mul_of_nonneg_left this hF0
    have h3 : 4 * (F : ℤ) * (4 * F ^ 3 + 9 * F ^ 2) ≤ (8 * F ^ 2) ^ 2 := by
      have : (F : ℤ) ^ 3 * 36 ≤ F ^ 3 * (48 * F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e1 : 4 * (F : ℤ) * (4 * F ^ 3 + 9 * F ^ 2) = 16 * F ^ 4 + F ^ 3 * 36 := by ring
      have e2 : ((8 : ℤ) * F ^ 2) ^ 2 = 16 * F ^ 4 + F ^ 3 * (48 * F) := by ring
      linarith
    have e3 : ((y : ℤ) * d) ^ 2 = (y : ℤ) * y * d ^ 2 := by ring
    linarith
  have h : (y * d) ^ 2 < (8 * F ^ 2) ^ 2 := by exact_mod_cast hyd
  exact lt_of_pow_lt_pow_left' 2 h

/-- A step of the reciprocal square root from `wt ≥ 2^188` lands below `2^192`. -/
theorem rsq_lt {wt y : ℕ} (hwt : 2 ^ 188 ≤ wt) : arcRsqStep wt y < 2 ^ 192 := by
  unfold arcRsqStep
  set q := y * y / aF
  set e := wt * q / aF
  have hq : y * y < (q + 1) * aF := by
    have := Nat.lt_div_mul_add (a := y * y) (b := aF) (by norm_num); simp only [q]; linarith
  have he : wt * q < (e + 1) * aF := by
    have := Nat.lt_div_mul_add (a := wt * q) (b := aF) (by norm_num); simp only [e]; linarith
  rcases le_or_gt (3 * aF) e with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  have hc := rsq_core (F := aF) (d := 3 * aF - e) (by norm_num [aF]) (by norm_num [aF]; omega) hq he
    (by omega)
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc y * (3 * aF - e) < 8 * aF ^ 2 := hc
    _ = 2 ^ 192 * 2 ^ 191 := by norm_num [aF]

end Mathri.Atan
