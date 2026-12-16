/-
The quotient of the binary32 `tanhf_p3`: from the errors of `N ≈ X - m` and `D ≈ X + m`, which
share the approximation `X` of `e^ρ`, to the error of `round(N/D)` against
`(e^ρ - m)/(e^ρ + m)`. The shared error of `X` enters only through the derivative
`2m/(X + m)²`, which is what keeps the bound below `8` ulp when `m` is small.
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32

section
variable (M E0 EA EB K Kh : ℝ)

noncomputable def dvBmin : ℝ := K + M - EB
noncomputable def dvAmax : ℝ := Kh - M + EA
noncomputable def dvBmax : ℝ := Kh + M + EB
/-- The error of `N/D` against `a/b`, for `N`, `D` the roundings of `a`, `b`. -/
noncomputable def dvEn : ℝ :=
  (2 * u * dvAmax M EA Kh * dvBmax M EB Kh + η * (dvAmax M EA Kh + dvBmax M EB Kh)) /
    ((dvBmin M EB K * (1 - u) - η) * dvBmin M EB K)
/-- The bound of `tanh_div`. -/
noncomputable def dvT : ℝ :=
  u * (dvAmax M EA Kh / dvBmin M EB K + dvEn M EA EB K Kh) + η + dvEn M EA EB K Kh +
    (2 * M * E0 / ((K + M) * (K + M)) + (EA + (Kh - M) / (Kh + M) * EB) / dvBmin M EB K)

end

/-- `(X - m)/(X + m)` is increasing. -/
theorem tq_mono {M X Y : ℝ} (hM : 0 ≤ M) (hX : 0 < X + M) (hXY : X ≤ Y) :
    (X - M) / (X + M) ≤ (Y - M) / (Y + M) := by
  have hY : 0 < Y + M := by linarith only [hX, hXY]
  rw [div_le_div_iff₀ hX hY]; nlinarith only [hM, hXY]

/-- The rounded denominator stays above `1/4`. -/
theorem tanh_den {M EB K X b d : ℝ} (hKX : K ≤ X) (hb : |b - (X + M)| ≤ EB)
    (hB : 1 / 2 ≤ dvBmin M EB K) (hd : |d - b| ≤ u * |b| + η) : 1 / 4 ≤ d := by
  unfold dvBmin at hB
  have hb' := abs_le.1 hb
  have hbpos : 0 < b := by linarith only [hb'.1, hKX, hB]
  rw [abs_of_pos hbpos] at hd
  have hd' := abs_le.1 hd
  have hu := u_eq
  have hη := η_eq
  generalize u = U at *
  generalize η = E at *
  subst hu hη
  nlinarith only [hd'.1, hb'.1, hKX, hB]

/-- **The quotient.** -/
theorem tanh_div {M E0 EA EB K Kh X Y a b n d q : ℝ} (hM : 0 ≤ M) (hXY : |X - Y| ≤ E0)
    (hKX : K ≤ X) (hKY : K ≤ Y) (hXK : X ≤ Kh) (ha : |a - (X - M)| ≤ EA) (hb : |b - (X + M)| ≤ EB)
    (hEA : 0 ≤ EA) (hEB : 0 ≤ EB) (hA : 0 < K - M - EA) (hB : 1 / 2 ≤ dvBmin M EB K)
    (hn : |n - a| ≤ u * |a| + η) (hd : |d - b| ≤ u * |b| + η) (hq : |q - n / d| ≤ u * |n / d| + η) :
    |q - (Y - M) / (Y + M)| ≤ dvT M E0 EA EB K Kh := by
  have hu0 : 0 ≤ u := by rw [u_eq]; positivity
  have hu1 : u ≤ 1 / 1000000 := by rw [u_eq]; norm_num
  have hη0 : 0 ≤ η := by rw [η_eq]; positivity
  have hη1 : η ≤ 1 / 1000000 := by rw [η_eq]; norm_num
  have hKM : 0 < K + M := by linarith only [hA, hM, hEA]
  have hXM : 0 < X + M := by linarith only [hKM, hKX]
  have hYM : 0 < Y + M := by linarith only [hKM, hKY]
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  unfold dvBmin at hB
  have hapos : 0 < a := by linarith only [ha'.1, hA, hKX]
  have hamax : a ≤ Kh - M + EA := by linarith only [ha'.2, hXK]
  have hbmin : K + M - EB ≤ b := by linarith only [hb'.1, hKX]
  have hbmax : b ≤ Kh + M + EB := by linarith only [hb'.2, hXK]
  have hbpos : 0 < b := by linarith only [hbmin, hB]
  -- the shared error
  have s1 : |(X - M) / (X + M) - (Y - M) / (Y + M)| ≤ 2 * M * E0 / ((K + M) * (K + M)) := by
    have e : (X - M) / (X + M) - (Y - M) / (Y + M) = 2 * M * (X - Y) / ((X + M) * (Y + M)) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M),
      abs_of_pos (mul_pos hXM hYM)]
    apply div_le_div₀ (by have := (abs_nonneg _).trans hXY; positivity)
      (mul_le_mul_of_nonneg_left hXY (by positivity)) (mul_pos hKM hKM)
    exact mul_le_mul (by linarith only [hKX]) (by linarith only [hKY]) hKM.le hXM.le
  -- the errors of `a` and `b`
  have s2 : |a / b - (X - M) / (X + M)| ≤ (EA + (Kh - M) / (Kh + M) * EB) / (K + M - EB) := by
    have e : a / b - (X - M) / (X + M) =
        ((a - (X - M)) - (X - M) / (X + M) * (b - (X + M))) / b := by
      field_simp; ring
    have g0 : 0 ≤ (X - M) / (X + M) := div_nonneg (by linarith only [hA, hKX, hEA]) hXM.le
    have g1 : (X - M) / (X + M) ≤ (Kh - M) / (Kh + M) := tq_mono hM hXM hXK
    rw [e, abs_div, abs_of_pos hbpos]
    apply div_le_div₀ (by have := g0.trans g1; positivity) _ (by linarith only [hB]) hbmin
    calc |a - (X - M) - (X - M) / (X + M) * (b - (X + M))|
        ≤ |a - (X - M)| + |(X - M) / (X + M) * (b - (X + M))| := abs_sub _ _
      _ ≤ EA + (Kh - M) / (Kh + M) * EB := by
        rw [abs_mul, abs_of_nonneg g0]
        exact add_le_add ha (mul_le_mul g1 hb (abs_nonneg _) (g0.trans g1))
  -- the roundings of `N` and `D`
  have hd' := abs_le.1 hd
  rw [abs_of_pos hapos] at hn
  rw [abs_of_pos hbpos] at hd hd'
  have h1u : 0 ≤ 1 - u := by rw [u_eq]; norm_num
  have hdmin : (K + M - EB) * (1 - u) - η ≤ d := by
    have := mul_le_mul_of_nonneg_right hbmin h1u
    linarith only [this, hd'.1]
  have hdpos : 0 < (K + M - EB) * (1 - u) - η := by
    have := mul_le_mul_of_nonneg_right hB h1u
    have k : 0 < 1 / 2 * (1 - u) - η := by rw [u_eq, η_eq]; norm_num
    exact lt_of_lt_of_le k (sub_le_sub_right this η)
  have hd0 : 0 < d := by linarith only [hdmin, hdpos]
  have s3 : |n / d - a / b| ≤ dvEn M EA EB K Kh := by
    have e : n / d - a / b = ((n - a) * b - a * (d - b)) / (d * b) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hd0 hbpos)]
    unfold dvEn dvAmax dvBmax dvBmin
    have num : |(n - a) * b - a * (d - b)| ≤
        2 * u * (Kh - M + EA) * (Kh + M + EB) + η * (Kh - M + EA + (Kh + M + EB)) := by
      calc |(n - a) * b - a * (d - b)| ≤ |(n - a) * b| + |a * (d - b)| := abs_sub _ _
        _ = |n - a| * b + a * |d - b| := by
            rw [abs_mul, abs_mul, abs_of_pos hbpos, abs_of_pos hapos]
        _ ≤ (u * a + η) * b + a * (u * b + η) :=
            add_le_add (mul_le_mul_of_nonneg_right hn hbpos.le)
              (mul_le_mul_of_nonneg_left hd hapos.le)
        _ = 2 * u * (a * b) + η * (a + b) := by ring
        _ ≤ _ := by
            have hab : a * b ≤ (Kh - M + EA) * (Kh + M + EB) :=
              mul_le_mul hamax hbmax hbpos.le (by linarith only [hapos, hamax])
            have := mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ 2 * u)
            have := mul_le_mul_of_nonneg_left (add_le_add hamax hbmax) hη0
            linarith only [this, ‹2 * u * (a * b) ≤ 2 * u * ((Kh - M + EA) * (Kh + M + EB))›]
    apply div_le_div₀ (by have := (abs_nonneg _).trans num; linarith only [this])
      (num.trans (le_of_eq (by ring))) (mul_pos hdpos (by linarith only [hB]))
    exact mul_le_mul hdmin hbmin (by linarith only [hB]) hd0.le
  -- the quotient
  have hab : a / b ≤ (Kh - M + EA) / (K + M - EB) :=
    div_le_div₀ (by linarith only [hapos, hamax]) hamax (by linarith only [hB]) hbmin
  have hnd : |n / d| ≤ dvAmax M EA Kh / dvBmin M EB K + dvEn M EA EB K Kh := by
    unfold dvAmax dvBmin
    have k := abs_sub_abs_le_abs_sub (n / d) (a / b)
    rw [abs_of_pos (div_pos hapos hbpos)] at k
    linarith only [k, s3, hab]
  have s4 : |q - n / d| ≤ u * (dvAmax M EA Kh / dvBmin M EB K + dvEn M EA EB K Kh) + η :=
    hq.trans (by have := mul_le_mul_of_nonneg_left hnd hu0; linarith only [this])
  unfold dvT
  unfold dvBmin
  have e : q - (Y - M) / (Y + M) = (q - n / d) + (n / d - a / b) +
      (a / b - (X - M) / (X + M)) + ((X - M) / (X + M) - (Y - M) / (Y + M)) := by ring
  rw [e]
  have t1 := abs_add_le ((q - n / d) + (n / d - a / b) + (a / b - (X - M) / (X + M)))
    ((X - M) / (X + M) - (Y - M) / (Y + M))
  have t2 := abs_add_le ((q - n / d) + (n / d - a / b)) (a / b - (X - M) / (X + M))
  have t3 := abs_add_le (q - n / d) (n / d - a / b)
  unfold dvBmin at s4
  linarith only [t1, t2, t3, s1, s2, s3, s4]

end Mathri.Sinh
