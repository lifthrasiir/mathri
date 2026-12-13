/-
The error of the binary32 `exp2` core in any rounding mode, on real numbers: every operation within
`U·|z| + H` of its exact result with `U = 2u`, `H = 2η` (`Mathri.F64.roundAtM_err`), and the reduced
argument within `|r| ≤ 1/63` (a directed rounding may pick the other neighbouring multiple of
`1/64`). The bounds are loose: the faithful binary32 result needs about `2^-25`.
-/
import Mathri.Exp2.F32.Kernel
import Mathri.F64.Mode

namespace Mathri.Exp2

set_option exponentiation.threshold 2000

open Mathri.F64

/-! ## Horner steps, for any unit roundoff -/

/-- A product `m ≈ r·a` with `a` within `e` of `A`. -/
theorem horner_mul {U H r a A m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hA : |A| ≤ B) (hm : |m - r * a| ≤ U * |r * a| + H) :
    |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]
    have : |a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub a A; linarith only [this, ha, hA]
    exact mul_le_mul hr this (abs_nonneg _) hR
  have h3 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - r * A = (m - r * a) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

/-- A sum `a ≈ c + m` with `m` within `e` of `M`. -/
theorem horner_add {U H c m M a e B : ℝ} (hU : 0 ≤ U) (hm : |m - M| ≤ e) (hcM : |c + M| ≤ B)
    (ha : |a - (c + m)| ≤ U * |c + m| + H) :
    |a - (c + M)| ≤ e + U * (B + e) + H := by
  have h2 : |c + m| ≤ B + e := by
    have e' : c + m = (c + M) + (m - M) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hm, hcM])
  have h3 : U * |c + m| ≤ U * (B + e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : a - (c + M) = (a - (c + m)) + (m - M) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [ha, hm, h3]

/-! ## The polynomial -/

theorem pm' {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The rounding error of the polynomial in any mode, on `|r| ≤ 1/63`. -/
theorem e2PolyM_real {r c1 c2 c3 c4 c5 m5 a4 m4 a3 m3 a2 m2 a1 q : ℝ}
    (hr : |r| ≤ 1 / 63) (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16)
    (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512)
    (em5 : |m5 - r * c5| ≤ 2 * u * |r * c5| + 2 * η)
    (ea4 : |a4 - (c4 + m5)| ≤ 2 * u * |c4 + m5| + 2 * η)
    (em4 : |m4 - r * a4| ≤ 2 * u * |r * a4| + 2 * η)
    (ea3 : |a3 - (c3 + m4)| ≤ 2 * u * |c3 + m4| + 2 * η)
    (em3 : |m3 - r * a3| ≤ 2 * u * |r * a3| + 2 * η)
    (ea2 : |a2 - (c2 + m3)| ≤ 2 * u * |c2 + m3| + 2 * η)
    (em2 : |m2 - r * a2| ≤ 2 * u * |r * a2| + 2 * η)
    (ea1 : |a1 - (c1 + m2)| ≤ 2 * u * |c1 + m2| + 2 * η)
    (eq : |q - r * a1| ≤ 2 * u * |r * a1| + 2 * η) :
    |q - e2PolyR c1 c2 c3 c4 c5 r| ≤ 1 / 2 ^ 55 := by
  have hU : (0 : ℝ) ≤ 2 * u := by positivity
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at em5 ea4 em4 ea3 em3 ea2 em2 ea1 eq
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  -- the exact partial polynomials and their sizes
  set P4 := c4 + r * c5 with hP4
  set P3 := c3 + r * P4 with hP3
  set P2 := c2 + r * P3 with hP2
  set P1 := c1 + r * P2 with hP1
  have b5 : |r * c5| ≤ 1 / 63 * (1 / 512) := pm' hr hc5
  have b4 : |P4| ≤ 1 / 64 + 1 / 63 * (1 / 512) := (abs_add_le _ _).trans (by linarith only [hc4, b5])
  have b4' : |r * P4| ≤ 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) := pm' hr b4
  have b3 : |P3| ≤ 1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) :=
    (abs_add_le _ _).trans (by linarith only [hc3, b4'])
  have b3' : |r * P3| ≤ 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) := pm' hr b3
  have b2 : |P2| ≤ 1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) :=
    (abs_add_le _ _).trans (by linarith only [hc2, b3'])
  have b2' : |r * P2| ≤ 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    pm' hr b2
  have b1 : |P1| ≤ 7 / 10 + 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    (abs_add_le _ _).trans (by linarith only [hc1, b2'])
  -- each step: `m5` … `q` against the exact partial polynomials
  have s5 : |m5 - r * c5| ≤ 1 / 2 ^ 52 * (1 / 63 * (1 / 512)) + 2 * η := by
    have := mul_le_mul_of_nonneg_left b5 hU'; linarith only [em5, this]
  have s4 := horner_add hU' s5 b4 ea4
  have s4' := horner_mul hU' hr s4 b4 em4
  have s3 := horner_add hU' s4' b3 ea3
  have s3' := horner_mul hU' hr s3 b3 em3
  have s2 := horner_add hU' s3' b2 ea2
  have s2' := horner_mul hU' hr s2 b2 em2
  have s1 := horner_add hU' s2' b1 ea1
  have s0 := horner_mul hU' hr s1 b1 eq
  have e : e2PolyR c1 c2 c3 c4 c5 r = r * P1 := by simp only [e2PolyR, hP1, hP2, hP3, hP4]
  rw [e]
  refine s0.trans ?_
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  generalize 2 * η = H at hH hη0 ⊢
  norm_num
  linarith only [hH, hη0]

/-! ## The approximation, on `|r| ≤ 1/63` -/

/-- The polynomial's coefficients against Taylor's, to `B` over `|r| ≤ 1/63`. -/
def e2PolyOK63 (c1 c2 c3 c4 c5 : ℚ) (B : ℚ) : Bool :=
  decide (1 / 63 * e2D c1 1 1 + (1 / 63) ^ 2 * e2D c2 2 2 + (1 / 63) ^ 3 * e2D c3 3 6 +
    (1 / 63) ^ 4 * e2D c4 4 24 + (1 / 63) ^ 5 * e2D c5 5 120 ≤ B)

theorem e2Term63 {r : ℝ} (hr : |r| ≤ 1 / 63) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |r ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 63) ^ i * (e2D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr i) (e2D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

/-- `|2^r - 1| ≤ 1/45` on `|r| ≤ 1/63`. -/
theorem two_rpow_sub_one_le63 {r : ℝ} (hr : |r| ≤ 1 / 63) : |(2 : ℝ) ^ r - 1| ≤ 1 / 45 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : |r * Real.log 2| ≤ 1 / 90 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * Real.log 2 ≤ 1 / 63 * (7 / 10) := mul_le_mul hr hL hL0.le (by norm_num)
      _ = 1 / 90 := by norm_num
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  linarith

/-- **The approximation** on `|r| ≤ 1/63`, from the obligation `e2PolyOK63 … B`. -/
theorem e2Approx63 {c1 c2 c3 c4 c5 B : ℚ} (h : e2PolyOK63 c1 c2 c3 c4 c5 B = true)
    {r : ℝ} (hr : |r| ≤ 1 / 63) :
    |e2PolyR c1 c2 c3 c4 c5 r - ((2 : ℝ) ^ r - 1)| ≤ (B : ℝ) + 1 / 2 ^ 48 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hob : |r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
      r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) + r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120)| ≤ (B : ℝ) := by
    have hL' : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi := ⟨h1, h2⟩
    unfold e2PolyOK63 at h
    have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at h'
    have t1 := e2Term63 hr c1 1 1 (by norm_num) hL'
    have t2 := e2Term63 hr c2 2 2 (by norm_num) hL'
    have t3 := e2Term63 hr c3 3 6 (by norm_num) hL'
    have t4 := e2Term63 hr c4 4 24 (by norm_num) hL'
    have t5 := e2Term63 hr c5 5 120 (by norm_num) hL'
    simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4 t5
    have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
      r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) + r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) (r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120))
    have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
      r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
    have := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
      (r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
    have := abs_add_le (r * ((c1 : ℝ) - L)) (r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    linarith
  set t := r * L with ht
  have hta : |t| ≤ 1 / 90 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |r| * L ≤ 1 / 63 * (7 / 10) := mul_le_mul hr hLh hL0.le (by norm_num)
      _ = 1 / 90 := by norm_num
  have hT := Mathri.Real.exp_taylor5 (t := t) (hta.trans (by norm_num))
  have hT6 : |t| ^ 6 * (7 / 4320) ≤ 1 / 2 ^ 48 := by
    have : |t| ^ 6 ≤ (1 / 90) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hta 6
    calc |t| ^ 6 * (7 / 4320) ≤ (1 / 90) ^ 6 * (7 / 4320) := by gcongr
      _ ≤ 1 / 2 ^ 48 := by norm_num
  rw [Mathri.Real.two_rpow_eq, mul_comm r L] at *
  have e : e2PolyR c1 c2 c3 c4 c5 r - (Real.exp t - 1) =
      (r * (c1 - L) + r ^ 2 * (c2 - L ^ 2 / 2) + r ^ 3 * (c3 - L ^ 3 / 6) +
        r ^ 4 * (c4 - L ^ 4 / 24) + r ^ 5 * (c5 - L ^ 5 / 120)) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    simp only [e2PolyR, ht]; ring
  rw [show L * r = t by rw [ht, mul_comm], e]
  refine (abs_sub _ _).trans ?_
  linarith

end Mathri.Exp2
