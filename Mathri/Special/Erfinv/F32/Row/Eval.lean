/-
The polynomial of a row of the binary32 kernel of `erf⁻¹`, of degree 7 by Estrin's scheme, with FMA or
without (`nf`), and its error (`Mathri.Special.Erfinv.Rel`).
-/
module

public import Mathri.Special.Erfinv.Rel
public import Mathri.Real.ListPoly
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `c₀ + c₁·t + … + c₇·t⁷` by Estrin's scheme. -/
def est (nf : Bool) (t c0 c1 c2 c3 c4 c5 c6 c7 : Binary64) : Binary64 :=
  let t2 := t * t
  F64.fmaN nf (t2 * t2) (F64.fmaN nf t2 (F64.fmaN nf t c7 c6) (F64.fmaN nf t c5 c4))
    (F64.fmaN nf t2 (F64.fmaN nf t c3 c2) (F64.fmaN nf t c1 c0))

/-- **The polynomial**: within `2^-41` of the sum of its terms' magnitudes on `|T| ≤ r`, for an argument
within `2^-44·r` of `T`. -/
theorem est_rel (nf : Bool) {t : Binary64} {T r : ℝ} (ht : Rel t T r (1 / 2 ^ 44)) (hr0 : 1 / 2 ^ 40 ≤ r)
    (hr1 : r ≤ 8) {c : ℕ → Binary64} {q : ℕ → ℝ} (hc : ∀ k < 8, Fin64 (c k) ∧ val (c k) = q k)
    (hq : ∀ k < 8, |q k| ≤ 2 ^ 300) :
    Rel (est nf t (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7))
      (T * T * (T * T) * (T * T * (T * q 7 + q 6) + (T * q 5 + q 4)) +
        (T * T * (T * q 3 + q 2) + (T * q 1 + q 0)))
      (r * r * (r * r) * (r * r * (r * (|q 7| + 1 / 2 ^ 300) + (|q 6| + 1 / 2 ^ 300)) +
          (r * (|q 5| + 1 / 2 ^ 300) + (|q 4| + 1 / 2 ^ 300))) +
        (r * r * (r * (|q 3| + 1 / 2 ^ 300) + (|q 2| + 1 / 2 ^ 300)) +
          (r * (|q 1| + 1 / 2 ^ 300) + (|q 0| + 1 / 2 ^ 300)))) (1 / 2 ^ 41) := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  -- the coefficients
  have cf : ∀ k < 8, Rel (c k) (q k) (|q k| + 1 / 2 ^ 300) 0 := fun k hk => .coef (hc k hk).1 (hc k hk).2
  have lo : ∀ k, (1 : ℝ) / 2 ^ 300 ≤ |q k| + 1 / 2 ^ 300 := fun k => by linarith only [abs_nonneg (q k)]
  have hi : ∀ k < 8, |q k| + 1 / 2 ^ 300 ≤ 2 ^ 301 := fun k hk => by
    linarith only [hq k hk, (by norm_num : (1 : ℝ) / 2 ^ 300 + 2 ^ 300 ≤ 2 ^ 301)]
  have e900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 := by norm_num
  -- a pair
  have pair : ∀ i j, i < 8 → j < 8 →
      Rel (F64.fmaN nf t (c i) (c j)) (T * q i + q j)
        (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) (1 / 2 ^ 44 + 3 * u) ∧
      1 / 2 ^ 300 ≤ r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300) ∧
      r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300) ≤ 2 ^ 305 := by
    intro i j hi' hj'
    have p1 : r * (|q i| + 1 / 2 ^ 300) ≤ 8 * 2 ^ 301 :=
      mul_le_mul hr1 (hi i hi') (by positivity) (by norm_num)
    have p0 : 0 ≤ r * (|q i| + 1 / 2 ^ 300) := by positivity
    refine ⟨Rel.fmaN nf ht (cf i hi') (cf j hj') (by norm_num) (by norm_num) (by norm_num)
      (e900.trans (lo j)) (p1.trans (by norm_num)) ((hi j hj').trans (by norm_num))
      (by linarith only) (by linarith only [(by positivity : (0 : ℝ) ≤ 1 / 2 ^ 44)]), ?_, ?_⟩
    · linarith only [p0, lo j]
    · linarith only [p1, hi j hj', (by norm_num : (8 : ℝ) * 2 ^ 301 + 2 ^ 301 ≤ 2 ^ 305)]
  have rr0 : (1 : ℝ) / 2 ^ 80 ≤ r * r := by
    calc (1 : ℝ) / 2 ^ 80 = 1 / 2 ^ 40 * (1 / 2 ^ 40) := by norm_num
      _ ≤ _ := mul_le_mul hr0 hr0 (by positivity) r0.le
  have rr1 : r * r ≤ 64 := by
    calc r * r ≤ 8 * 8 := mul_le_mul hr1 hr1 r0.le (by norm_num)
      _ = 64 := by norm_num
  have r40 : (1 : ℝ) / 2 ^ 160 ≤ r * r * (r * r) := by
    calc (1 : ℝ) / 2 ^ 160 = 1 / 2 ^ 80 * (1 / 2 ^ 80) := by norm_num
      _ ≤ _ := mul_le_mul rr0 rr0 (by positivity) (by positivity)
  have r41 : r * r * (r * r) ≤ 2 ^ 12 := by
    calc r * r * (r * r) ≤ 64 * 64 := mul_le_mul rr1 rr1 (by positivity) (by norm_num)
      _ = 2 ^ 12 := by norm_num
  have h2 : Rel (t * t) (T * T) (r * r) (1 / 2 ^ 43 + 4 * u) :=
    Rel.mul ht ht (by norm_num) (by norm_num) (le_trans (by norm_num) rr0) (rr1.trans (by norm_num))
      (by rw [hu]; norm_num)
  have h4 : Rel (t * t * (t * t)) (T * T * (T * T)) (r * r * (r * r)) (1 / 2 ^ 42 + 12 * u) :=
    Rel.mul h2 h2 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (le_trans (by norm_num) r40)
      (r41.trans (by norm_num)) (by rw [hu]; norm_num)
  -- a half
  have half : ∀ i j k l, i < 8 → j < 8 → k < 8 → l < 8 →
      Rel (F64.fmaN nf (t * t) (F64.fmaN nf t (c i) (c j)) (F64.fmaN nf t (c k) (c l)))
        (T * T * (T * q i + q j) + (T * q k + q l))
        (r * r * (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) +
          (r * (|q k| + 1 / 2 ^ 300) + (|q l| + 1 / 2 ^ 300))) (3 / 2 ^ 44 + 11 * u) ∧
      1 / 2 ^ 300 ≤ r * r * (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) +
          (r * (|q k| + 1 / 2 ^ 300) + (|q l| + 1 / 2 ^ 300)) ∧
      r * r * (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) +
          (r * (|q k| + 1 / 2 ^ 300) + (|q l| + 1 / 2 ^ 300)) ≤ 2 ^ 312 := by
    intro i j k l h1 h2' h3 h4'
    obtain ⟨A1, A2, A3⟩ := pair i j h1 h2'
    obtain ⟨B1, B2, B3⟩ := pair k l h3 h4'
    generalize r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300) = MA at *
    generalize r * (|q k| + 1 / 2 ^ 300) + (|q l| + 1 / 2 ^ 300) = MB at *
    have a0 : 0 ≤ MA := le_trans (by positivity) A2
    have p1 : r * r * MA ≤ 64 * 2 ^ 305 := mul_le_mul rr1 A3 a0 (by norm_num)
    have p0 : 0 ≤ r * r * MA := by positivity
    refine ⟨Rel.fmaN nf h2 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
      (e900.trans B2) (p1.trans (by norm_num)) (B3.trans (by norm_num)) (by rw [hu]; norm_num)
      (by rw [hu]; norm_num), by linarith only [p0, B2], ?_⟩
    linarith only [p1, B3, (by norm_num : (64 : ℝ) * 2 ^ 305 + 2 ^ 305 ≤ 2 ^ 312)]
  obtain ⟨A1, A2, A3⟩ := half 7 6 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B1, B2, B3⟩ := half 3 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold est
  refine Rel.fmaN nf h4 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (e900.trans B2) ?_ (B3.trans (by norm_num)) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
  exact (mul_le_mul r41 A3 (le_trans (by positivity) A2) (by norm_num)).trans (by norm_num)

end Mathri.Special.Erfinv.F32.Row
