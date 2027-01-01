/-
The polynomial of degree 9 of the kernel `Mathri.Special.Ndtri.F64.AnyMode.Row.kerFM` (`q9M`, `lastM_near`), in every
rounding mode.
-/
module

public import Mathri.Special.Erfinv.Rel
public import Mathri.Special.Erfinv.F64.Row.Eval
public import Mathri.Special.F64.RelM
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `c₁ + c₂·t + … + c₉·t⁸` by Estrin's scheme in the mode `m`. -/
def q9M (m : Mode) (t c1 c2 c3 c4 c5 c6 c7 c8 c9 : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  let t4 := mul64M m t2 t2
  fma64M m t4
    (fma64M m t4 c9 (fma64M m t2 (fma64M m t c8 c7) (fma64M m t c6 c5)))
    (fma64M m t2 (fma64M m t c4 c3) (fma64M m t c2 c1))

/-- **`Q`**: within `17·u` of the sum of its terms' magnitudes on `|t| ≤ r`. -/
theorem q9M_rel (m : Mode) {t : Binary64} {r : ℝ} (ft : Fin64 t) (ht : |val t| ≤ r) (hr0 : 1 / 2 ^ 40 ≤ r)
    (hr1 : r ≤ 64) {c : ℕ → Binary64} {q : ℕ → ℝ} (hc : ∀ k < 10, Fin64 (c k) ∧ val (c k) = q k)
    (hq : ∀ k < 10, |q k| ≤ 2 ^ 300) :
    Rel (q9M m t (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9))
      (val t * val t * (val t * val t) * (val t * val t * (val t * val t) * q 9 +
        (val t * val t * (val t * q 8 + q 7) + (val t * q 6 + q 5))) +
          (val t * val t * (val t * q 4 + q 3) + (val t * q 2 + q 1)))
      (r * r * (r * r) * (r * r * (r * r) * mg (q 9) +
        (r * r * (r * mg (q 8) + mg (q 7)) + (r * mg (q 6) + mg (q 5)))) +
          (r * r * (r * mg (q 4) + mg (q 3)) + (r * mg (q 2) + mg (q 1)))) (17 * u) := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have ht : Rel t (val t) r 0 := ⟨ft, ht, by rw [sub_self, abs_zero, zero_mul]⟩
  -- the coefficients
  have cf : ∀ k < 10, Rel (c k) (q k) (mg (q k)) 0 := fun k hk => .coef (hc k hk).1 (hc k hk).2
  have lo : ∀ k, (1 : ℝ) / 2 ^ 300 ≤ mg (q k) := fun k => by
    have := abs_nonneg (q k); unfold mg; linarith only [this]
  have hi : ∀ k < 10, mg (q k) ≤ 2 ^ 301 := fun k hk => by
    unfold mg
    linarith only [hq k hk, (by norm_num : (1 : ℝ) / 2 ^ 300 + 2 ^ 300 ≤ 2 ^ 301)]
  have e900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 := by norm_num
  -- a pair
  have pair : ∀ i j, i < 10 → j < 10 →
      Rel (fma64M m t (c i) (c j)) (val t * q i + q j) (r * mg (q i) + mg (q j)) (21 / 10 * u) ∧
      1 / 2 ^ 300 ≤ r * mg (q i) + mg (q j) ∧ r * mg (q i) + mg (q j) ≤ 2 ^ 308 := by
    intro i j hi' hj'
    have g0 : 0 ≤ mg (q i) := le_trans (by positivity) (lo i)
    have p1 : r * mg (q i) ≤ 64 * 2 ^ 301 := mul_le_mul hr1 (hi i hi') g0 (by norm_num)
    have p0 : 0 ≤ r * mg (q i) := mul_nonneg r0.le g0
    refine ⟨relM_fma m ht (cf i hi') (cf j hj') (by norm_num) (by norm_num) (by norm_num)
      (e900.trans (lo j)) (p1.trans (by norm_num)) ((hi j hj').trans (by norm_num))
      (by linarith only) (by linarith only), ?_, ?_⟩
    · linarith only [p0, lo j]
    · linarith only [p1, hi j hj', (by norm_num : (64 : ℝ) * 2 ^ 301 + 2 ^ 301 ≤ 2 ^ 308)]
  have rr0 : (1 : ℝ) / 2 ^ 80 ≤ r * r := by
    calc (1 : ℝ) / 2 ^ 80 = 1 / 2 ^ 40 * (1 / 2 ^ 40) := by norm_num
      _ ≤ _ := mul_le_mul hr0 hr0 (by positivity) r0.le
  have rr1 : r * r ≤ 2 ^ 12 := by
    calc r * r ≤ 64 * 64 := mul_le_mul hr1 hr1 r0.le (by norm_num)
      _ = 2 ^ 12 := by norm_num
  have r40 : (1 : ℝ) / 2 ^ 160 ≤ r * r * (r * r) := by
    calc (1 : ℝ) / 2 ^ 160 = 1 / 2 ^ 80 * (1 / 2 ^ 80) := by norm_num
      _ ≤ _ := mul_le_mul rr0 rr0 (by positivity) (by positivity)
  have r41 : r * r * (r * r) ≤ 2 ^ 24 := by
    calc r * r * (r * r) ≤ 2 ^ 12 * 2 ^ 12 := mul_le_mul rr1 rr1 (by positivity) (by norm_num)
      _ = 2 ^ 24 := by norm_num
  have h2 : Rel (mul64M m t t) (val t * val t) (r * r) (21 / 10 * u) :=
    relM_mul m ht ht (by norm_num) (by norm_num) (le_trans (by norm_num) rr0) (rr1.trans (by norm_num))
      (by linarith only)
  have h4 : Rel (mul64M m (mul64M m t t) (mul64M m t t)) (val t * val t * (val t * val t)) (r * r * (r * r)) (631 / 100 * u) :=
    relM_mul m h2 h2 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (le_trans (by norm_num) r40)
      (r41.trans (by norm_num)) (by rw [hu]; norm_num)
  -- four of them
  have half : ∀ i j k l, i < 10 → j < 10 → k < 10 → l < 10 →
      Rel (fma64M m (mul64M m t t) (fma64M m t (c i) (c j)) (fma64M m t (c k) (c l)))
        (val t * val t * (val t * q i + q j) + (val t * q k + q l))
        (r * r * (r * mg (q i) + mg (q j)) + (r * mg (q k) + mg (q l))) (631 / 100 * u) ∧
      1 / 2 ^ 300 ≤ r * r * (r * mg (q i) + mg (q j)) + (r * mg (q k) + mg (q l)) ∧
      r * r * (r * mg (q i) + mg (q j)) + (r * mg (q k) + mg (q l)) ≤ 2 ^ 321 := by
    intro i j k l h1 h2' h3 h4'
    obtain ⟨A1, A2, A3⟩ := pair i j h1 h2'
    obtain ⟨B1, B2, B3⟩ := pair k l h3 h4'
    generalize r * mg (q i) + mg (q j) = MA at *
    generalize r * mg (q k) + mg (q l) = MB at *
    have a0 : 0 ≤ MA := le_trans (by positivity) A2
    have p1 : r * r * MA ≤ 2 ^ 12 * 2 ^ 308 := mul_le_mul rr1 A3 a0 (by norm_num)
    have p0 : 0 ≤ r * r * MA := by positivity
    refine ⟨relM_fma m h2 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
      (e900.trans B2) (p1.trans (by norm_num)) (B3.trans (by norm_num)) (by rw [hu]; norm_num)
      (by rw [hu]; norm_num), by linarith only [p0, B2], ?_⟩
    linarith only [p1, B3, (by norm_num : (2 : ℝ) ^ 12 * 2 ^ 308 + 2 ^ 308 ≤ 2 ^ 321)]
  obtain ⟨A1, A2, A3⟩ := half 8 7 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B1, B2, B3⟩ := half 4 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize r * r * (r * mg (q 8) + mg (q 7)) + (r * mg (q 6) + mg (q 5)) = MA at *
  generalize r * r * (r * mg (q 4) + mg (q 3)) + (r * mg (q 2) + mg (q 1)) = MB at *
  have g0 : 0 ≤ mg (q 9) := le_trans (by positivity) (lo 9)
  have p1 : r * r * (r * r) * mg (q 9) ≤ 2 ^ 24 * 2 ^ 301 := mul_le_mul r41 (hi 9 (by norm_num)) g0 (by norm_num)
  have p0 : 0 ≤ r * r * (r * r) * mg (q 9) := by positivity
  have hh : Rel (fma64M m (mul64M m (mul64M m t t) (mul64M m t t)) (c 9)
      (fma64M m (mul64M m t t) (fma64M m t (c 8) (c 7)) (fma64M m t (c 6) (c 5)))) _ _ (842 / 100 * u) :=
    relM_fma m h4 (cf 9 (by norm_num)) A1 (by rw [hu]; norm_num) (by norm_num) (by rw [hu]; norm_num)
      (e900.trans A2) (p1.trans (by norm_num)) (A3.trans (by norm_num)) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
  have hs : r * r * (r * r) * mg (q 9) + MA ≤ 2 ^ 326 := by
    linarith only [p1, A3, (by norm_num : (2 : ℝ) ^ 24 * 2 ^ 301 + 2 ^ 321 ≤ 2 ^ 326)]
  have hs0 : 0 ≤ r * r * (r * r) * mg (q 9) + MA := add_nonneg p0 (le_trans (by positivity) A2)
  unfold q9M
  exact relM_fma m h4 hh B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (e900.trans B2) ((mul_le_mul r41 hs hs0 (by norm_num)).trans (by norm_num)) (B3.trans (by norm_num))
    (by rw [hu]; norm_num) (by rw [hu]; norm_num)

/-- **`c₀ + t·Q`** in the mode `m`, as `Mathri.Special.Erfinv.F64.Row.last_near`. -/
theorem lastM_near (m : Mode) {t c0 q : Binary64} {r Q M q0 : ℝ} (ft : Fin64 t) (ht : |val t| ≤ r) (hr1 : r ≤ 64)
    (hr0 : 0 ≤ r) (hq : Rel q Q M (17 * u)) (hM : M ≤ 2 ^ 400) (f0 : Fin64 c0) (v0 : val c0 = q0)
    (h0 : |q0| ≤ 2 ^ 300) {y B : ℝ} (hy : |q0 + val t * Q - y| ≤ B) :
    Fin64 (fma64M m t q c0) ∧ |val (fma64M m t q c0) - y| ≤
      2 * u * |y| + (B + 19 * u * (r * M) + 1 / 2 ^ 200) * (1 + 2 * u) := by
  have h := lastM m ft ht hr1 hq (by rw [u_eq]; norm_num) hM f0 v0 h0 hy
  have P0 : 0 ≤ u * (r * M) := mul_nonneg (by positivity) (mul_nonneg hr0 ((abs_nonneg _).trans hq.2.1))
  have k := mul_nonneg P0 (by positivity : (0 : ℝ) ≤ 1 + 2 * u)
  refine ⟨h.1, h.2.trans ?_⟩
  generalize u = U at *
  linarith only [k]

end Mathri.Special.Ndtri.F64.AnyMode.Row
