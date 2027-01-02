/-
The polynomial of a row of the binary32 kernel of `erf⁻¹`, of degree 7 by Estrin's scheme, with FMA or
without (`nf`), in the rounding mode `m`, and its error (`Mathri.Special.Erfinv.Rel`).
-/
module

public import Mathri.Special.Erfinv.Rel
public import Mathri.Real.ListPoly
public import Mathri.F64.Mode
import Mathri.Special.F64.RelM
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `ab + c`, with FMA or without, in the mode `m`. -/
def fmaW (m : Mode) (nf : Bool) (a b c : Binary64) : Binary64 :=
  if nf then add64M m (mul64M m a b) c else fma64M m a b c

/-- `c₀ + c₁·t + … + c₇·t⁷` by Estrin's scheme. -/
def est (m : Mode) (nf : Bool) (t c0 c1 c2 c3 c4 c5 c6 c7 : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  fmaW m nf (mul64M m t2 t2) (fmaW m nf t2 (fmaW m nf t c7 c6) (fmaW m nf t c5 c4))
    (fmaW m nf t2 (fmaW m nf t c3 c2) (fmaW m nf t c1 c0))

private theorem etaW {M : ℝ} (h : 1 / 2 ^ 900 ≤ M) : η ≤ u * M / 64 := by
  have h1 : η * 64 ≤ u * (1 / 2 ^ 900) := by
    have : η = 1 / 2 ^ 1075 := by norm_num
    rw [this, u_eq]; norm_num
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ u)
  linarith only [h1, this]

/-- A sum in the mode `m`: it adds `2.1·u`. -/
private theorem rel_add (m : Mode) {a c : Binary64} {A C Ma Mc ga gc g : ℝ} (ha : Rel a A Ma ga)
    (hc : Rel c C Mc gc) (ga8 : ga ≤ 1 / 2 ^ 30) (gc8 : gc ≤ 1 / 2 ^ 30) (h0 : 1 / 2 ^ 900 ≤ Mc)
    (h1 : Ma ≤ 2 ^ 900) (h2 : Mc ≤ 2 ^ 900) (hg : ga + 21 / 10 * u ≤ g) (hg' : gc + 21 / 10 * u ≤ g) :
    Rel (add64M m a c) (A + C) (Ma + Mc) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fc, hC, ec⟩ := hc
  have a0 : 0 ≤ Ma := (abs_nonneg _).trans hA
  have c0 : 0 ≤ Mc := le_trans (by positivity) h0
  have hav : |val a| ≤ 65 / 64 * Ma := by
    have := abs_le_of_sub ea; have := mul_le_mul_of_nonneg_right ga8 a0
    linarith only [‹|val a| ≤ |A| + ga * Ma›, this, hA, a0]
  have hcv : |val c| ≤ 65 / 64 * Mc := by
    have := abs_le_of_sub ec; have := mul_le_mul_of_nonneg_right gc8 c0
    linarith only [‹|val c| ≤ |C| + gc * Mc›, this, hC, c0]
  have hs : |val a + val c| ≤ 65 / 64 * Ma + 65 / 64 * Mc := (abs_add_le _ _).trans (add_le_add hav hcv)
  obtain ⟨hf, hr⟩ := addM_err m fa fc (hs.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h2, (by norm_num : (65 : ℝ) / 32 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  refine ⟨hf, (abs_add_le _ _).trans (add_le_add hA hC), ?_⟩
  have u0 : (0 : ℝ) ≤ u := by positivity
  have he := etaW h0
  have hs' := mul_le_mul_of_nonneg_left hs u0
  have q2 := mul_nonneg u0 a0
  have q3 := mul_nonneg u0 c0
  have g1 := mul_le_mul_of_nonneg_right hg a0
  have g2 := mul_le_mul_of_nonneg_right hg' c0
  have h4 := abs_sub_le (val (add64M m a c)) (val a + val c) (A + C)
  have h5 : |val a + val c - (A + C)| ≤ ga * Ma + gc * Mc := by
    rw [show val a + val c - (A + C) = (val a - A) + (val c - C) by ring]
    exact (abs_add_le _ _).trans (add_le_add ea ec)
  generalize u = U at *
  generalize η = E at *
  linarith only [h4, h5, hr, hs', he, g1, g2, q2, q3]

/-- `ab + c`, with FMA or without: at most two roundings, each `2.1·u`. -/
private theorem rel_fmaW (m : Mode) (nf : Bool) {a b c : Binary64} {A B C Ma Mb Mc ga gb gc g : ℝ}
    (ha : Rel a A Ma ga) (hb : Rel b B Mb gb) (hc : Rel c C Mc gc) (ga8 : ga ≤ 1 / 2 ^ 32)
    (gb8 : gb ≤ 1 / 2 ^ 32) (gc8 : gc ≤ 1 / 2 ^ 32) (hb0 : 0 ≤ gb)
    (h0 : 1 / 2 ^ 900 ≤ Mc) (h0' : 1 / 2 ^ 900 ≤ Ma * Mb) (h1 : Ma * Mb ≤ 2 ^ 900) (h2 : Mc ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 43 / 10 * u ≤ g) (hg' : gc + 43 / 10 * u ≤ g) :
    Rel (fmaW m nf a b c) (A * B + C) (Ma * Mb + Mc) g := by
  have u0 : (0 : ℝ) ≤ u := by positivity
  have e31 : (1 : ℝ) / 2 ^ 32 ≤ 1 / 2 ^ 30 := by norm_num
  unfold fmaW
  cases nf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact relM_fma m ha hb hc (ga8.trans e31) (gb8.trans e31) (gc8.trans e31) h0 h1 h2
      (by linarith only [hg, u0]) (by linarith only [hg', u0])
  · simp only [↓reduceIte]
    have u1 : (u : ℝ) ≤ 1 / 2 ^ 50 := by rw [u_eq]; norm_num
    have gab : ga * gb ≤ 1 / 2 ^ 64 := by
      refine (mul_le_mul ga8 gb8 hb0 (by positivity)).trans (le_of_eq (by norm_num))
    have hp := relM_mul m ha hb (ga8.trans e31) (gb8.trans e31) h0' h1
      (g := ga + gb + ga * gb + 21 / 10 * u) le_rfl
    refine rel_add m hp hc ?_ (gc8.trans e31) h0 h1 h2 (by linarith only [hg]) (by linarith only [hg', u0])
    have : (1 : ℝ) / 2 ^ 32 + 1 / 2 ^ 32 + 1 / 2 ^ 64 + 21 / 10 * (1 / 2 ^ 50) ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [this, ga8, gb8, gab, u1]

/-- **The polynomial**: within `2^-41` of the sum of its terms' magnitudes on `|T| ≤ r`, for an argument
within `2^-44·r` of `T`. -/
theorem est_rel (m : Mode) (nf : Bool) {t : Binary64} {T r : ℝ} (ht : Rel t T r (1 / 2 ^ 44))
    (hr0 : 1 / 2 ^ 40 ≤ r)
    (hr1 : r ≤ 8) {c : ℕ → Binary64} {q : ℕ → ℝ} (hc : ∀ k < 8, Fin64 (c k) ∧ val (c k) = q k)
    (hq : ∀ k < 8, |q k| ≤ 2 ^ 300) :
    Rel (est m nf t (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7))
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
      Rel (fmaW m nf t (c i) (c j)) (T * q i + q j)
        (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) (1 / 2 ^ 44 + 5 * u) ∧
      1 / 2 ^ 300 ≤ r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300) ∧
      r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300) ≤ 2 ^ 305 := by
    intro i j hi' hj'
    have p1 : r * (|q i| + 1 / 2 ^ 300) ≤ 8 * 2 ^ 301 :=
      mul_le_mul hr1 (hi i hi') (by positivity) (by norm_num)
    have p0 : 0 ≤ r * (|q i| + 1 / 2 ^ 300) := by positivity
    have m0 : (1 : ℝ) / 2 ^ 900 ≤ r * (|q i| + 1 / 2 ^ 300) :=
      le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 40 * (1 / 2 ^ 300))
        (mul_le_mul hr0 (lo i) (by positivity) r0.le)
    have u0 : (0 : ℝ) ≤ u := by positivity
    refine ⟨rel_fmaW m nf ht (cf i hi') (cf j hj') (by norm_num) (by norm_num) (by norm_num) le_rfl
      (e900.trans (lo j)) m0 (p1.trans (by norm_num)) ((hi j hj').trans (by norm_num))
      (by linarith only [u0]) (by linarith only [u0, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 44)]), ?_, ?_⟩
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
  have h2 : Rel (mul64M m t t) (T * T) (r * r) (1 / 2 ^ 43 + 5 * u) :=
    relM_mul m ht ht (by norm_num) (by norm_num) (le_trans (by norm_num) rr0) (rr1.trans (by norm_num))
      (by rw [hu]; norm_num)
  have h4 : Rel (mul64M m (mul64M m t t) (mul64M m t t)) (T * T * (T * T)) (r * r * (r * r))
      (1 / 2 ^ 42 + 14 * u) :=
    relM_mul m h2 h2 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (le_trans (by norm_num) r40)
      (r41.trans (by norm_num)) (by rw [hu]; norm_num)
  -- a half
  have half : ∀ i j k l, i < 8 → j < 8 → k < 8 → l < 8 →
      Rel (fmaW m nf (mul64M m t t) (fmaW m nf t (c i) (c j)) (fmaW m nf t (c k) (c l)))
        (T * T * (T * q i + q j) + (T * q k + q l))
        (r * r * (r * (|q i| + 1 / 2 ^ 300) + (|q j| + 1 / 2 ^ 300)) +
          (r * (|q k| + 1 / 2 ^ 300) + (|q l| + 1 / 2 ^ 300))) (3 / 2 ^ 44 + 16 * u) ∧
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
    have m0 : (1 : ℝ) / 2 ^ 900 ≤ r * r * MA :=
      le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 300))
        (mul_le_mul rr0 A2 (by positivity) (by positivity))
    refine ⟨rel_fmaW m nf h2 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
      (by positivity) (e900.trans B2) m0 (p1.trans (by norm_num)) (B3.trans (by norm_num))
      (by rw [hu]; norm_num) (by rw [hu]; norm_num), by linarith only [p0, B2], ?_⟩
    linarith only [p1, B3, (by norm_num : (64 : ℝ) * 2 ^ 305 + 2 ^ 305 ≤ 2 ^ 312)]
  obtain ⟨A1, A2, A3⟩ := half 7 6 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B1, B2, B3⟩ := half 3 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold est
  have m0 : (1 : ℝ) / 2 ^ 900 ≤ r * r * (r * r) * (r * r *
      (r * (|q 7| + 1 / 2 ^ 300) + (|q 6| + 1 / 2 ^ 300)) +
      (r * (|q 5| + 1 / 2 ^ 300) + (|q 4| + 1 / 2 ^ 300))) :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 160 * (1 / 2 ^ 300))
      (mul_le_mul r40 A2 (by positivity) (by positivity))
  refine rel_fmaW m nf h4 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (by positivity) (e900.trans B2) m0 ?_ (B3.trans (by norm_num)) (by rw [hu]; norm_num)
    (by rw [hu]; norm_num)
  exact (mul_le_mul r41 A3 (le_trans (by positivity) A2) (by norm_num)).trans (by norm_num)

end Mathri.Special.Erfinv.F32.Row
