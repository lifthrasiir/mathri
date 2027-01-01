/-
`Mathri.Special.Erfinv.Rel` in every rounding mode: an operation adds `2.1·u`; and the kernel's polynomial of degree 9
(`q9M`, `lastM_near`) with FMA.
-/
module

public import Mathri.Special.Erfinv.Rel
public import Mathri.Special.Erfinv.F64.Row.Eval
public import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem eta_le {M : ℝ} (h : 1 / 2 ^ 900 ≤ M) : η ≤ u * M / 64 := by
  have h1 : η * 64 ≤ u * (1 / 2 ^ 900) := by
    have : η = 1 / 2 ^ 1075 := by norm_num
    rw [this, u_eq]; norm_num
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ u)
  linarith only [h1, this]

private theorem prod_le {x y A B Ma Mb ga gb : ℝ} (hA : |A| ≤ Ma) (hB : |B| ≤ Mb)
    (ha : |x - A| ≤ ga * Ma) (hb : |y - B| ≤ gb * Mb) (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) :
    |x * y - A * B| ≤ (ga + gb + ga * gb) * (Ma * Mb) ∧ |x * y| ≤ 65 / 64 * (Ma * Mb) := by
  have a0 : 0 ≤ Ma := (abs_nonneg _).trans hA
  have b0 : 0 ≤ Mb := (abs_nonneg _).trans hB
  have h1 : |(x - A) * (y - B)| ≤ ga * Ma * (gb * Mb) := pm ha hb
  have h2 : |(x - A) * B| ≤ ga * Ma * Mb := pm ha hB
  have h3 : |A * (y - B)| ≤ Ma * (gb * Mb) := pm hA hb
  have hx : |x| ≤ 257 / 256 * Ma := by
    have h4 := abs_le_of_sub ha; have := mul_le_mul_of_nonneg_right ga8 a0
    linarith only [h4, this, hA, a0]
  have hy : |y| ≤ 257 / 256 * Mb := by
    have h4 := abs_le_of_sub hb; have := mul_le_mul_of_nonneg_right gb8 b0
    linarith only [h4, this, hB, b0]
  refine ⟨?_, (pm hx hy).trans (by linarith only [mul_nonneg a0 b0])⟩
  rw [show x * y - A * B = (x - A) * (y - B) + (x - A) * B + A * (y - B) by ring]
  have h4 := abs_add_le ((x - A) * (y - B) + (x - A) * B) (A * (y - B))
  have h5 := abs_add_le ((x - A) * (y - B)) ((x - A) * B)
  linarith only [h1, h2, h3, h4, h5]

/-- A product in the mode `m`. -/
theorem relM_mul (m : Mode) {a b : Binary64} {A B Ma Mb ga gb g : ℝ} (ha : Rel a A Ma ga) (hb : Rel b B Mb gb)
    (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (h0 : 1 / 2 ^ 900 ≤ Ma * Mb) (h1 : Ma * Mb ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) : Rel (mul64M m a b) (A * B) (Ma * Mb) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  obtain ⟨hf, hr⟩ := mulM_err m fa fb (p2.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h0, (by norm_num : (65 : ℝ) / 64 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  refine ⟨hf, pm hA hB, ?_⟩
  have h2 := eta_le h0
  have h3 := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ u)
  have h4 := abs_sub_le (val (mul64M m a b)) (val a * val b) (A * B)
  have h5 := mul_le_mul_of_nonneg_right hg (le_trans (by positivity) h0)
  have h6 : 0 ≤ u * (Ma * Mb) := mul_nonneg (by positivity) (le_trans (by positivity) h0)
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h2, h3, h4, h5, h6, p1]

/-- `ab + c` in the mode `m`. -/
theorem relM_fma (m : Mode) {a b c : Binary64} {A B C Ma Mb Mc ga gb gc g : ℝ} (ha : Rel a A Ma ga)
    (hb : Rel b B Mb gb) (hc : Rel c C Mc gc) (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (gc8 : gc ≤ 1 / 2 ^ 30)
    (h0 : 1 / 2 ^ 900 ≤ Mc) (h1 : Ma * Mb ≤ 2 ^ 900) (h2 : Mc ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) (hg' : gc + 21 / 10 * u ≤ g) :
    Rel (fma64M m a b c) (A * B + C) (Ma * Mb + Mc) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨fc, hC, ec⟩ := hc
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  have c0 : 0 ≤ Mc := le_trans (by positivity) h0
  have ab0 : 0 ≤ Ma * Mb := mul_nonneg ((abs_nonneg _).trans hA) ((abs_nonneg _).trans hB)
  have hcv : |val c| ≤ 65 / 64 * Mc := by
    have h4 := abs_le_of_sub ec; have := mul_le_mul_of_nonneg_right gc8 c0
    linarith only [h4, this, hC, c0]
  have hs : |val a * val b + val c| ≤ 65 / 64 * (Ma * Mb) + 65 / 64 * Mc := by
    have a1 := abs_add_le (val a * val b) (val c)
    linarith only [a1, p2, hcv]
  obtain ⟨hf, hv⟩ := fmaM_val m fa fb fc (hs.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h2, (by norm_num : (65 : ℝ) / 32 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  have hr := roundAtM_err m (val a * val b + val c)
  rw [← hv] at hr
  have he := eta_le h0
  have u0 : (0 : ℝ) ≤ u := by positivity
  have hs' := mul_le_mul_of_nonneg_left hs u0
  have q2 := mul_nonneg u0 ab0
  have q3 := mul_nonneg u0 c0
  refine ⟨hf, (abs_add_le _ _).trans (add_le_add (pm hA hB) hC), ?_⟩
  have e : val (fma64M m a b c) - (A * B + C) =
      (val (fma64M m a b c) - (val a * val b + val c)) + (val a * val b - A * B) + (val c - C) := by ring
  rw [e]
  have a1 := abs_add_le ((val (fma64M m a b c) - (val a * val b + val c)) + (val a * val b - A * B)) (val c - C)
  have a3 := abs_add_le (val (fma64M m a b c) - (val a * val b + val c)) (val a * val b - A * B)
  have g1 := mul_le_mul_of_nonneg_right hg ab0
  have g2 := mul_le_mul_of_nonneg_right hg' c0
  generalize u = U at *
  generalize η = E at *
  linarith only [a1, a3, g1, g2, hr, hs', he, q2, q3, ec, p1]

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
  obtain ⟨fq, hQ, eq⟩ := hq
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have M0 : 0 ≤ M := (abs_nonneg _).trans hQ
  have P0 : 0 ≤ r * M := mul_nonneg hr0 M0
  have hqv : |val q| ≤ (1 + 17 * u) * M := by have := abs_le_of_sub eq; linarith only [this, hQ]
  have p1 : |val t * val q| ≤ r * ((1 + 17 * u) * M) := pm ht hqv
  have p2 : r * M ≤ 64 * 2 ^ 400 := mul_le_mul hr1 hM M0 (by norm_num)
  have p3 : r * ((1 + 17 * u) * M) = (1 + 17 * u) * (r * M) := by ring
  rw [p3] at p1
  have p4 : (1 + 17 * u) * (r * M) ≤ 2 * (r * M) :=
    mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) P0
  have big : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 590 * 2 ^ 410 := by norm_num
  have a0 := abs_add_le (val t * val q) (val c0)
  obtain ⟨hf, hv⟩ := fmaM_val m ft fq f0 (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 613 * 2 ^ 410 := by norm_num
    rw [this]; rw [v0] at a0 ⊢
    linarith only [a0, h0, p1, p2, p4,
      (by norm_num : (2 : ℝ) * (64 * 2 ^ 400) + 2 ^ 300 ≤ 2 ^ 613 * 2 ^ 410)])
  refine ⟨hf, ?_⟩
  have hr := roundAtM_err m (val t * val q + val c0)
  rw [← hv, v0] at hr
  have hη : η ≤ 1 / 2 ^ 210 := by
    rw [show (1 : ℝ) / 2 ^ 210 = 2 ^ (-210 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : |val t * (val q - Q)| ≤ r * (17 * u * M) := pm ht eq
  obtain ⟨W, hW⟩ : ∃ W, W = B + 19 * u * (r * M) + 1 / 2 ^ 200 := ⟨_, rfl⟩
  have uP : 0 ≤ u * (r * M) := mul_nonneg (by positivity) P0
  have hd : |val t * val q + q0 - y| ≤ W - 1 / 2 ^ 205 := by
    have e : val t * val q + q0 - y = (q0 + val t * Q - y) + val t * (val q - Q) := by ring
    rw [e, hW]
    have a2 := abs_add_le (q0 + val t * Q - y) (val t * (val q - Q))
    have a3 : (1 : ℝ) / 2 ^ 205 ≤ 1 / 2 ^ 200 := by norm_num
    clear hu hr hv
    generalize u = U at *
    linarith only [a2, a3, hy, h1, uP]
  rw [← hW]
  have hz : |val t * val q + q0| ≤ |y| + W := by
    have := abs_le_of_sub hd; linarith only [this, (by positivity : (0 : ℝ) < 1 / 2 ^ 205)]
  have h5 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * u)
  have h6 := abs_sub_le (val (fma64M m t q c0)) (val t * val q + q0) y
  have a3 : (2 : ℝ) * (1 / 2 ^ 210) ≤ 1 / 2 ^ 205 := by norm_num
  clear hu hv
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h5, h6, hd, hη, a3]

end Mathri.Special.Ndtri.F64.AnyMode.Row
