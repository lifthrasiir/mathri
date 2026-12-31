/-
The polynomial of a row of the binary64 kernel of `erf⁻¹`, of degree 9, with FMA or without (`nf`):
`c₀ + t·Q(t)`, `Q` by Estrin's scheme (`q9`), so that only the last operation rounds at the size of the result.
-/
module

public import Mathri.Special.Erfinv.Rel
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `c₁ + c₂·t + … + c₉·t⁸` by Estrin's scheme. -/
def q9 (nf : Bool) (t c1 c2 c3 c4 c5 c6 c7 c8 c9 : Binary64) : Binary64 :=
  let t2 := t * t
  let t4 := t2 * t2
  F64.fmaN nf t4
    (F64.fmaN nf t4 c9 (F64.fmaN nf t2 (F64.fmaN nf t c8 c7) (F64.fmaN nf t c6 c5)))
    (F64.fmaN nf t2 (F64.fmaN nf t c4 c3) (F64.fmaN nf t c2 c1))

/-- `|q|`, away from zero. -/
noncomputable abbrev mg (q : ℝ) : ℝ := |q| + 1 / 2 ^ 300

/-- **`Q`**: within `17·u` of the sum of its terms' magnitudes on `|t| ≤ r`. -/
theorem q9_rel (nf : Bool) {t : Binary64} {r : ℝ} (ft : Fin64 t) (ht : |val t| ≤ r) (hr0 : 1 / 2 ^ 40 ≤ r)
    (hr1 : r ≤ 64) {c : ℕ → Binary64} {q : ℕ → ℝ} (hc : ∀ k < 10, Fin64 (c k) ∧ val (c k) = q k)
    (hq : ∀ k < 10, |q k| ≤ 2 ^ 300) :
    Rel (q9 nf t (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9))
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
      Rel (F64.fmaN nf t (c i) (c j)) (val t * q i + q j) (r * mg (q i) + mg (q j)) (21 / 10 * u) ∧
      1 / 2 ^ 300 ≤ r * mg (q i) + mg (q j) ∧ r * mg (q i) + mg (q j) ≤ 2 ^ 308 := by
    intro i j hi' hj'
    have g0 : 0 ≤ mg (q i) := le_trans (by positivity) (lo i)
    have p1 : r * mg (q i) ≤ 64 * 2 ^ 301 := mul_le_mul hr1 (hi i hi') g0 (by norm_num)
    have p0 : 0 ≤ r * mg (q i) := mul_nonneg r0.le g0
    refine ⟨Rel.fmaN nf ht (cf i hi') (cf j hj') (by norm_num) (by norm_num) (by norm_num)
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
  have h2 : Rel (t * t) (val t * val t) (r * r) (21 / 10 * u) :=
    Rel.mul ht ht (by norm_num) (by norm_num) (le_trans (by norm_num) rr0) (rr1.trans (by norm_num))
      (by linarith only)
  have h4 : Rel (t * t * (t * t)) (val t * val t * (val t * val t)) (r * r * (r * r)) (631 / 100 * u) :=
    Rel.mul h2 h2 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (le_trans (by norm_num) r40)
      (r41.trans (by norm_num)) (by rw [hu]; norm_num)
  -- four of them
  have half : ∀ i j k l, i < 10 → j < 10 → k < 10 → l < 10 →
      Rel (F64.fmaN nf (t * t) (F64.fmaN nf t (c i) (c j)) (F64.fmaN nf t (c k) (c l)))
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
    refine ⟨Rel.fmaN nf h2 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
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
  have hh : Rel (F64.fmaN nf (t * t * (t * t)) (c 9)
      (F64.fmaN nf (t * t) (F64.fmaN nf t (c 8) (c 7)) (F64.fmaN nf t (c 6) (c 5)))) _ _ (842 / 100 * u) :=
    Rel.fmaN nf h4 (cf 9 (by norm_num)) A1 (by rw [hu]; norm_num) (by norm_num) (by rw [hu]; norm_num)
      (e900.trans A2) (p1.trans (by norm_num)) (A3.trans (by norm_num)) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
  have hs : r * r * (r * r) * mg (q 9) + MA ≤ 2 ^ 326 := by
    linarith only [p1, A3, (by norm_num : (2 : ℝ) ^ 24 * 2 ^ 301 + 2 ^ 321 ≤ 2 ^ 326)]
  have hs0 : 0 ≤ r * r * (r * r) * mg (q 9) + MA := add_nonneg p0 (le_trans (by positivity) A2)
  unfold q9
  exact Rel.fmaN nf h4 hh B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (e900.trans B2) ((mul_le_mul r41 hs hs0 (by norm_num)).trans (by norm_num)) (B3.trans (by norm_num))
    (by rw [hu]; norm_num) (by rw [hu]; norm_num)

/-- **`c₀ + t·Q`**: `B` is the error of the exact value of the polynomial against `y`, `M` the sum of the
magnitudes of the terms of `Q`. -/
theorem last_near (nf : Bool) {t c0 q : Binary64} {r Q M q0 : ℝ} (ft : Fin64 t) (ht : |val t| ≤ r) (hr1 : r ≤ 64)
    (hr0 : 0 ≤ r) (hq : Rel q Q M (17 * u)) (hM : M ≤ 2 ^ 400) (f0 : Fin64 c0) (v0 : val c0 = q0)
    (h0 : |q0| ≤ 2 ^ 300) {y B : ℝ} (hy : |q0 + val t * Q - y| ≤ B) :
    Fin64 (F64.fmaN nf t q c0) ∧ |val (F64.fmaN nf t q c0) - y| ≤
      u * |y| + (B + 19 * u * (r * M) + 1 / 2 ^ 200) * (1 + u) := by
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
  obtain ⟨hf, δ, hδ, -, hv⟩ := fmaN_round nf ft fq f0
    (by rw [big]; linarith only [p1, p2, p4, (by norm_num : (2 : ℝ) * (64 * 2 ^ 400) ≤ 2 ^ 590 * 2 ^ 410)])
    (by rw [big, v0]; exact h0.trans (by norm_num))
  refine ⟨hf, ?_⟩
  have hr := roundAt_err (val t * val q + δ + val c0)
  rw [← hv, v0] at hr
  have hη : η ≤ 1 / 2 ^ 210 := by
    rw [show (1 : ℝ) / 2 ^ 210 = 2 ^ (-210 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : |val t * (val q - Q)| ≤ r * (17 * u * M) := pm ht eq
  have h2 : u * |val t * val q| ≤ u * ((1 + 17 * u) * (r * M)) := mul_le_mul_of_nonneg_left p1 (by positivity)
  have h3 : u * ((1 + 17 * u) * (r * M)) ≤ 11 / 10 * u * (r * M) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) P0
  obtain ⟨W, hW⟩ : ∃ W, W = B + 19 * u * (r * M) + 1 / 2 ^ 200 := ⟨_, rfl⟩
  have uP : 0 ≤ u * (r * M) := mul_nonneg (by positivity) P0
  have hd : |val t * val q + δ + q0 - y| ≤ W - 1 / 2 ^ 205 := by
    have e : val t * val q + δ + q0 - y = (q0 + val t * Q - y) + val t * (val q - Q) + δ := by ring
    rw [e, hW]
    have a1 := abs_add_le (q0 + val t * Q - y + val t * (val q - Q)) δ
    have a2 := abs_add_le (q0 + val t * Q - y) (val t * (val q - Q))
    have a3 : (1 : ℝ) / 2 ^ 210 + 1 / 2 ^ 205 ≤ 1 / 2 ^ 200 := by norm_num
    clear hu hr hv
    generalize u = U at *
    generalize η = E at *
    linarith only [a1, a2, a3, hy, h1, h2, h3, hδ, hη, uP]
  rw [← hW]
  have hz : |val t * val q + δ + q0| ≤ |y| + W := by
    have := abs_le_of_sub hd; linarith only [this, (by positivity : (0 : ℝ) < 1 / 2 ^ 205)]
  have h5 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ u)
  have h6 := abs_sub_le (val (F64.fmaN nf t q c0)) (val t * val q + δ + q0) y
  have a3 : (1 : ℝ) / 2 ^ 210 ≤ 1 / 2 ^ 205 := by norm_num
  clear hu hv
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h5, h6, hd, hη, a3]

end Mathri.Special.Erfinv.F64.Row
