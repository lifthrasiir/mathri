/-
`lgam` on the middle range with `x - round x` near `-1/2`: the two identities
`log |Γ(x)| = log Γ(1 + t) ± log ∏` (`lgam_up`, `lgam_down`) and, for `t ∈ [-1/2, -31/64]`,
`|log |Γ(x)|| ≥ 1/50` (`lgam_half`), where the worst cell of `lgC` needs more than `1/64`.
-/
module

public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.Convex
import Mathri.Real.GammaShift
import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Set Finset FloatLib.Numerics

/-- `log |Γ(x)| = log Γ(1 + t) + Σ log(1 + t + i)`, `x = k + 1 + t`. -/
theorem lgam_up {x t : ℝ} {k : ℕ} (ht : 0 < 1 + t) (hx : x = k + (1 + t)) :
    lgam x = lgam (1 + t) + ∑ i ∈ range k, Real.log (1 + t + i) := by
  have hpos : ∀ i : ℕ, 0 < 1 + t + i := fun i => by
    have := Nat.cast_nonneg (α := ℝ) i; linarith only [this, ht]
  have h := Mathri.Real.lgam_shift (x := 1 + t) (m := k) (hpos k)
    (fun j _ => (hpos j).ne')
  have e1 : 1 + t + k = x := by rw [hx]; ring
  rw [e1] at h
  have e2 : ∑ i ∈ range k, Real.log (|1 + t + i|) = ∑ i ∈ range k, Real.log (1 + t + i) :=
    sum_congr rfl fun i _ => by rw [abs_of_pos (hpos i)]
  unfold lgam
  have hx0 : 0 < x := by rw [← e1]; exact hpos k
  rw [abs_of_pos (Real.Gamma_pos_of_pos hx0)]
  linarith only [h, e2]

/-- `log |Γ(x)| = log Γ(1 + t) - Σ_{j < m} log |x + j|`, `x + m = 1 + t`. -/
theorem lgam_down {x t : ℝ} {m : ℕ} (ht : 0 < 1 + t) (hx : x + m = 1 + t)
    (hne : ∀ j < m, x + j ≠ 0) :
    lgam x = lgam (1 + t) - ∑ j ∈ range m, Real.log (|x + j|) := by
  have h := Mathri.Real.lgam_shift (x := x) (m := m) (hx ▸ ht) hne
  rw [hx] at h
  unfold lgam
  rw [abs_of_pos (Real.Gamma_pos_of_pos ht)]
  linarith only [h]

private theorem eL_bd {p : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ)) :
    ((Enclosure.lgamma p 64).lo : ℝ) ≤ lgam p ∧ lgam p ≤ (Enclosure.lgamma p 64).hi := by
  obtain ⟨h1, h2⟩ := (Enclosure.lgamma_spec hp 64).1
  rw [lgamma_eq_log_abs] at h1 h2
  exact ⟨h1, h2⟩

private theorem vals :
    (Enclosure.lgamma (-5 / 2) 64).hi ≤ -(1 / 50) ∧
      (Enclosure.lgamma (-159 / 64) 64).hi ≤ -(1 / 50) ∧
      (Enclosure.lgamma (3 / 2) 64).hi ≤ -(1 / 50) ∧
      (Enclosure.lgamma (97 / 64) 64).hi ≤ -(1 / 50) ∧
      (Enclosure.lgamma (1 / 2) 64).hi ≤ 3 / 5 ∧
      (Enclosure.lgamma (33 / 64) 64).hi ≤ 3 / 5 ∧
      1 / 2 ≤ (Enclosure.lgamma (33 / 64) 64).lo ∧
      1 / 50 ≤ (Enclosure.lgamma (5 / 2) 64).lo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem nopole {p : ℚ} (h : (p.den : ℕ) ≠ 1) : ∀ m : ℕ, p ≠ -(m : ℚ) := by
  intro m e; apply h; rw [e]; simp

private theorem hi_le {p q : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ))
    (h : (Enclosure.lgamma p 64).hi ≤ q) : lgam (p : ℝ) ≤ q :=
  (eL_bd hp).2.trans (by exact_mod_cast h)

private theorem le_lo {p q : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ))
    (h : q ≤ (Enclosure.lgamma p 64).lo) : (q : ℝ) ≤ lgam (p : ℝ) :=
  le_trans (by exact_mod_cast h) (eL_bd hp).1

/-- `log Γ(y) ∈ [1/2, 3/5]` for `y ∈ [1/2, 33/64]`. -/
theorem lgam_near_half {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 33 / 64) :
    1 / 2 ≤ lgam y ∧ lgam y ≤ 3 / 5 := by
  obtain ⟨-, -, v3, -, v5, v6, v7, -⟩ := vals
  have a := hi_le (nopole (p := 1 / 2) (by norm_num)) v5
  have b := hi_le (nopole (p := 33 / 64) (by norm_num)) v6
  have c := le_lo (nopole (p := 33 / 64) (by norm_num)) v7
  have d := hi_le (nopole (p := 3 / 2) (by norm_num)) v3
  push_cast at a b c d
  have m : ∀ z : ℝ, 1 / 2 ≤ z → z ∈ Set.Ioi (0 : ℝ) := fun z hz => by
    show (0 : ℝ) < z
    linarith only [hz]
  refine ⟨?_, ?_⟩
  · have := lgam_ge_left (a := 33 / 64) (b := 3 / 2) (x := y) lgam_convex_pos (m y h1)
      (m (3 / 2) (by norm_num)) h2 (by norm_num) (by linarith only [c, d])
    linarith only [this, c]
  · have := lgam_le_seg (x := y) lgam_convex_pos (m (1 / 2) le_rfl) (m (33 / 64) (by norm_num))
      h1 h2
    exact this.trans (max_le a b)

/-- **Near the half-integers below**: `|log |Γ(x)|| ≥ 1/50`. -/
theorem lgam_half {x t : ℝ} {M : ℤ} (hx : x = M + t) (t1 : -1 / 2 ≤ t) (t2 : t ≤ -31 / 64)
    (hnp : ∀ n : ℕ, x ≠ -n) : 1 / 50 ≤ |lgam x| := by
  obtain ⟨v1, v2, v3, v4, -, -, -, v8⟩ := vals
  have ht : 0 < 1 + t := by linarith only [t1]
  obtain ⟨g1, g2⟩ := lgam_near_half (y := 1 + t) (by linarith only [t1]) (by linarith only [t2])
  have neg : ∀ q : ℝ, lgam x ≤ q → q ≤ -(1 / 50) → 1 / 50 ≤ |lgam x| := fun q h h' =>
    le_trans (by linarith only [h, h']) (neg_le_abs _)
  have pos : ∀ q : ℝ, q ≤ lgam x → 1 / 50 ≤ q → 1 / 50 ≤ |lgam x| := fun q h h' =>
    (h'.trans h).trans (le_abs_self _)
  rcases le_or_gt 3 M with M3 | M3
  · -- `x ≥ 5/2`
    have hM : (3 : ℝ) ≤ M := by exact_mod_cast M3
    have h52 : 5 / 2 ≤ x := by linarith only [hx, hM, t1]
    have b := le_lo (nopole (p := 5 / 2) (by norm_num)) v8
    push_cast at b
    have z2 : lgam 2 = 0 := by simp [lgam]
    have := lgam_ge_right (a := 2) (b := 5 / 2) (x := x) lgam_convex_pos
        (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (show x ∈ Set.Ioi (0 : ℝ) by show (0 : ℝ) < x; linarith only [h52]) (by norm_num) h52
      (by rw [z2]; linarith only [b])
    exact pos _ this b
  rcases lt_or_ge M (-2) with Mn | Mn
  · -- `x ≤ -7/2`
    set m := (1 - M).toNat with hm
    have hmz : (m : ℤ) = 1 - M := by omega
    have hm4 : 4 ≤ m := by omega
    have hmr : (m : ℝ) = 1 - M := by exact_mod_cast hmz
    have e : x + m = 1 + t := by rw [hx, hmr]; ring
    have hne : ∀ j : ℕ, j < m → x + j ≠ 0 := fun j _ h => hnp j (by linarith only [h])
    have d := lgam_down ht e hne
    have hf : ∀ j : ℕ, j < m → |x + j| = ((m - 1 - j : ℕ) : ℝ) - t := by
      intro j hj
      have hc : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
        have : ((m - 1 - j : ℕ) : ℤ) = (m : ℤ) - 1 - j := by omega
        exact_mod_cast this
      have v : x + j = -(((m - 1 - j : ℕ) : ℝ) - t) := by rw [hc, hx, hmr]; ring
      rw [v, abs_neg, abs_of_pos]
      have := Nat.cast_nonneg (α := ℝ) (m - 1 - j)
      linarith only [this, t2]
    have es : ∑ j ∈ range m, Real.log (|x + j|) = ∑ i ∈ range m, Real.log ((i : ℝ) - t) := by
      rw [← sum_range_reflect (fun i : ℕ => Real.log ((i : ℝ) - t)) m]
      exact sum_congr rfl fun j hj => by rw [hf j (Finset.mem_range.1 hj)]
    have s4 : ∑ i ∈ range 4, Real.log ((i : ℝ) - t) ≤
        ∑ i ∈ range m, Real.log ((i : ℝ) - t) := by
      refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hm4) (fun i _ hi => ?_)
      have : 1 ≤ i := by
        rw [Finset.mem_range] at hi; omega
      have : (1 : ℝ) ≤ i := by exact_mod_cast this
      exact Real.log_nonneg (by linarith only [this, t2])
    have l6 : 1 ≤ ∑ i ∈ range 4, Real.log ((i : ℝ) - t) := by
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_sub]
      have a0 : (31 : ℝ) / 64 ≤ -t := by linarith only [t2]
      have a1 : (95 : ℝ) / 64 ≤ 1 - t := by linarith only [t2]
      have a2 : (159 : ℝ) / 64 ≤ 2 - t := by linarith only [t2]
      have a3 : (223 : ℝ) / 64 ≤ 3 - t := by linarith only [t2]
      have p0 : (0 : ℝ) < -t := lt_of_lt_of_le (by norm_num) a0
      have p1 : (0 : ℝ) < 1 - t := lt_of_lt_of_le (by norm_num) a1
      have p2 : (0 : ℝ) < 2 - t := lt_of_lt_of_le (by norm_num) a2
      have p3 : (0 : ℝ) < 3 - t := lt_of_lt_of_le (by norm_num) a3
      rw [← Real.log_mul p0.ne' p1.ne', ← Real.log_mul (mul_pos p0 p1).ne' p2.ne',
        ← Real.log_mul (mul_pos (mul_pos p0 p1) p2).ne' p3.ne',
        Real.le_log_iff_exp_le (mul_pos (mul_pos (mul_pos p0 p1) p2) p3)]
      have q := mul_le_mul (mul_le_mul (mul_le_mul a0 a1 (by norm_num) p0.le) a2 (by norm_num)
        (mul_pos p0 p1).le) a3 (by norm_num) (mul_pos (mul_pos p0 p1) p2).le
      have e3 := Real.exp_one_lt_d9
      have n : (3 : ℝ) ≤ 31 / 64 * (95 / 64) * (159 / 64) * (223 / 64) := by norm_num
      linarith only [q, e3, n]
    exact neg (3 / 5 - 1) (by linarith only [d, es, s4, l6, g2]) (by norm_num)
  have hM : M = -2 ∨ M = -1 ∨ M = 0 ∨ M = 1 ∨ M = 2 := by omega
  rcases hM with h | h | h | h | h <;> rw [h] at hx <;> push_cast at hx
  · have a := hi_le (nopole (p := -5 / 2) (by norm_num)) v1
    have b := hi_le (nopole (p := -159 / 64) (by norm_num)) v2
    push_cast at a b
    have mem : ∀ z : ℝ, -5 / 2 ≤ z → z ≤
        -159 / 64 → z ∈ Set.Ioo (-((2 : ℕ) : ℝ) - 1) (-((2 : ℕ) : ℝ)) := by
      intro z z1 z2
      push_cast
      exact ⟨by linarith only [z1], by linarith only [z2]⟩
    have := lgam_le_seg (x := x) (lgam_convex_neg 2) (mem (-5 / 2) le_rfl (by norm_num))
      (mem (-159 / 64) (by norm_num) le_rfl) (by linarith only [hx, t1])
      (by linarith only [hx, t2])
    exact neg _ (this.trans (max_le a b)) le_rfl
  · -- `x = -1 + t`
    have hne : ∀ j : ℕ, j < 2 → x + j ≠ 0 := fun j _ h => hnp j (by linarith only [h])
    have d := lgam_down (m := 2) ht (by push_cast; linarith only [hx]) hne
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      add_zero] at d
    have e1 : |x| = 1 - t := by rw [abs_of_neg (by linarith only [hx, t2])]; linarith only [hx]
    have e2 : |x + 1| = -t := by rw [abs_of_neg (by linarith only [hx, t2])]; linarith only [hx]
    have p1 : (0 : ℝ) < 1 - t := by linarith only [t2]
    have p2 : (0 : ℝ) < -t := by linarith only [t2]
    have l : Real.log (1 - t) + Real.log (-t) ≤ 0 := by
      rw [← Real.log_mul p1.ne' p2.ne']
      refine Real.log_nonpos (mul_pos p1 p2).le ?_
      have := mul_le_mul (show 1 - t ≤ 3 / 2 by linarith only [t1])
        (show -t ≤ 1 / 2 by linarith only [t1]) p2.le (by norm_num)
      linarith only [this]
    rw [e1, e2] at d
    exact pos (1 / 2) (by linarith only [d, l, g1]) (by norm_num)
  · have hne : ∀ j : ℕ, j < 1 → x + j ≠ 0 := fun j _ h => hnp j (by linarith only [h])
    have d := lgam_down (m := 1) ht (by push_cast; linarith only [hx]) hne
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, add_zero] at d
    have l : Real.log (|x|) ≤ 0 := by
      refine Real.log_nonpos (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith only [hx, t1, t2]
    exact pos (1 / 2) (by linarith only [d, l, g1]) (by norm_num)
  · have e : x = 1 + t := by linarith only [hx]
    rw [e]
    exact (le_trans (by norm_num : (1 : ℝ) / 50 ≤ 1 / 2) g1).trans (le_abs_self _)
  · have a := hi_le (nopole (p := 3 / 2) (by norm_num)) v3
    have b := hi_le (nopole (p := 97 / 64) (by norm_num)) v4
    push_cast at a b
    have m : ∀ z : ℝ, 3 / 2 ≤ z → z ∈ Set.Ioi (0 : ℝ) := fun z hz => by
      show (0 : ℝ) < z
      linarith only [hz]
    have := lgam_le_seg (x := x) lgam_convex_pos (m (3 / 2) le_rfl) (m (97 / 64) (by norm_num))
      (by linarith only [hx, t1]) (by linarith only [hx, t2])
    exact neg _ (this.trans (max_le a b)) le_rfl

end Mathri.Lgamma
