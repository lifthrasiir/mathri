/-
The slots of the binary64 `tgamma`'s middle path (`Mathri.Tgamma.tgFac`) and the products they make:

* `tgFac_pos`: slot `k` is `x - (k + 1)` if `k + 1 < n`, else `1`;
* `tgFac_neg`: slot `k` is `x + k` if `k < -n`, else `1`;
* `gamma_add_nat`: `Γ(y + m) = Γ(y)·∏_{i<m} (y + i)`.
-/
module

public import Mathri.Tgamma.F64.MidFn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem list_prod_range (f : ℕ → ℝ) : ∀ n : ℕ,
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.prod_range_succ, Finset.prod_range_succ, list_prod_range f n]

/-- A product with the slots from `m` on masked to `1`. -/
theorem prod_mask (g : ℕ → ℝ) {m : ℕ} (hm : m ≤ 8) :
    ∏ k ∈ Finset.range 8, (if k < m then g k else 1) = ∏ k ∈ Finset.range m, g k := by
  rw [← Finset.prod_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `Γ(y + m) = Γ(y)·∏_{i<m} (y + i)`. -/
theorem gamma_add_nat (y : ℝ) (hy : ∀ i : ℕ, y + i ≠ 0) : ∀ m : ℕ,
    Real.Gamma (y + m) = Real.Gamma y * ∏ i ∈ Finset.range m, (y + i)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, ← mul_assoc, ← gamma_add_nat y hy m, mul_comm _ (y + m)]
    push_cast
    rw [← add_assoc, Real.Gamma_add_one (hy m)]

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

private theorem slot_words (k : ℕ) (hk : k < 8) :
    (Fin64 (f64w (facPC.getD k 0)) ∧ val (f64w (facPC.getD k 0)) = ((k + 1 : ℚ) : ℝ)) ∧
    (Fin64 (f64w (facNC.getD k 0)) ∧ val (f64w (facNC.getD k 0)) = ((-k : ℚ) : ℝ)) ∧
    (Fin64 (f64w (facPA.getD k 0)) ∧ val (f64w (facPA.getD k 0)) = ((k + 3 / 2 : ℚ) : ℝ)) ∧
    (Fin64 (f64w (facNA.getD k 0)) ∧ val (f64w (facNA.getD k 0)) = ((-1 / 2 - k : ℚ) : ℝ)) := by
  have h := List.all_eq_true.1 fac_words k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨of_decodes h1, of_decodes h2, of_decodes h3, of_decodes h4⟩

private theorem one_spec : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨-, -, ⟨f, v⟩, -⟩ := tg_consts
  exact ⟨f, by rw [v]; norm_num⟩

/-- **A slot for `n ≥ 1`.** -/
theorem tgFac_pos {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hx : |val x| < 17 / 2) {k : ℕ} (hk : k < 8) :
    Fin64 (tgFac true x r k) ∧
      val (tgFac true x r k) = (if (k : ℤ) + 1 < n then val x - (k + 1) else 1) ∧
      1 / 2 ≤ |val (tgFac true x r k)| ∧ |val (tgFac true x r k)| ≤ 9 := by
  obtain ⟨⟨fc, vc⟩, -, ⟨fa, va⟩, -⟩ := slot_words k hk
  push_cast at vc va
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨hn1', hn2'⟩ := abs_le.1 hn
  unfold tgFac
  simp only [ite_true]
  by_cases hc : (k : ℤ) + 1 < n
  · have hlt : val (f64w (facPA.getD k 0)) < val r := by
      rw [va, hr]; have : ((k : ℤ) + 2 : ℝ) ≤ n := by exact_mod_cast hc
      push_cast at this; linarith only [this]
    rw [ite_t ((ltd fa fr).2 hlt), ite_t hc]
    have hc' : ((k : ℝ) + 2) ≤ n := by exact_mod_cast hc
    have hv : |val x - (k + 1)| ≤ |val x| := by
      rw [abs_of_pos (by linarith only [hc', hn1']), abs_of_pos (by linarith only [hc', hn1',
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
      linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨ff, vf⟩ := sub_int_exact fx fc (M := k + 1) (by rw [vc]; push_cast; ring)
      (by push_cast; exact hv) (by
        have : (1 / 2 : ℝ) ≤ |val x| := by
          rw [abs_of_pos (by linarith only [hc', hn1', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
          linarith only [hc', hn1', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        linarith only [this]) (by linarith only [hx])
    push_cast at vf
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [vf, abs_of_pos (by linarith only [hc', hn1'])]; linarith only [hc', hn1']
    · rw [vf]; rw [abs_le]; constructor <;>
        linarith only [hc', hn1', hn2', (abs_le.1 hx.le).2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hge : ¬ val (f64w (facPA.getD k 0)) < val r := by
      rw [va, hr]; have : (n : ℝ) ≤ (k : ℤ) + 1 := by exact_mod_cast not_lt.1 hc
      push_cast at this; linarith only [this]
    rw [ite_f (fun h => hge ((ltd fa fr).1 h)), ite_f hc]
    exact ⟨f1, v1, by rw [v1]; norm_num, by rw [v1]; norm_num⟩

/-- **A slot for `n ≤ 0`.** -/
theorem tgFac_neg {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hx : |val x| < 17 / 2) {k : ℕ} (hk : k < 8) :
    Fin64 (tgFac false x r k) ∧
      val (tgFac false x r k) = (if (k : ℤ) < -n then val x + k else 1) ∧
      1 / 2 ≤ |val (tgFac false x r k)| ∧ |val (tgFac false x r k)| ≤ 9 := by
  obtain ⟨-, ⟨fc, vc⟩, -, ⟨fa, va⟩⟩ := slot_words k hk
  push_cast at vc va
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨hn1', hn2'⟩ := abs_le.1 hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold tgFac
  simp only [Bool.false_eq_true, ite_false]
  by_cases hc : (k : ℤ) < -n
  · have hc' : (k : ℝ) + 1 ≤ -n := by
      have : (k : ℤ) + 1 ≤ -n := hc
      exact_mod_cast this
    have hlt : val r < val (f64w (facNA.getD k 0)) := by
      rw [va, hr]; linarith only [hc']
    rw [ite_t ((ltd fr fa).2 hlt), ite_t hc]
    have hv : |val x - (-(k : ℤ) : ℤ)| ≤ |val x| := by
      push_cast
      rw [abs_of_neg (by linarith only [hc', hn2']), abs_of_neg (by linarith only [hc', hn2', hk0])]
      linarith only [hk0]
    obtain ⟨ff, vf⟩ := sub_int_exact fx fc (M := -(k : ℤ)) (by rw [vc]; push_cast; ring) hv (by
        have : (1 / 2 : ℝ) ≤ |val x| := by
          rw [abs_of_neg (by linarith only [hc', hn2', hk0])]; linarith only [hc', hn2', hk0]
        linarith only [this]) (by linarith only [hx])
    push_cast at vf
    rw [sub_neg_eq_add] at vf
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [vf, abs_of_neg (by linarith only [hc', hn2'])]; linarith only [hc', hn2']
    · rw [vf]; rw [abs_le]; constructor <;>
        linarith only [hc', hn1', hn2', (abs_le.1 hx.le).1, hk0]
  · have hge : ¬ val r < val (f64w (facNA.getD k 0)) := by
      rw [va, hr]; have : (-n : ℝ) ≤ k := by
        have : -n ≤ (k : ℤ) := not_lt.1 hc
        exact_mod_cast this
      linarith only [this]
    rw [ite_f (fun h => hge ((ltd fr fa).1 h)), ite_f hc]
    exact ⟨f1, v1, by rw [v1]; norm_num, by rw [v1]; norm_num⟩

end Mathri.Tgamma
