/-
The padded product slots of the fast paths' chains: the constants of p0's slots (`fac_vals`), the
product of a padded list (`prod_pad`), and a chain of ones (`ddChain_ones`).
-/
module

public import Mathri.Tgamma.F64.MidFn
public import Mathri.Tgamma.F64.Chain

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdMA)

set_option exponentiation.threshold 2000

/-- The constants of p0's slot `k`. -/
theorem fac_vals {k : ℕ} (hk : k < 8) :
    (Fin64 (f64w (facPC.getD k 0)) ∧ val (f64w (facPC.getD k 0)) = k + 1) ∧
    (Fin64 (f64w (facNC.getD k 0)) ∧ val (f64w (facNC.getD k 0)) = -k) ∧
    (Fin64 (f64w (facPA.getD k 0)) ∧ val (f64w (facPA.getD k 0)) = k + 3 / 2) ∧
    (Fin64 (f64w (facNA.getD k 0)) ∧ val (f64w (facNA.getD k 0)) = -1 / 2 - k) := by
  have h := List.all_eq_true.1 fac_words k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f1, v1⟩ := of_decodes h1
  obtain ⟨f2, v2⟩ := of_decodes h2
  obtain ⟨f3, v3⟩ := of_decodes h3
  obtain ⟨f4, v4⟩ := of_decodes h4
  push_cast at v1 v2 v3 v4
  exact ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩

/-- The word of `1`. -/
theorem one_vals : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have d : decodes wOne64 1 = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  push_cast at v
  exact ⟨f, v⟩

theorem half_vals : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  have d : decodes wHalf64 (1 / 2) = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  push_cast at v
  exact ⟨f, v⟩

/-- The product of a list padded with ones. -/
theorem prod_pad (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∏ j ∈ Finset.range n, (if j < m then a j else 1) = ∏ j ∈ Finset.range m, a j := by
  rw [← Finset.prod_subset (Finset.range_mono h) (fun j _ hj => by
    rw [Finset.mem_range] at hj; exact ite_eq_right hj)]
  exact Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)

/-- The slot `k` for `n ≥ 1`, `n = M`. -/
theorem slot_pos {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) {k : ℕ} (hk : k < 8) :
    tgFac true x r k =
      if k < M.toNat - 1 then x - f64w (facPC.getD k 0) else f64w wOne64 := by
  obtain ⟨-, -, ⟨fa, va⟩, -⟩ := fac_vals hk
  have e : f64w (facPA.getD k 0) < r ↔ k < M.toNat - 1 := by
    rw [lt_iff fa fr, va, vr]
    constructor
    · intro h
      have h1 : ((k : ℤ) + 1 : ℝ) < (M : ℝ) := by push_cast; linarith only [h]
      have h2 : (k : ℤ) + 1 < M := by exact_mod_cast h1
      omega
    · intro h
      have h2 : (k : ℤ) + 2 ≤ M := by omega
      have h1 : (k : ℝ) + 2 ≤ M := by exact_mod_cast h2
      linarith only [h1]
  unfold tgFac
  simp only [↓reduceIte, decide_eq_true_eq, e]

/-- The slot `k` for `n ≤ 0`, `n = M`. -/
theorem slot_neg {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) {k : ℕ} (hk : k < 8) :
    tgFac false x r k =
      if k < (-M).toNat then x - f64w (facNC.getD k 0) else f64w wOne64 := by
  obtain ⟨-, -, -, ⟨fa, va⟩⟩ := fac_vals hk
  have e : r < f64w (facNA.getD k 0) ↔ k < (-M).toNat := by
    rw [lt_iff fr fa, va, vr]
    constructor
    · intro h
      have h1 : (M : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith only [h]
      have h2 : M < -(k : ℤ) := by exact_mod_cast h1
      omega
    · intro h
      have h2 : M + 1 ≤ -(k : ℤ) := by omega
      have h1 : (M : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast h2
      linarith only [h1]
  unfold tgFac
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, e]

/-- A step by `1` keeps the values. -/
theorem ddMD_one (nf : Bool) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (h0 : 1 / 2 ^ 400 ≤ |val h|) (h1 : |val h| ≤ 2 ^ 64) (l1 : |val l| ≤ 2 ^ 64) :
    Fin64 (ddMD nf h l (f64w wOne64)).1 ∧ Fin64 (ddMD nf h l (f64w wOne64)).2 ∧
      val (ddMD nf h l (f64w wOne64)).1 = val h ∧
      val (ddMD nf h l (f64w wOne64)).2 = val l := by
  obtain ⟨fo, vo⟩ := one_vals
  have c : (1 : ℝ) / 2 ^ 400 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have o1 : 1 / 2 ^ 400 ≤ |val (f64w wOne64)| := by rw [vo, abs_one]; exact c
  have o2 : |val (f64w wOne64)| ≤ 2 ^ 64 := by
    rw [vo, abs_one]; exact one_le_pow₀ (by norm_num)
  obtain ⟨fp, fe, ve⟩ := tg_tp nf fh fo h0 h1 o1 o2
  have vp : val (h * f64w wOne64) = val h := by
    rw [mul_val fp, vo, mul_one, roundAt_of_onGrid (onGrid_val fh)]
  rw [vo, mul_one, vp, sub_self] at ve
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have lb : |val l| ≤ 2 ^ (1023 : ℤ) := l1.trans big
  unfold ddMD
  cases nf
  · have z : val l * val (f64w wOne64) + val (pdTP false h (f64w wOne64) (h * f64w wOne64)) =
        val l := by rw [vo, mul_one, ve, add_zero]
    have ff := fma_fin fl fo fe (by rw [z]; exact lb)
    refine ⟨fp, ff, vp, ?_⟩
    show val (ExecFloat.Binary.fma l (f64w wOne64) _) = val l
    rw [fma_val ff, z, roundAt_of_onGrid (onGrid_val fl)]
  · have z : val l * val (f64w wOne64) = val l := by rw [vo, mul_one]
    have fm : Fin64 (l * f64w wOne64) := mul_fin fl fo (by rw [z]; exact lb)
    have vm : val (l * f64w wOne64) = val l := by
      rw [mul_val fm, z, roundAt_of_onGrid (onGrid_val fl)]
    have za : val (l * f64w wOne64) + val (pdTP true h (f64w wOne64) (h * f64w wOne64)) =
        val l := by rw [vm, ve, add_zero]
    have fa := add_fin fm fe (by rw [za]; exact lb)
    refine ⟨fp, fa, vp, ?_⟩
    show val (l * f64w wOne64 + _) = val l
    rw [add_val fa, za, roundAt_of_onGrid (onGrid_val fl)]

/-- A chain of ones keeps the values. -/
theorem ddChain_ones (nf : Bool) : ∀ (n : ℕ) {h l : Binary64}, Fin64 h → Fin64 l →
    1 / 2 ^ 400 ≤ |val h| → |val h| ≤ 2 ^ 64 → |val l| ≤ 2 ^ 64 →
    let P := ddChain nf (h, l) (List.replicate n (f64w wOne64))
    Fin64 P.1 ∧ Fin64 P.2 ∧ val P.1 = val h ∧ val P.2 = val l
  | 0, _, _, fh, fl, _, _, _ => ⟨fh, fl, rfl, rfl⟩
  | n + 1, h, l, fh, fl, h0, h1, l1 => by
    intro P
    obtain ⟨a, b, c, d⟩ := ddMD_one nf fh fl h0 h1 l1
    have ih := ddChain_ones nf n a b (by rw [c]; exact h0) (by rw [c]; exact h1)
      (by rw [d]; exact l1)
    have e : P = ddChain nf (ddMD nf h l (f64w wOne64)) (List.replicate n (f64w wOne64)) := rfl
    rw [e]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    exact ⟨i1, i2, i3.trans c, i4.trans d⟩

end Mathri.Tgamma
