/-
The binary64 `tgamma`'s middle path for `n = round(x) ≥ 1`: `Γ(x) = Γ(1 + t)·(x - 1)·…·(x - (n - 1))`,
the chain from the normalised cell, then `RN(h + l)`, within one ulp (`tgMid_pos`).
-/
module

public import Mathri.Tgamma.F64.MidSlots
public import Mathri.Tgamma.F64.MidNorm

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The slots' product for `n ≥ 1`. -/
theorem prod_pos {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hn1 : 1 ≤ n) (hx : |val x| < 17 / 2) :
    (((List.range 8).map fun k => tgFac true x r k).map val).prod =
      ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) := by
  have hn8 : n ≤ 8 := by
    have h1 := (abs_le.1 hn).1
    have h2 := (abs_lt.1 hx).2
    have : (n : ℝ) < 9 := by linarith only [h1, h2]
    have : n < 9 := by exact_mod_cast this
    omega
  rw [List.map_map, list_prod_range]
  rw [← prod_mask (fun k => val x - (k + 1)) (show (n - 1).toNat ≤ 8 by omega)]
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨-, v, -⟩ := tgFac_pos fx fr hr hn hx (Finset.mem_range.1 hk)
  simp only [Function.comp, v]
  congr 1
  apply propext; omega

/-- `Γ(x) = Γ(1 + t)·∏_{k < n - 1} (x - (k + 1))`. -/
theorem gamma_pos {X : ℝ} {n : ℤ} (hn : |X - n| ≤ 1 / 2) (hn1 : 1 ≤ n) :
    Real.Gamma X = Real.Gamma (1 + (X - n)) * ∏ k ∈ Finset.range (n - 1).toNat, (X - (k + 1)) := by
  set m := (n - 1).toNat with hm
  have hmn : (m : ℝ) = n - 1 := by
    have : (m : ℤ) = n - 1 := by omega
    exact_mod_cast this
  have h0 := (abs_le.1 hn).1
  have hy : ∀ i : ℕ, 1 + (X - n) + i ≠ 0 := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    intro h; linarith only [h, h0, this]
  have g := gamma_add_nat (1 + (X - n)) hy m
  rw [hmn, show 1 + (X - n) + (n - 1) = X by ring] at g
  rw [g, ← Finset.prod_range_reflect (fun k : ℕ => X - (k + 1)) m]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, hmn]; ring

/-- **The middle path for `n ≥ 1`.** -/
theorem tgMid_pos (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (hn1 : 1 ≤ n)
    (fg1 : Fin64 (tgG x).1) (fg2 : Fin64 (tgG x).2)
    (hg : |val (tgG x).1 + val (tgG x).2 - Real.Gamma (1 + (val x - n))| ≤
      1 / 2 ^ 57 * Real.Gamma (1 + (val x - n)))
    (hg2 : |val (tgG x).2| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ Real.Gamma (1 + (val x - n)))
    (hg1 : |val (tgG x).1| ≤ 5) :
    Fin64 (tgMid nf x) ∧ |val (tgMid nf x) - Real.Gamma (val x)| ≤ ulp (Real.Gamma (val x)) := by
  obtain ⟨-, -, -, ⟨fh, vh⟩⟩ := tg_consts
  have hpos : decide (f64w wHalf64 < tgR x) = true := by
    rw [decide_eq_true_iff]; refine (lt_iff fh fr).2 ?_
    rw [vh, vr]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast; linarith only [this]
  obtain ⟨hD, -, -, hG6⟩ := tg_norm fg1 fg2 hg hg2 hG hg1
  set G := Real.Gamma (1 + (val x - n))
  have hfs : ∀ f ∈ (List.range 8).map fun k => tgFac true x (tgR x) k,
      Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    obtain ⟨a, -, b, c⟩ := tgFac_pos fx fr vr hn hx (List.mem_range.1 hk)
    exact ⟨a, b, c⟩
  have hG0 : 0 ≤ G := by linarith only [hG]
  have hch := ddChain_spec nf _ hD hfs (by norm_num) (by norm_num)
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; rw [abs_of_nonneg hG0]; linarith only [hG])
    (by simp only [List.length_map, List.length_range]; rw [abs_of_nonneg hG0]; linarith only [hG6])
  simp only [List.length_map, List.length_range] at hch
  rw [prod_pos fx fr vr hn hn1 hx, ← gamma_pos hn hn1] at hch
  obtain ⟨fh8, fl8, he, -⟩ := hch
  -- `|Γ(x)| ≤ 6·9^8`
  have hGx : |Real.Gamma (val x)| ≤ 2 ^ 100 := by
    have hn8 : (n - 1).toNat ≤ 8 := by
      have h1 := (abs_le.1 hn).1
      have h2 := (abs_lt.1 hx).2
      have : (n : ℝ) < 9 := by linarith only [h1, h2]
      have : n < 9 := by exact_mod_cast this
      omega
    rw [gamma_pos hn hn1, abs_mul, abs_of_nonneg hG0, Finset.abs_prod]
    have h1 : ∏ k ∈ Finset.range (n - 1).toNat, |val x - (k + 1)| ≤
        (Finset.range (n - 1).toNat).prod (fun _ => (9 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => ?_
      have hkm := Finset.mem_range.1 hk
      have hk' : (k : ℝ) + 2 ≤ n := by
        have : (k : ℤ) + 2 ≤ n := by omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_le]; constructor <;> linarith only [hk', hk0, (abs_le.1 hn).1, (abs_lt.1 hx).2]
    rw [Finset.prod_const, Finset.card_range] at h1
    have h2 : (9 : ℝ) ^ (n - 1).toNat ≤ 9 ^ 8 := pow_le_pow_right₀ (by norm_num) hn8
    have h3 : 0 ≤ ∏ k ∈ Finset.range (n - 1).toNat, |val x - (k + 1)| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have h4 := mul_le_mul hG6 (h1.trans h2) h3 (by norm_num)
    linarith only [h4]
  unfold tgMid
  simp only [hpos, ite_true]
  exact tg_last fh8 fl8 (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hGx

end Mathri.Tgamma
