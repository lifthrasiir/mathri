/-
The series of the binary64 `atan2` accurate path: `|arctan ρ - ρ·S(ρ²)| ≤ 2ρ^37` for `0 ≤ ρ ≤ 1/2`
with `S` the first 18 terms (`b_arctan_trunc`), `S` is `1`-Lipschitz on `[0, 1/1000]`
(`b_serS_lip`), and the Horner scheme `bHor u bC` is within `2` of `F·S(u/F)` for `u ≤ F/8192`
(`b_hor`). As `Mathri.Atan.arctan_trunc` and `Mathri.Atan.hor_C`, at `F = 2^254`.
-/
module

public import Mathri.Atan2.F64.CR.AccInst
public import Mathri.Atan.F64.CR.AccThetaSer
public import Mathri.Atan.F64.CR.AccThetaJ

@[expose] public section

namespace Mathri.Atan2

open Mathri.Atan (serS serS_succ nd_le2 nd_gt2)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The truncation of the series of `arctan` after `m` terms. -/
theorem b_arctan_trunc (m : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    |Real.arctan ρ - ρ * serS (ρ ^ 2) 0 m| ≤ 2 * ρ ^ (2 * m + 1) := by
  have hs := Real.hasSum_arctan (x := ρ) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith)
  have ht := (hasSum_nat_add_iff' m).mpr hs
  have he : ρ * serS (ρ ^ 2) 0 m =
      ∑ i ∈ Finset.range m, (-1) ^ i * ρ ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    unfold serS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [neg_pow, ← pow_mul]
    ring
  rw [he]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left (ρ ^ (2 * m + 1))
  have hb : ∀ n : ℕ, |(-1) ^ (n + m) * ρ ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1 : ℕ) : ℝ)| ≤
      ρ ^ (2 * m + 1) * (ρ ^ 2) ^ n := by
    intro n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
      Nat.abs_cast]
    have e : ρ ^ (2 * (n + m) + 1) = ρ ^ (2 * m + 1) * (ρ ^ 2) ^ n := by ring
    rw [e]
    exact div_le_self (by positivity) (by norm_cast; omega)
  have hi : (1 - ρ ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; nlinarith
  have hp : ρ ^ (2 * m + 1) * (1 - ρ ^ 2)⁻¹ ≤ 2 * ρ ^ (2 * m + 1) := by
    have := mul_le_mul_of_nonneg_left hi (pow_nonneg h0 (2 * m + 1))
    linarith only [this]
  rw [abs_le]
  constructor
  · have := hasSum_le (fun n => neg_le_of_abs_le (hb n)) hg.neg ht
    linarith
  · have := hasSum_le (fun n => le_of_abs_le (hb n)) ht hg
    linarith

/-- `S` (18 terms) is `1`-Lipschitz on `[0, 1/1000]`. -/
theorem b_serS_lip {v w : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 1000) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 1000) :
    |serS v 0 18 - serS w 0 18| ≤ |v - w| := by
  unfold serS
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM : max |-v| |-w| ≤ 1 / 1000 := by
    rw [abs_neg, abs_neg, abs_of_nonneg hv0, abs_of_nonneg hw0]; exact max_le hv hw
  calc ∑ n ∈ Finset.range 18, |(-v) ^ n / (2 * ((0 : ℕ) + n : ℝ) + 1) -
          (-w) ^ n / (2 * ((0 : ℕ) + n : ℝ) + 1)|
      ≤ ∑ n ∈ Finset.range 18, |v - w| * (n * (1 / 1000) ^ (n - 1) / (2 * n + 1)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [← sub_div, abs_div, Nat.cast_zero, zero_add,
          abs_of_pos (show (0 : ℝ) < 2 * n + 1 by positivity), mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine (abs_pow_sub_pow_le (-v) (-w) n).trans ?_
        rw [show -v - -w = -(v - w) by ring, abs_neg, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hM _)
          (Nat.cast_nonneg _)
    _ = |v - w| * ∑ n ∈ Finset.range 18, (n * (1 / 1000 : ℝ) ^ (n - 1) / (2 * n + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |v - w| := by
        apply mul_le_of_le_one_right (abs_nonneg _)
        norm_num [Finset.sum_range_succ]

theorem b_serS_zero : serS 0 0 18 = 1 := by
  norm_num [serS, Finset.sum_range_succ]

/-! ## The Horner scheme -/

/-- One step of the scheme: `c - u·h/F` from `h`. -/
private theorem b_hor_step {u c h : ℕ} {k : ℕ} {H : ℝ} (hu : u * 8192 ≤ bF) (hk : k ≤ 17) (hh : h ≤ bF)
    (hc : |(c : ℝ) - 2 ^ 254 / (2 * k + 1)| ≤ 1 / 2) (hH : |(h : ℝ) - 2 ^ 254 * H| ≤ 2) :
    c - u * h / bF ≤ bF ∧
      |((c - u * h / bF : ℕ) : ℝ) - 2 ^ 254 * (1 / (2 * k + 1) + (-(u / 2 ^ 254)) * H)| ≤ 2 := by
  have hF : (0 : ℝ) < 2 ^ 254 := by positivity
  have hm1 := nd_le2 (u * h) 254
  have hm2 := nd_gt2 (u * h) 254
  have hu' : (u : ℝ) * 8192 ≤ 2 ^ 254 := by exact_mod_cast hu
  have hh' : (h : ℝ) ≤ 2 ^ 254 := by exact_mod_cast hh
  have hk' : (k : ℝ) ≤ 17 := by exact_mod_cast hk
  have hc' := abs_le.mp hc
  have hdiv1 : (2 : ℝ) ^ 254 / 35 ≤ 2 ^ 254 / (2 * k + 1) :=
    div_le_div_of_nonneg_left hF.le (by positivity) (by linarith only [hk'])
  have hdiv2 : (2 : ℝ) ^ 254 / (2 * k + 1) ≤ 2 ^ 254 :=
    div_le_self hF.le (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [Nat.cast_mul] at hm1 hm2
  have huh : (u : ℝ) * h ≤ u * 2 ^ 254 := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)
  have hmc : u * h / bF ≤ c := by
    have : ((u * h / 2 ^ 254 : ℕ) : ℝ) ≤ c := by
      have := nd_le2 (u * h) 254
      rw [Nat.cast_mul] at this
      have h3 : ((u * h / 2 ^ 254 : ℕ) : ℝ) * 2 ^ 254 ≤ c * 2 ^ 254 := by
        nlinarith only [this, huh, hu', hc'.1, hdiv1, hF]
      exact le_of_mul_le_mul_right h3 hF
    exact_mod_cast this
  have hcF : c ≤ bF := by
    have : (c : ℝ) < 2 ^ 254 + 1 := by linarith only [hc'.2, hdiv2]
    have : c < 2 ^ 254 + 1 := by exact_mod_cast this
    exact Nat.lt_succ_iff.mp this
  refine ⟨le_trans (Nat.sub_le _ _) hcF, ?_⟩
  rw [Nat.cast_sub hmc]
  generalize ((u * h / 2 ^ 254 : ℕ) : ℝ) = m at hm1 hm2 ⊢
  have e : (2 : ℝ) ^ 254 * (1 / (2 * k + 1) + (-(u / 2 ^ 254)) * H) =
      2 ^ 254 / (2 * k + 1) - u * H := by field_simp; ring
  rw [e]
  have hq : |(u : ℝ) * h / 2 ^ 254 - u * H| ≤ 1 / 4096 := by
    have e2 : (u : ℝ) * h / 2 ^ 254 - u * H = u / 2 ^ 254 * (h - 2 ^ 254 * H) := by
      field_simp
    rw [e2, abs_mul, abs_of_nonneg (by positivity)]
    have hv : (u : ℝ) / 2 ^ 254 ≤ 1 / 8192 := by
      rw [div_le_div_iff₀ hF (by norm_num)]; linarith only [hu']
    calc (u : ℝ) / 2 ^ 254 * |(h : ℝ) - 2 ^ 254 * H| ≤ 1 / 8192 * 2 :=
          mul_le_mul hv hH (abs_nonneg _) (by norm_num)
      _ = 1 / 4096 := by norm_num
  have hm1' : m ≤ u * h / 2 ^ 254 := by rw [le_div_iff₀ hF]; exact hm1
  have hm2' : u * h / 2 ^ 254 < m + 1 := by rw [div_lt_iff₀ hF]; linarith only [hm2]
  have hq' := abs_le.mp hq
  rw [abs_le]
  constructor <;> linarith only [hq'.1, hq'.2, hm1', hm2', hc'.1, hc'.2]

/-- The scheme on a list of coefficients `c_{k+i} ≈ F/(2(k+i)+1)`, `k + length ≤ 18`. -/
private theorem b_hor_err {u : ℕ} (hu : u * 8192 ≤ bF) : ∀ (L : List ℕ) (k : ℕ), L ≠ [] → k + L.length ≤ 18 →
    (∀ i < L.length, |(L.getD i 0 : ℝ) - 2 ^ 254 / (2 * ((k + i : ℕ) : ℝ) + 1)| ≤ 1 / 2) →
    bHor u L ≤ bF ∧ |(bHor u L : ℝ) - 2 ^ 254 * serS (u / 2 ^ 254) k L.length| ≤ 2
  | [], _, h, _, _ => absurd rfl h
  | [c], k, _, hk, hc => by
      have h0 := hc 0 (by simp)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      have hs : serS (u / 2 ^ 254) k 1 = 1 / (2 * k + 1) := by simp [serS]
      show c ≤ bF ∧ |(c : ℝ) - 2 ^ 254 * serS (u / 2 ^ 254) k 1| ≤ 2
      rw [hs, mul_one_div]
      have hc' := abs_le.mp h0
      refine ⟨?_, by rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2]⟩
      have hdiv : (2 : ℝ) ^ 254 / (2 * k + 1) ≤ 2 ^ 254 :=
        div_le_self (by positivity) (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have : (c : ℝ) < 2 ^ 254 + 1 := by linarith only [hc'.2, hdiv]
      have : c < 2 ^ 254 + 1 := by exact_mod_cast this
      exact Nat.lt_succ_iff.mp this
  | c :: c' :: cs, k, _, hk, hc => by
      have hk' : k + 1 + (c' :: cs).length ≤ 18 := by simp at hk ⊢; omega
      have ih := b_hor_err hu (c' :: cs) (k + 1) (List.cons_ne_nil _ _) hk' (fun i hi => by
        have := hc (i + 1) (by simp at hi ⊢; omega)
        rwa [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at this)
      have h0 := hc 0 (by simp)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      have hstep := b_hor_step (c := c) (k := k) hu (by simp at hk; omega) ih.1 h0 ih.2
      show c - u * bHor u (c' :: cs) / bF ≤ bF ∧
        |((c - u * bHor u (c' :: cs) / bF : ℕ) : ℝ) -
          2 ^ 254 * serS (u / 2 ^ 254) k (c' :: cs).length.succ| ≤ 2
      rw [Nat.succ_eq_add_one, serS_succ]
      exact hstep

/-- The scheme on the coefficients `bC`: within `2` of `F·S(u/F)`, and at most `F`. -/
theorem b_hor {u : ℕ} (hu : u * 8192 ≤ bF) :
    bHor u bC ≤ bF ∧ |(bHor u bC : ℝ) - 2 ^ 254 * serS (u / 2 ^ 254) 0 18| ≤ 2 := by
  have hne : bC ≠ [] := by
    intro h; have := bC_len; rw [h] at this; simp at this
  have := b_hor_err hu bC 0 hne (by rw [bC_len]) (fun i hi => by
    rw [bC_len] at hi
    have := bC_coef i hi
    rwa [Nat.zero_add])
  rwa [bC_len] at this

end Mathri.Atan2
