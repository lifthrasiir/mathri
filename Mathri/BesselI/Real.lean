/-
The series of `I₀` and `I₁` in `t = x²`: `I_ν(x) = x^ν·serF ν x²` for `ν ∈ {0, 1}`, with the positive
coefficients `1/bD ν k`, `bD ν k = 2^ν·4^k·k!·(k+ν)!`.

* `serS ν t j n`: the sum of `n + 1` coefficients from the `j`-th on, in Horner's form, at most the
  whole series (`serS_le`);
* `ser_tail`: what `n + 1` terms leave out is at most `2^-30` of the series, under the check
  `tailOK` on integers: at the end `T` of the range of `t` the first term left out is below `2^-31` of
  the `m`-th, and the later ones at least halve.
-/
module

public import Mathri.BesselI.Spec
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.BesselI

/-- The reciprocal of the `k`-th coefficient. -/
def bD (ν k : ℕ) : ℕ := 2 ^ ν * 4 ^ k * (k.factorial * (k + ν).factorial)

theorem bD_pos (ν k : ℕ) : 0 < bD ν k := by unfold bD; positivity

theorem bD_succ (ν k : ℕ) : bD ν (k + 1) = 4 * ((k + 1) * (k + 1 + ν)) * bD ν k := by
  unfold bD
  rw [show k + 1 + ν = (k + ν) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring

/-- The `k`-th coefficient. -/
noncomputable def bC (ν k : ℕ) : ℝ := 1 / (bD ν k : ℝ)

theorem bC_pos (ν k : ℕ) : 0 < bC ν k := by
  have : (0 : ℝ) < bD ν k := by exact_mod_cast bD_pos ν k
  unfold bC; positivity

theorem bC_succ (ν k : ℕ) : bC ν (k + 1) * (4 * (k + 1) ^ 2) ≤ bC ν k := by
  have h : (0 : ℝ) < bD ν k := by exact_mod_cast bD_pos ν k
  unfold bC
  rw [bD_succ]; push_cast
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) h]
  have : (0 : ℝ) ≤ (k + 1) * ν * bD ν k := by positivity
  linarith only [this]

theorem bC_anti (ν k : ℕ) : bC ν (k + 1) ≤ bC ν k := by
  refine le_trans ?_ (bC_succ ν k)
  refine le_mul_of_one_le_right (bC_pos _ _).le ?_
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  linarith only [this, h2]

theorem bC_add_le (ν j i : ℕ) : bC ν (j + i) ≤ bC ν i := by
  induction j with
  | zero => rw [Nat.zero_add]
  | succ j ih => rw [show j + 1 + i = (j + i) + 1 by omega]; exact (bC_anti _ _).trans ih

/-- The series in `t`. -/
noncomputable def serF (ν : ℕ) (t : ℝ) : ℝ := ∑' k : ℕ, bC ν k * t ^ k

theorem ser_summable (ν : ℕ) {t : ℝ} (ht : 0 ≤ t) : Summable fun k => bC ν k * t ^ k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (bC_pos _ _).le (pow_nonneg ht _))
    (fun k => ?_) (Real.summable_pow_div_factorial t)
  rw [mul_comm, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
  unfold bC
  have h0 : 0 < k.factorial := Nat.factorial_pos _
  refine one_div_le_one_div_of_le (by exact_mod_cast h0) ?_
  have : k.factorial ≤ bD ν k := by
    unfold bD
    have h1 : 0 < 2 ^ ν * 4 ^ k * (k + ν).factorial := by positivity
    calc k.factorial ≤ k.factorial * (2 ^ ν * 4 ^ k * (k + ν).factorial) := Nat.le_mul_of_pos_right _ h1
      _ = _ := by ring
  exact_mod_cast this

theorem i0R_eq (x : ℝ) : i0R x = serF 0 (x ^ 2) := by
  unfold i0R serF
  refine tsum_congr fun k => ?_
  unfold bC bD
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [Nat.add_zero, pow_mul, div_pow, div_pow]; push_cast
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp

theorem i1R_eq (x : ℝ) : i1R x = x * serF 1 (x ^ 2) := by
  unfold i1R serF
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold bC bD
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
  rw [pow_succ, pow_mul, div_pow, div_pow]; push_cast
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp

/-- `n + 1` coefficients from the `j`-th on, by Horner's scheme. -/
noncomputable def serS (ν : ℕ) (t : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => bC ν j
  | n + 1 => serS ν t (j + 1) n * t + bC ν j

theorem serS_eq (ν : ℕ) (t : ℝ) (n : ℕ) :
    ∀ j, serS ν t j n = ∑ i ∈ Finset.range (n + 1), bC ν (j + i) * t ^ i := by
  induction n with
  | zero => intro j; simp [serS]
  | succ n ih =>
    intro j
    rw [serS, ih, Finset.sum_range_succ' _ (n + 1), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by omega]; ring
    · simp

theorem serS_le (ν : ℕ) {t : ℝ} (ht : 0 ≤ t) (j n : ℕ) : serS ν t j n ≤ serF ν t := by
  rw [serS_eq]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (bC_add_le ν j i) (pow_nonneg ht i)) ?_
  exact (ser_summable ν ht).sum_le_tsum _
    fun k _ => mul_nonneg (bC_pos _ _).le (pow_nonneg ht _)

theorem bC_le_serS (ν : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∀ (n j : ℕ), bC ν j ≤ serS ν t j n
  | 0, _ => le_rfl
  | n + 1, j => by
    have := mul_nonneg ((bC_pos ν (j + 1)).le.trans (bC_le_serS ν ht n (j + 1))) ht
    rw [serS]; linarith only [this]

theorem serS_mono (ν : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (j n : ℕ) :
    serS ν s j n ≤ serS ν t j n := by
  rw [serS_eq, serS_eq]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h i) (bC_pos _ _).le

theorem serF_mono (ν : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : serF ν s ≤ serF ν t :=
  (ser_summable ν hs).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h i)
    (bC_pos _ _).le) (ser_summable ν (hs.trans h))

/-- The check behind `ser_tail`. -/
def tailOK (ν T m n : ℕ) : Bool :=
  decide (T ≤ 2 * (n + 2) ^ 2) && decide (m ≤ n) &&
    decide (2 * T ^ (n + 1 - m) * bD ν m * 2 ^ 30 ≤ bD ν (n + 1))

theorem ser_tail {ν T m n : ℕ} (h : tailOK ν T m n = true) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    serF ν t - serS ν t 0 n ≤ 1 / 2 ^ 30 * serF ν t := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs := ser_summable ν ht
  have e := hs.sum_add_tsum_nat_add (n + 1)
  have hS : serS ν t 0 n = ∑ i ∈ Finset.range (n + 1), bC ν i * t ^ i := by
    rw [serS_eq]; simp
  have hT1 : (T : ℝ) ≤ 2 * ((n : ℝ) + 2) ^ 2 := by exact_mod_cast h1
  -- the terms left out at least halve
  have hq : ∀ i : ℕ, bC ν (i + (n + 1)) * t ^ (i + (n + 1)) ≤
      bC ν (n + 1) * t ^ (n + 1) * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have b := bC_succ ν (i + (n + 1))
      have c0 := (bC_pos ν (i + (n + 1) + 1)).le
      have k1 : t ≤ 2 * (((i + (n + 1) : ℕ) : ℝ) + 1) ^ 2 := by
        refine (hT.trans hT1).trans ?_
        have : (n : ℝ) + 2 ≤ ((i + (n + 1) : ℕ) : ℝ) + 1 := by
          push_cast; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith only [this]
        have h0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
        have := pow_le_pow_left₀ h0 this 2
        linarith only [this]
      have k2 : bC ν (i + (n + 1) + 1) * t ≤ bC ν (i + (n + 1)) * (1 / 2) := by
        have := mul_le_mul_of_nonneg_left k1 c0
        linarith only [this, b]
      have k3 := mul_le_mul_of_nonneg_right k2 (pow_nonneg ht (i + (n + 1)))
      rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by omega, pow_succ t, pow_succ (1 / 2 : ℝ)]
      linarith only [k3, ih]
  have hs' := (summable_nat_add_iff (n + 1)).2 hs
  have hg : Summable fun i : ℕ => bC ν (n + 1) * t ^ (n + 1) * (1 / 2 : ℝ) ^ i :=
    summable_geometric_two.mul_left _
  have h4 := hs'.tsum_le_tsum hq hg
  rw [tsum_mul_left, tsum_geometric_two] at h4
  -- and the first is small against the `m`-th
  have h5 : bC ν m * t ^ m ≤ serF ν t :=
    hs.le_tsum m fun k _ => mul_nonneg (bC_pos _ _).le (pow_nonneg ht _)
  have h6 : bC ν (n + 1) * t ^ (n + 1) * 2 ≤ 1 / 2 ^ 30 * (bC ν m * t ^ m) := by
    have d0 : (0 : ℝ) < bD ν m := by exact_mod_cast bD_pos ν m
    have d1 : (0 : ℝ) < bD ν (n + 1) := by exact_mod_cast bD_pos ν (n + 1)
    have h3' : 2 * (T : ℝ) ^ (n + 1 - m) * bD ν m * 2 ^ 30 ≤ bD ν (n + 1) := by exact_mod_cast h3
    have k : 2 * t ^ (n + 1 - m) * bD ν m * 2 ^ 30 ≤ bD ν (n + 1) := by
      refine le_trans ?_ h3'
      gcongr
    have k' : bC ν (n + 1) * 2 * t ^ (n + 1 - m) ≤ 1 / 2 ^ 30 * bC ν m := by
      unfold bC
      rw [show 1 / (bD ν (n + 1) : ℝ) * 2 * t ^ (n + 1 - m) = 2 * t ^ (n + 1 - m) / bD ν (n + 1) by ring,
        show 1 / 2 ^ 30 * (1 / (bD ν m : ℝ)) = 1 / (2 ^ 30 * bD ν m) by field_simp,
        div_le_div_iff₀ d1 (by positivity)]
      linarith only [k]
    have := mul_le_mul_of_nonneg_right k' (pow_nonneg ht m)
    have e2 : t ^ (n + 1) = t ^ (n + 1 - m) * t ^ m := by rw [← pow_add]; congr 1; omega
    rw [e2]; linarith only [this]
  have e3 : serF ν t = serS ν t 0 n + ∑' i, bC ν (i + (n + 1)) * t ^ (i + (n + 1)) := by
    rw [hS]; exact e.symm
  linarith only [e3, h4, h5, h6]

/-! ## Values on rationals -/

/-- `serS` on rationals. -/
def serQ (ν : ℕ) (t : ℚ) (j : ℕ) : ℕ → ℚ
  | 0 => 1 / (bD ν j : ℚ)
  | n + 1 => serQ ν t (j + 1) n * t + 1 / (bD ν j : ℚ)

theorem serQ_cast (ν : ℕ) (t : ℚ) (n : ℕ) : ∀ j, serS ν (t : ℝ) j n = (serQ ν t j n : ℝ) := by
  induction n with
  | zero => intro j; simp [serS, serQ, bC]
  | succ n ih => intro j; rw [serS, serQ, ih]; push_cast; rfl

end Mathri.BesselI
