/-
The kernel of the accurate path of the correctly rounded binary64 `exp2`, in 128-bit fixed point
on natural numbers (`Mathri.Exp2.F64.CR.Acc`): the error of `2^128 + R` against `2^128·2^f`, with
`f = (Y mod 2^128)/2^128 = i/64 + u`.

`A64DataOK` checks the data: `A[i]` is `⌊(2^(i/64) - 1)·2^128⌋`, exactly, by 64-th powers of
natural numbers, and `K[j-1]` lies within two units below `(log 2)^j/j!·2^128`, from the enclosure
`Mathri.Real.ln2Lo ≤ log 2 ≤ Mathri.Real.ln2Hi`. Every approximation is then from below:

    π - 4 ≤ p ≤ π,  π = (2^u - 1)·2^128   (Horner: 2 units; the series cut after u^13: 2 units)
    τ - 1 ≤ t ≤ τ,  τ = (2^(i/64) - 1)·2^128
    2^128·2^f - 11 ≤ 2^128 + R ≤ 2^128·2^f
-/
module

public import Mathri.Exp2.F64.CR.Acc
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Finset

set_option maxRecDepth 20000
set_option exponentiation.threshold 9000

/-! ## The check of the data -/

/-- `(2^128 + a)/2^128 ≤ 2^(i/64) < (2^128 + a + 1)/2^128`, by 64-th powers. -/
def a64AOK (i a : ℕ) : Bool :=
  decide ((2 ^ 128 + a) ^ 64 ≤ 2 ^ i * (2 ^ 128) ^ 64) &&
    decide (2 ^ i * (2 ^ 128) ^ 64 < (2 ^ 128 + a + 1) ^ 64)

/-- `c ≤ ln2Lo^j/j!·2^128` and `ln2Hi^j/j!·2^128 ≤ c + 2`, on natural numbers. -/
def a64KOK (j c : ℕ) : Bool :=
  decide (c * j.factorial * 2 ^ (128 * (j - 1)) ≤ 235865763225513294137944142764154484399 ^ j) &&
    decide (235865763225513294137944142764154484401 ^ j ≤ (c + 2) * j.factorial * 2 ^ (128 * (j - 1)))

/-- The data of the accurate path is right: 64 entries of `A`, 13 of `K`, each checked. -/
def A64DataOK (D : A64Data) : Bool :=
  D.A.length == 64 && D.K.length == 13 &&
    (List.range 64).all (fun i => a64AOK i (D.A.getD i 0)) &&
    (List.range 13).all (fun j => a64KOK (j + 1) (D.K.getD j 0))

private theorem A64DataOK_A {D : A64Data} (hD : A64DataOK D = true) {i : ℕ} (hi : i < 64) :
    a64AOK i (D.A.getD i 0) = true := by
  simp only [A64DataOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hD
  exact hD.1.2 i hi

private theorem A64DataOK_K {D : A64Data} (hD : A64DataOK D = true) {j : ℕ} (hj : j < 13) :
    a64KOK (j + 1) (D.K.getD j 0) = true := by
  simp only [A64DataOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hD
  exact hD.2 j hj

private theorem A64DataOK_Klen {D : A64Data} (hD : A64DataOK D = true) : D.K.length = 13 := by
  simp only [A64DataOK, Bool.and_eq_true, beq_iff_eq] at hD
  exact hD.1.1.2

private theorem a64AOK_spec {i a : ℕ} (h : a64AOK i a = true) :
    ((2 : ℝ) ^ 128 + a) / 2 ^ 128 ≤ (2 : ℝ) ^ ((i : ℝ) / 64) ∧
      (2 : ℝ) ^ ((i : ℝ) / 64) ≤ ((2 : ℝ) ^ 128 + a + 1) / 2 ^ 128 := by
  simp only [a64AOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((2 : ℝ) ^ 128 + a) ^ 64 ≤ 2 ^ i * (2 ^ 128) ^ 64 := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ i * (2 ^ 128) ^ 64 ≤ ((2 : ℝ) ^ 128 + a + 1) ^ 64 := by exact_mod_cast h2.le
  refine Mathri.Real.two_rpow_div_mem (j := i) (N := 64) (by norm_num) (by positivity) ?_ ?_
  · rw [div_pow, div_le_iff₀ (by positivity)]; exact h1'
  · rw [div_pow, le_div_iff₀ (by positivity)]; exact h2'

/-- `235865763225513294137944142764154484399 ≤ log 2·2^128 ≤ 235865763225513294137944142764154484401`. -/
theorem ln2_fixed :
    ((235865763225513294137944142764154484399 : ℕ) : ℝ) ≤ Real.log 2 * 2 ^ 128 ∧
      Real.log 2 * 2 ^ 128 ≤ ((235865763225513294137944142764154484401 : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  constructor
  · rwa [div_le_iff₀ (by positivity)] at h1
  · rwa [le_div_iff₀ (by positivity)] at h2

private theorem a64KOK_spec {j c : ℕ} (hj : 1 ≤ j) (h : a64KOK j c = true) :
    (c : ℝ) ≤ Real.log 2 ^ j / j.factorial * 2 ^ 128 ∧
      Real.log 2 ^ j / j.factorial * 2 ^ 128 ≤ c + 2 := by
  simp only [a64KOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l1, l2⟩ := ln2_fixed
  set L := Real.log 2
  set P : ℝ := (2 : ℝ) ^ (128 * (j - 1)) with hP
  have hP0 : 0 < P := by positivity
  have hF0 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have eP : (L * 2 ^ 128) ^ j = L ^ j * 2 ^ 128 * P := by
    rw [mul_pow, hP, ← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
  have h1' : (c : ℝ) * j.factorial * P ≤ (((235865763225513294137944142764154484399 : ℕ) ^ j : ℕ) : ℝ) := by
    rw [hP]; exact_mod_cast h1
  have h2' : (((235865763225513294137944142764154484401 : ℕ) ^ j : ℕ) : ℝ) ≤ ((c : ℝ) + 2) * j.factorial * P := by
    rw [hP]; exact_mod_cast h2
  push_cast at h1' h2'
  have l1' := pow_le_pow_left₀ (by positivity) l1 j
  have l2' := pow_le_pow_left₀ (by positivity) l2 j
  push_cast at l1' l2'
  rw [eP] at l1' l2'
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hF0]
    have : (c : ℝ) * j.factorial * P ≤ L ^ j * 2 ^ 128 * P := h1'.trans l1'
    exact le_of_mul_le_mul_right this hP0
  · rw [div_le_iff₀ hF0]
    have : L ^ j * 2 ^ 128 * P ≤ ((c : ℝ) + 2) * j.factorial * P := l2'.trans h2'
    exact le_of_mul_le_mul_right this hP0

/-! ## Products and Horner -/

theorem a64Mul_le (a b : ℕ) : (a64Mul a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 128 := by
  unfold a64Mul
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (a * b) (2 ^ 128)

theorem a64Mul_gt (a b : ℕ) : (a : ℝ) * b / 2 ^ 128 < a64Mul a b + 1 := by
  unfold a64Mul
  rw [div_lt_iff₀ (by positivity)]
  have := Nat.lt_div_mul_add (a := a * b) (show 0 < 2 ^ 128 by positivity)
  have h : a * b < (a * b / 2 ^ 128 + 1) * 2 ^ 128 := by rw [add_mul, one_mul]; exact this
  exact_mod_cast h

private theorem a64Hor_cons (U c : ℕ) (cs : List ℕ) : a64Hor U (c :: cs) = c + a64Mul U (a64Hor U cs) := by
  cases cs with
  | nil => simp [a64Hor, a64Mul]
  | cons => rfl

/-- **Horner, from below**: with coefficients within two units below `γ`, the scheme is within
four units below the polynomial (for `u = U/2^128 ≤ 1/4`). -/
private theorem a64Hor_bound {U : ℕ} (hU : (U : ℝ) / 2 ^ 128 ≤ 1 / 4) (γ : ℕ → ℝ) :
    ∀ (cs : List ℕ) (j0 : ℕ), (∀ i < cs.length, (cs.getD i 0 : ℝ) ≤ γ (j0 + i) ∧ γ (j0 + i) ≤ (cs.getD i 0 : ℝ) + 2) →
      (a64Hor U cs : ℝ) ≤ ∑ i ∈ range cs.length, γ (j0 + i) * ((U : ℝ) / 2 ^ 128) ^ i ∧
        ∑ i ∈ range cs.length, γ (j0 + i) * ((U : ℝ) / 2 ^ 128) ^ i ≤ (a64Hor U cs : ℝ) + 4
  | [], _, _ => by simp [a64Hor]
  | c :: cs, j0, h => by
    obtain ⟨ih1, ih2⟩ := a64Hor_bound hU γ cs (j0 + 1) (fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getD_cons_succ, show j0 + (i + 1) = j0 + 1 + i by omega] using this)
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    set u : ℝ := (U : ℝ) / 2 ^ 128 with hu
    have hsum : ∑ i ∈ range cs.length, γ (j0 + (i + 1)) * u ^ (i + 1) =
        u * ∑ i ∈ range cs.length, γ (j0 + 1 + i) * u ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j0 + (i + 1) = j0 + 1 + i by omega, pow_succ]; ring
    rw [a64Hor_cons, List.length_cons, sum_range_succ', hsum, pow_zero, mul_one, add_zero]
    have hm1 := a64Mul_le U (a64Hor U cs)
    have hm2 := a64Mul_gt U (a64Hor U cs)
    have e : (U : ℝ) * (a64Hor U cs) / 2 ^ 128 = u * a64Hor U cs := by rw [hu]; ring
    rw [e] at hm1 hm2
    have hu0 : 0 ≤ u := by positivity
    push_cast
    constructor
    · have := mul_le_mul_of_nonneg_left ih1 hu0
      linarith only [this, hm1, h0.1]
    · have := mul_le_mul_of_nonneg_left ih2 hu0
      have e2 : u * ((a64Hor U cs : ℝ) + 4) = u * a64Hor U cs + 4 * u := by ring
      linarith only [this, hm2, h0.2, e2, hU]

/-! ## The exponential -/

/-- The Taylor polynomial of degree 13 of the exponential, on `[0, 7/640]`. -/
private theorem exp_taylor13 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 640) :
    ∑ i ∈ range 14, y ^ i / i.factorial ≤ Real.exp y ∧
      Real.exp y ≤ ∑ i ∈ range 14, y ^ i / i.factorial + 2 / 2 ^ 128 := by
  refine ⟨Real.sum_le_exp_of_nonneg h0 14, ?_⟩
  have hb := Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; linarith) (n := 14) (by norm_num)
  rw [abs_of_nonneg h0] at hb
  have hy : y ^ 14 ≤ (7 / 640) ^ 14 := pow_le_pow_left₀ h0 h1 14
  have hc : ((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) = 15 / 1220496076800 := by
    norm_num [Nat.factorial]
  rw [hc] at hb
  have hk : ((7 : ℝ) / 640) ^ 14 * (15 / 1220496076800) ≤ 2 / 2 ^ 128 := by norm_num
  have := (abs_le.1 hb).2
  have hm : y ^ 14 * (15 / 1220496076800) ≤ (7 / 640) ^ 14 * (15 / 1220496076800) :=
    mul_le_mul_of_nonneg_right hy (by norm_num)
  linarith only [this, hm, hk]

theorem log2_lt : Real.log 2 < 7 / 10 := by
  have := ln2_fixed.2
  push_cast at this
  have h : (235865763225513294137944142764154484401 : ℝ) < 7 / 10 * 2 ^ 128 := by norm_num
  linarith only [this, h]

/-- **The polynomial**: `p = U·H/2^128` is within four units below `(2^u - 1)·2^128`. -/
private theorem a64P_spec {D : A64Data} (hD : A64DataOK D = true) {U : ℕ} (hU : U < 2 ^ 122) :
    (2 : ℝ) ^ 128 * ((2 : ℝ) ^ ((U : ℝ) / 2 ^ 128) - 1) - 4 ≤ a64Mul U (a64Hor U D.K) ∧
      (a64Mul U (a64Hor U D.K) : ℝ) ≤ (2 : ℝ) ^ 128 * ((2 : ℝ) ^ ((U : ℝ) / 2 ^ 128) - 1) := by
  set u : ℝ := (U : ℝ) / 2 ^ 128 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu64 : u ≤ 1 / 64 := by
    rw [hu, div_le_iff₀ (by positivity)]
    have : (U : ℝ) ≤ 2 ^ 122 := by exact_mod_cast hU.le
    linarith only [this]
  set γ : ℕ → ℝ := fun j => Real.log 2 ^ j / j.factorial * 2 ^ 128 with hγ
  have hK : ∀ i < D.K.length, (D.K.getD i 0 : ℝ) ≤ γ (1 + i) ∧ γ (1 + i) ≤ D.K.getD i 0 + 2 := by
    intro i hi
    rw [A64DataOK_Klen hD] at hi
    have := a64KOK_spec (by omega) (A64DataOK_K hD hi)
    rwa [hγ, add_comm 1 i]
  obtain ⟨hH1, hH2⟩ := a64Hor_bound (U := U) (by linarith only [hu64, hu]) γ D.K 1 hK
  rw [A64DataOK_Klen hD] at hH1 hH2
  set H := a64Hor U D.K
  set S := ∑ i ∈ range 13, γ (1 + i) * u ^ i
  -- `u·S` is the Taylor polynomial of `exp (u·log 2)`, less one, scaled
  set y := u * Real.log 2 with hy
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : u * S = 2 ^ 128 * (∑ i ∈ range 14, y ^ i / i.factorial - 1) := by
    rw [sum_range_succ', mul_sum, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hγ, hy, add_comm 1 i, mul_pow, pow_succ u]
    ring
  obtain ⟨hT1, hT2⟩ := exp_taylor13 (y := y) (by positivity) (by
    rw [hy]
    have := mul_le_mul hu64 log2_lt.le hl0.le (by norm_num)
    linarith only [this])
  have he : (2 : ℝ) ^ u = Real.exp y := by rw [Mathri.Real.two_rpow_eq, hy]
  rw [he]
  have hm1 := a64Mul_le U H
  have hm2 := a64Mul_gt U H
  have e : (U : ℝ) * H / 2 ^ 128 = u * H := by rw [hu]; ring
  rw [e] at hm1 hm2
  have h1 := mul_le_mul_of_nonneg_left hH1 hu0
  have h2 := mul_le_mul_of_nonneg_left hH2 hu0
  have e2 : u * ((H : ℝ) + 4) = u * H + 4 * u := by ring
  constructor
  · linarith only [hm2, h2, e2, hS, hT2, hu64]
  · linarith only [hm1, h1, hS, hT1]

/-! ## The kernel -/

/-- The last step, `R = t + p + t·p/2^128`, from `τ - 1 ≤ t ≤ τ` and `π - 4 ≤ p ≤ π`. -/
private theorem a64R_comb {t p : ℕ} {τ π : ℝ} (ht1 : τ - 1 ≤ t) (ht2 : (t : ℝ) ≤ τ) (hp1 : π - 4 ≤ p)
    (hp2 : (p : ℝ) ≤ π) (hτ : τ ≤ 2 ^ 128) (hπ : π ≤ 2 ^ 128) :
    τ + π + τ * π / 2 ^ 128 - 11 ≤ ((t + p + a64Mul t p : ℕ) : ℝ) ∧
      ((t + p + a64Mul t p : ℕ) : ℝ) ≤ τ + π + τ * π / 2 ^ 128 := by
  have hm1 := a64Mul_le t p
  have hm2 := a64Mul_gt t p
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hτ0 : 0 ≤ τ := ht0.trans ht2
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hup : (t : ℝ) * p ≤ τ * π := mul_le_mul ht2 hp2 hp0 hτ0
  have e1 : τ * (π - p) ≤ τ * 4 := mul_le_mul_of_nonneg_left (by linarith only [hp1]) hτ0
  have e2 : (p : ℝ) * (τ - t) ≤ π * 1 := mul_le_mul hp2 (by linarith only [ht1]) (by linarith only [ht2]) (hp0.trans hp2)
  have hlo : τ * π - t * p ≤ 5 * 2 ^ 128 := by
    have : τ * π - t * p = τ * (π - p) + p * (τ - t) := by ring
    linarith only [this, e1, e2, hτ, hπ]
  have d1 : (t : ℝ) * p / 2 ^ 128 ≤ τ * π / 2 ^ 128 := div_le_div_of_nonneg_right hup hS.le
  have d2 : τ * π / 2 ^ 128 - t * p / 2 ^ 128 ≤ 5 := by
    rw [← sub_div, div_le_iff₀ hS]; linarith only [hlo]
  push_cast
  constructor <;> linarith only [hm1, hm2, d1, d2, ht1, ht2, hp1, hp2]

/-- **The kernel**: `2^128 + R` is within 11 units below `2^128·2^f`, `f = (Y mod 2^128)/2^128`. -/
theorem a64KerY_spec {D : A64Data} (hD : A64DataOK D = true) (Y : ℕ) :
    (2 : ℝ) ^ 128 * (2 : ℝ) ^ (((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128) - 11 ≤ 2 ^ 128 + ((a64KerY D Y).1 : ℝ) ∧
      2 ^ 128 + ((a64KerY D Y).1 : ℝ) ≤ (2 : ℝ) ^ 128 * (2 : ℝ) ^ (((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128) := by
  unfold a64KerY
  simp only
  set U := Y % 2 ^ 122 with hUdef
  set i := Y / 2 ^ 122 % 64 with hidef
  have hU : U < 2 ^ 122 := Nat.mod_lt _ (by positivity)
  have hi : i < 64 := Nat.mod_lt _ (by norm_num)
  have hmod : Y % 2 ^ 128 = U + 2 ^ 122 * i := by
    rw [show (2 : ℕ) ^ 128 = 2 ^ 122 * 64 by norm_num, Nat.mod_mul]
  set t := D.A.getD i 0
  set p := a64Mul U (a64Hor U D.K)
  obtain ⟨hA1, hA2⟩ := a64AOK_spec (A64DataOK_A hD hi)
  obtain ⟨hp1, hp2⟩ := a64P_spec hD hU
  set T := (2 : ℝ) ^ ((i : ℝ) / 64)
  set P := (2 : ℝ) ^ ((U : ℝ) / 2 ^ 128)
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hT1 : 1 ≤ T := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i : ℝ) / 64 by positivity)
    rwa [Real.rpow_zero] at this
  have hT2 : T ≤ 2 := by
    have := Mathri.Real.two_rpow_le (show (i : ℝ) / 64 ≤ 1 by
      rw [div_le_one (by norm_num)]; exact_mod_cast hi.le)
    rwa [Real.rpow_one] at this
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (U : ℝ) / 2 ^ 128 by positivity)
    rwa [Real.rpow_zero] at this
  have hP2 : P ≤ 2 := by
    have := Mathri.Real.two_rpow_le (show (U : ℝ) / 2 ^ 128 ≤ 1 by
      rw [div_le_one hS]
      have : (U : ℝ) < 2 ^ 122 := by exact_mod_cast hU
      linarith only [this])
    rwa [Real.rpow_one] at this
  have ht1 : 2 ^ 128 * (T - 1) - 1 ≤ (t : ℝ) := by
    rw [le_div_iff₀ hS] at hA2; linarith only [hA2]
  have ht2 : (t : ℝ) ≤ 2 ^ 128 * (T - 1) := by
    rw [div_le_iff₀ hS] at hA1; linarith only [hA1]
  obtain ⟨hR1, hR2⟩ := a64R_comb ht1 ht2 hp1 hp2 (by linarith only [hT2]) (by linarith only [hP2])
  have hf : (2 : ℝ) ^ (((U + 2 ^ 122 * i : ℕ) : ℝ) / 2 ^ 128) = T * P := by
    rw [← Mathri.Real.two_rpow_add]
    congr 1
    push_cast
    ring
  rw [hmod, hf]
  have e : 2 ^ 128 * (T * P) = 2 ^ 128 + 2 ^ 128 * (T - 1) + 2 ^ 128 * (P - 1) +
      2 ^ 128 * (T - 1) * (2 ^ 128 * (P - 1)) / 2 ^ 128 := by
    field_simp; ring
  rw [e]
  constructor <;> linarith only [hR1, hR2]

/-- **The kernel** on `Y = a64Red w`. -/
private theorem a64Ker_spec {D : A64Data} (hD : A64DataOK D = true) (w : ℕ) :
    (2 : ℝ) ^ 128 * (2 : ℝ) ^ (((a64Red w % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128) - 11 ≤ 2 ^ 128 + ((a64Ker D w).1 : ℝ) ∧
      2 ^ 128 + ((a64Ker D w).1 : ℝ) ≤ (2 : ℝ) ^ 128 * (2 : ℝ) ^ (((a64Red w % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128) :=
  a64KerY_spec hD (a64Red w)

end Mathri.Exp2
