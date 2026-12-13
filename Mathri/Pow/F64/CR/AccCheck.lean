/-
The checks of the data of the accurate path of the correctly rounded binary64 `pow`
(`Mathri.Pow.PAccData`), which the kernel runs on the generated data (`AccData.lean`), and what they
give:

* `Λ[i]` is `2^320` at the interval of `1` (where `Rn = 2^43`), and elsewhere within `2^-290·2^320`
  of `(1 - log2 R[i])·2^320`, `R[i] = Rn[i]/2^43`, from the series enclosure of `log R[i]` of degree
  120 and the 300-bit enclosure of `log 2` (`Mathri.Log2.lamLo3`, `lamHi3`);
* `C[j-1]` is within one unit of `2^288/(j·log 2)` (`j ≤ 34`), and Horner's partial sums stay below
  `horB C < 2^320`;
* `A0[i] = ⌊(2^(i/64) - 1)·2^256⌋` and `A1[i] = ⌊(2^(i/4096) - 1)·2^256⌋`, by powers of natural
  numbers;
* `E[j-1]` is within two units below `(log 2)^j/j!·2^256` (`j ≤ 17`).
-/
module

public import Mathri.Pow.F64.CR.Acc
public import Mathri.Log2.F64.CR.AccKernel
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2

set_option maxRecDepth 20000
set_option exponentiation.threshold 9000

/-! ## The checks -/

/-- The entry `i` of `Λ` against `Rn[i]`. -/
def paLamOK (i rn lam : ℕ) : Bool :=
  if i = iOne then rn == 2 ^ 43 && lam == 2 ^ 320
  else decide (0 < rn) &&
    decide (|(lam : ℚ) / 2 ^ 320 - 1 - lamLo3 120 ((rn : ℚ) / 2 ^ 43)| ≤ 1 / 2 ^ 290) &&
    decide (|(lam : ℚ) / 2 ^ 320 - 1 - lamHi3 120 ((rn : ℚ) / 2 ^ 43)| ≤ 1 / 2 ^ 290)

/-- The entries `s … s + n - 1` of `Λ`. -/
def paLamWin (D : PAccData) (s n : ℕ) : Bool :=
  (List.range n).all fun i => paLamOK (s + i) (D.Rn.getD (s + i) 0) (D.Lam.getD (s + i) 0)

/-- The coefficient `c` within one unit of `2^288/(j·L)` at both ends of the enclosure of `L`. -/
def paCoef1 (j c : ℕ) : Bool :=
  decide (|(c : ℚ) - 2 ^ 288 / (j * ln2L3)| ≤ 1) && decide (|(c : ℚ) - 2 ^ 288 / (j * ln2H3)| ≤ 1)

/-- The coefficients of the logarithm. -/
def paCoefOK (D : PAccData) : Bool :=
  D.C.length == 34 && (List.range 34).all (fun j => paCoef1 (j + 1) (D.C.getD j 0)) &&
    l64HorOK D.C && decide (horB D.C < 2 ^ 320)

/-- `(2^256 + a)/2^256 ≤ 2^(i/N) < (2^256 + a + 1)/2^256`, by `N`-th powers. -/
def paTabOK (N i a : ℕ) : Bool :=
  decide ((2 ^ 256 + a) ^ N ≤ 2 ^ i * (2 ^ 256) ^ N) &&
    decide (2 ^ i * (2 ^ 256) ^ N < (2 ^ 256 + a + 1) ^ N)

def paA0OK (D : PAccData) : Bool :=
  D.A0.length == 64 && (List.range 64).all fun i => paTabOK 64 i (D.A0.getD i 0)

def paA1OK (D : PAccData) : Bool :=
  D.A1.length == 64 && (List.range 64).all fun i => paTabOK 4096 i (D.A1.getD i 0)

/-- The numerators of `ln2L3` and `ln2H3` over `2^300`. -/
def ln2N3lo : ℕ :=
  1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725854

def ln2N3hi : ℕ :=
  1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725856

/-- `c ≤ ln2L3^j/j!·2^256` and `ln2H3^j/j!·2^256 ≤ c + 2`, on natural numbers. -/
def paE1 (j c : ℕ) : Bool :=
  decide (c * j.factorial * 2 ^ (300 * j - 256) ≤ ln2N3lo ^ j) &&
    decide (ln2N3hi ^ j ≤ (c + 2) * j.factorial * 2 ^ (300 * j - 256))

def paEOK (D : PAccData) : Bool :=
  D.E.length == 17 && (List.range 17).all fun j => paE1 (j + 1) (D.E.getD j 0)

/-- **The data is right.** -/
structure PAccOK (D : PAccData) : Prop where
  lam : ∀ i < 128, paLamOK i (D.Rn.getD i 0) (D.Lam.getD i 0) = true
  coef : paCoefOK D = true
  a0 : paA0OK D = true
  a1 : paA1OK D = true
  e : paEOK D = true

theorem PAccOK.of_checks {D : PAccData} (h0 : paLamWin D 0 64 = true) (h1 : paLamWin D 64 64 = true)
    (hc : paCoefOK D = true) (ha0 : paA0OK D = true) (ha1 : paA1OK D = true) (he : paEOK D = true) :
    PAccOK D := by
  refine ⟨fun i hi => ?_, hc, ha0, ha1, he⟩
  simp only [paLamWin, List.all_eq_true, List.mem_range] at h0 h1
  rcases Nat.lt_or_ge i 64 with h | h
  · simpa using h0 i h
  · have := h1 (i - 64) (by omega)
    rwa [show 64 + (i - 64) = i by omega] at this

/-! ## What the checks give -/

theorem paLamOK_spec {i rn lam : ℕ} (h : paLamOK i rn lam = true) :
    (i = iOne → rn = 2 ^ 43 ∧ lam = 2 ^ 320) ∧
      (i ≠ iOne → 0 < rn ∧ |(lam : ℝ) / 2 ^ 320 - 1 - (-Real.log ((rn : ℝ) / 2 ^ 43) / Real.log 2)| ≤
        1 / 2 ^ 290) := by
  unfold paLamOK at h
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · simp only [hi, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h; exact h
  · simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, ?_⟩
    have := lam_close3 (show (0 : ℚ) < (rn : ℚ) / 2 ^ 43 by positivity) h1 h2
    push_cast at this
    exact this

theorem paCoefOK_spec {D : PAccData} (h : paCoefOK D = true) :
    D.C.length = 34 ∧ (∀ j < 34, |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * Real.log 2)| ≤ 1) ∧
      l64HorOK D.C = true ∧ horB D.C < 2 ^ 320 := by
  simp only [paCoefOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hc⟩, hh⟩, hb⟩ := h
  refine ⟨hl, fun j hj => ?_, hh, hb⟩
  have h1 := hc j hj
  simp only [paCoef1, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨L1, L2⟩ := ln2_mem3
  have hj0 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 : (2 : ℝ) ^ 288 / ((j + 1 : ℕ) * ln2H3) ≤ 2 ^ 288 / ((j + 1 : ℕ) * Real.log 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left L2 hj0.le)
  have a2 : (2 : ℝ) ^ 288 / ((j + 1 : ℕ) * Real.log 2) ≤ 2 ^ 288 / ((j + 1 : ℕ) * ln2L3) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hj0 ln2L3_pos)
      (mul_le_mul_of_nonneg_left L1 hj0.le)
  have c1 : |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * ln2L3)| ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h1.1; push_cast at this ⊢; exact this
  have c2 : |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * ln2H3)| ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h1.2; push_cast at this ⊢; exact this
  exact abs_sub_le_of_between a1 a2 c2 c1

private theorem paTabOK_spec {N i a : ℕ} (hN : 0 < N) (h : paTabOK N i a = true) :
    ((2 : ℝ) ^ 256 + a) / 2 ^ 256 ≤ (2 : ℝ) ^ ((i : ℝ) / N) ∧
      (2 : ℝ) ^ ((i : ℝ) / N) ≤ ((2 : ℝ) ^ 256 + a + 1) / 2 ^ 256 := by
  simp only [paTabOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((2 : ℝ) ^ 256 + a) ^ N ≤ 2 ^ i * (2 ^ 256) ^ N := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ i * (2 ^ 256) ^ N ≤ ((2 : ℝ) ^ 256 + a + 1) ^ N := by exact_mod_cast h2.le
  refine Mathri.Real.two_rpow_div_mem (j := i) (N := N) hN (by positivity) ?_ ?_
  · rw [div_pow, div_le_iff₀ (by positivity)]; exact h1'
  · rw [div_pow, le_div_iff₀ (by positivity)]; exact h2'

/-- The table `A0` at `i < 64`: `τ - 1 ≤ A0[i] ≤ τ`, `τ = (2^(i/64) - 1)·2^256`. -/
theorem paA0_spec {D : PAccData} (h : paA0OK D = true) {i : ℕ} (hi : i < 64) :
    (2 : ℝ) ^ 256 * ((2 : ℝ) ^ ((i : ℝ) / 64) - 1) - 1 ≤ D.A0.getD i 0 ∧
      (D.A0.getD i 0 : ℝ) ≤ 2 ^ 256 * ((2 : ℝ) ^ ((i : ℝ) / 64) - 1) := by
  simp only [paA0OK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := paTabOK_spec (N := 64) (by norm_num) (h.2 i hi)
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [div_le_iff₀ hS] at h1
  rw [le_div_iff₀ hS] at h2
  push_cast at h1 h2
  constructor <;> nlinarith only [h1, h2]

/-- The table `A1` at `i < 64`: `τ - 1 ≤ A1[i] ≤ τ`, `τ = (2^(i/4096) - 1)·2^256`. -/
theorem paA1_spec {D : PAccData} (h : paA1OK D = true) {i : ℕ} (hi : i < 64) :
    (2 : ℝ) ^ 256 * ((2 : ℝ) ^ ((i : ℝ) / 4096) - 1) - 1 ≤ D.A1.getD i 0 ∧
      (D.A1.getD i 0 : ℝ) ≤ 2 ^ 256 * ((2 : ℝ) ^ ((i : ℝ) / 4096) - 1) := by
  simp only [paA1OK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := paTabOK_spec (N := 4096) (by norm_num) (h.2 i hi)
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [div_le_iff₀ hS] at h1
  rw [le_div_iff₀ hS] at h2
  push_cast at h1 h2
  constructor <;> nlinarith only [h1, h2]

theorem paEOK_len {D : PAccData} (h : paEOK D = true) : D.E.length = 17 := by
  simp only [paEOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- The coefficient `E[j-1]`: within two units below `(log 2)^j/j!·2^256`. -/
theorem paE_spec {D : PAccData} (h : paEOK D = true) {j : ℕ} (hj : j < 17) :
    (D.E.getD j 0 : ℝ) ≤ Real.log 2 ^ (j + 1) / (j + 1).factorial * 2 ^ 256 ∧
      Real.log 2 ^ (j + 1) / (j + 1).factorial * 2 ^ 256 ≤ D.E.getD j 0 + 2 := by
  simp only [paEOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h1 := h.2 j hj
  simp only [paE1, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨c1, c2⟩ := h1
  set c := D.E.getD j 0
  set n := j + 1 with hn
  obtain ⟨L1, L2⟩ := ln2_mem3
  set L := Real.log 2
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set P : ℝ := (2 : ℝ) ^ (300 * n - 256) with hP
  have hP0 : 0 < P := by positivity
  have eP : ((2 : ℝ) ^ 300) ^ n = 2 ^ 256 * P := by
    rw [hP, ← pow_mul, ← pow_add]; congr 1; omega
  have c1' : (c : ℝ) * n.factorial * P ≤ (ln2N3lo : ℝ) ^ n := by rw [hP]; exact_mod_cast c1
  have c2' : (ln2N3hi : ℝ) ^ n ≤ ((c : ℝ) + 2) * n.factorial * P := by rw [hP]; exact_mod_cast c2
  have eL : (ln2L3 : ℝ) = (ln2N3lo : ℝ) / 2 ^ 300 := by unfold ln2L3 ln2N3lo; push_cast; ring
  have eH : (ln2H3 : ℝ) = (ln2N3hi : ℝ) / 2 ^ 300 := by unfold ln2H3 ln2N3hi; push_cast; ring
  rw [eL] at L1; rw [eH] at L2
  have l1 : (ln2N3lo : ℝ) ≤ L * 2 ^ 300 := by rwa [div_le_iff₀ (by positivity)] at L1
  have l2 : L * 2 ^ 300 ≤ (ln2N3hi : ℝ) := by rwa [le_div_iff₀ (by positivity)] at L2
  have l1' := pow_le_pow_left₀ (by positivity) l1 n
  have l2' := pow_le_pow_left₀ (by positivity) l2 n
  rw [mul_pow, eP] at l1' l2'
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hF0]
    have : (c : ℝ) * n.factorial * P ≤ L ^ n * 2 ^ 256 * P := by nlinarith only [c1', l1']
    exact le_of_mul_le_mul_right this hP0
  · rw [div_le_iff₀ hF0]
    have : L ^ n * 2 ^ 256 * P ≤ ((c : ℝ) + 2) * n.factorial * P := by nlinarith only [c2', l2']
    exact le_of_mul_le_mul_right this hP0

end Mathri.Pow
