/-
The accurate path of the correctly rounded binary64 `log`, as a model on natural numbers, and its
error.

It is the accurate path of the binary64 `log2` (`Mathri.Log2.l64AccKer`) up to `T = |S1 - S2| ≈
|log2 x|·2^256` and its sign, then `T' = ⌊T·C/2^256⌋` with `C = ⌊log 2·2^256⌋` (`ln2N256`, within
two units), so `T' ≈ |log x|·2^256`, rounded by `log2`'s output (`Mathri.Log2.l64OutT`).

* `lnT_err`: from `S1 - S2` within `2^-120·|y|·2^256` of `y·2^256`, `±T'` is within
  `(2^-120 + 2^-180)·|y·log 2|·2^256` of `y·log 2·2^256`: the kernel's error times `C/2^256`, plus
  at most `1 + 2·T/2^256` units from the floor and from `C`.
* `lnAcc_spec`: the word is `RN(log x)` under `Mathri.TMD.log_tmd`.
* `lnAccLin_pre`: `T' = 0` or `T' ≥ 2^194`, which the word program of the output needs.
-/
module

public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Log.F64.CR.TMD
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `T' = ⌊|S1 - S2|·C/2^256⌋`. -/
def lnT (S1 S2 : ℕ) : ℕ := (if S1 < S2 then S2 - S1 else S1 - S2) * Mathri.Real.ln2N256 / 2 ^ 256

/-- **The accurate path**: the word of `RN(log x)` from the word `W`. -/
def lnAcc (D : L64AccData) (W : ℕ) : ℕ :=
  l64OutT (lnT (l64AccKer D W).1 (l64AccKer D W).2) (decide ((l64AccKer D W).1 < (l64AccKer D W).2))

/-- `±T'` against `y·log 2·2^256`, on real numbers. -/
private theorem lnT_real {σ T T' C y Λ : ℝ} (hσ : |σ| = 1) (hT0 : 0 ≤ T)
    (hD : |σ * T - y * 2 ^ 256| ≤ |y| * 2 ^ 256 / 2 ^ 120) (hy1 : |y| ≤ 1075)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hΛ : 6931 / 10000 < Λ) (hC : |C / 2 ^ 256 - Λ| ≤ 2 / 2 ^ 256)
    (hT' : |T' - T * C / 2 ^ 256| ≤ 1) :
    |σ * T' - y * Λ * 2 ^ 256| ≤ |y * Λ| * 2 ^ 256 / 2 ^ 120 + |y * Λ| * 2 ^ 256 / 2 ^ 180 := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hyΛ : |y * Λ| = |y| * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hyΛ]
  have hY0 := abs_nonneg y
  -- `T ≤ 1076·2^256`
  have hTb : T ≤ 1076 * 2 ^ 256 := by
    have h1 : |σ * T| = T := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hT0]
    have h2 := abs_sub_abs_le_abs_sub (σ * T) (y * 2 ^ 256)
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h2
    have : |y| * 2 ^ 256 / 2 ^ 120 ≤ 1075 * 2 ^ 256 / 2 ^ 120 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy1 (by positivity)) (by positivity)
    have h3 : |y| * 2 ^ 256 ≤ 1075 * 2 ^ 256 := mul_le_mul_of_nonneg_right hy1 (by positivity)
    have h4 : |y| * 2 ^ 256 / 2 ^ 120 ≤ 2 ^ 256 := by
      have : (1075 : ℝ) * 2 ^ 256 / 2 ^ 120 ≤ 2 ^ 256 := by norm_num
      linarith only [this, ‹|y| * 2 ^ 256 / 2 ^ 120 ≤ 1075 * 2 ^ 256 / 2 ^ 120›]
    have h5 := h2.trans (hD.trans h4)
    have h6 : (1075 : ℝ) * 2 ^ 256 + 2 ^ 256 = 1076 * 2 ^ 256 := by ring
    linarith only [h5, h3, h6]
  have e : σ * T' - y * Λ * 2 ^ 256 = σ * (T' - T * C / 2 ^ 256) + σ * T * (C / 2 ^ 256 - Λ) +
      Λ * (σ * T - y * 2 ^ 256) := by ring
  rw [e]
  have p1 : |σ * (T' - T * C / 2 ^ 256)| ≤ 1 := by rw [abs_mul, hσ, one_mul]; exact hT'
  have p2 : |σ * T * (C / 2 ^ 256 - Λ)| ≤ 1076 * 2 ^ 256 * (2 / 2 ^ 256) := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hT0]
    exact mul_le_mul hTb hC (abs_nonneg _) (by positivity)
  have p3 : |Λ * (σ * T - y * 2 ^ 256)| ≤ Λ * (|y| * 2 ^ 256 / 2 ^ 120) := by
    rw [abs_mul, abs_of_pos hΛ0]; exact mul_le_mul_of_nonneg_left hD hΛ0.le
  have h3 := abs_add_three (σ * (T' - T * C / 2 ^ 256)) (σ * T * (C / 2 ^ 256 - Λ))
    (Λ * (σ * T - y * 2 ^ 256))
  -- the small terms against `|y|·Λ·2^76`
  have hs : 1 + 1076 * 2 ^ 256 * (2 / 2 ^ 256) ≤ |y| * Λ * 2 ^ 256 / 2 ^ 180 := by
    have : (1 / 2 ^ 54 : ℝ) * (6931 / 10000) ≤ |y| * Λ := mul_le_mul hy hΛ.le (by norm_num) hY0
    have h4 : (1 : ℝ) + 1076 * 2 ^ 256 * (2 / 2 ^ 256) ≤ 1 / 2 ^ 54 * (6931 / 10000) * 2 ^ 256 / 2 ^ 180 := by
      norm_num
    have : 1 / 2 ^ 54 * (6931 / 10000) * 2 ^ 256 / 2 ^ 180 ≤ |y| * Λ * 2 ^ 256 / 2 ^ 180 := by
      gcongr
    linarith only [h4, this]
  have : Λ * (|y| * 2 ^ 256 / 2 ^ 120) = |y| * Λ * 2 ^ 256 / 2 ^ 120 := by ring
  linarith only [h3, p1, p2, p3, hs, this]

/-- **`±T'` against `log x·2^256`**: from `S1 - S2` within `2^-120·|y|·2^256` of `y·2^256`. -/
theorem lnT_err {S1 S2 : ℕ} {y : ℝ} (hy1 : |y| ≤ 1075) (hy0 : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|)
    (hD : |((S1 : ℝ) - S2) - y * 2 ^ 256| ≤ |y| * 2 ^ 256 / 2 ^ 120) :
    |(if decide (S1 < S2) then -1 else 1) * (lnT S1 S2 : ℝ) - y * Real.log 2 * 2 ^ 256| ≤
      |y * Real.log 2| * 2 ^ 256 / 2 ^ 120 + |y * Real.log 2| * 2 ^ 256 / 2 ^ 180 := by
  set T := if S1 < S2 then S2 - S1 else S1 - S2 with hTd
  set σ : ℝ := if decide (S1 < S2) then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hDT : ((S1 : ℝ) - S2) = σ * T := by
    rw [hσd, hTd]
    by_cases h : S1 < S2
    · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring
  rcases hy0 with h0 | hy
  · simp only [h0, abs_zero, zero_mul, zero_div, sub_zero] at hD ⊢
    have hSS : (S1 : ℝ) = S2 := by linarith only [(abs_le.1 hD).1, (abs_le.1 hD).2]
    have hSS' : S1 = S2 := by exact_mod_cast hSS
    have : lnT S1 S2 = 0 := by unfold lnT; rw [hSS']; simp
    rw [this]; simp
  · rw [hDT] at hD
    obtain ⟨c1, c2⟩ := Mathri.Real.ln2_256
    have hC : |(Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 - Real.log 2| ≤ 2 / 2 ^ 256 := by
      have a : (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 ≤ Real.log 2 :=
        (div_le_iff₀ (by positivity)).2 c1
      have b : Real.log 2 < (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 + 2 / 2 ^ 256 := by
        rw [← add_div]; exact (lt_div_iff₀ (by positivity)).2 c2
      rw [abs_le]; constructor <;> linarith only [a, b]
    have hT' : |(lnT S1 S2 : ℝ) - T * Mathri.Real.ln2N256 / 2 ^ 256| ≤ 1 := by
      have h1 : lnT S1 S2 * 2 ^ 256 ≤ T * Mathri.Real.ln2N256 := Nat.div_mul_le_self _ _
      have h2 : T * Mathri.Real.ln2N256 < lnT S1 S2 * 2 ^ 256 + 2 ^ 256 :=
        Nat.lt_div_mul_add (show 0 < 2 ^ 256 by positivity)
      have h1' : (lnT S1 S2 : ℝ) * 2 ^ 256 ≤ T * Mathri.Real.ln2N256 := by
        have := (Nat.cast_le (α := ℝ)).2 h1; rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat] at this
      have h2' : (T : ℝ) * Mathri.Real.ln2N256 < lnT S1 S2 * 2 ^ 256 + 2 ^ 256 := by
        have := (Nat.cast_lt (α := ℝ)).2 h2; rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat] at this
      have a : (lnT S1 S2 : ℝ) ≤ T * Mathri.Real.ln2N256 / 2 ^ 256 :=
        (le_div_iff₀ (by positivity)).2 h1'
      have b : (T : ℝ) * Mathri.Real.ln2N256 / 2 ^ 256 < lnT S1 S2 + 1 :=
        (div_lt_iff₀ (by positivity)).2 (by linarith only [h2'])
      rw [abs_le]; constructor <;> linarith only [a, b]
    exact lnT_real hσ (Nat.cast_nonneg _) hD hy1 hy Mathri.Real.log2_gt hC hT'

/-- `|log x|` against `|log2 x|`. -/
theorem ln_bounds {y : ℝ} (hy1 : |y| ≤ 1075) (hy0 : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) :
    |y * Real.log 2| ≤ 1100 ∧ (y * Real.log 2 = 0 ∨ 1 / 2 ^ 55 ≤ |y * Real.log 2|) := by
  have hΛ := Mathri.Real.log2_gt
  have hΛ' := Mathri.Real.log2_lt
  have hΛ0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  rw [abs_mul, abs_of_pos hΛ0]
  refine ⟨by nlinarith only [hy1, hΛ', hΛ0, abs_nonneg y], ?_⟩
  rcases hy0 with h | h
  · left; rw [h, zero_mul]
  · right; nlinarith only [h, hΛ]

/-- **The accurate path is `RN(log x)`** (axiom `Mathri.TMD.log_tmd`), on every finite `x > 0`. -/
theorem lnAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lnAcc D (l64AccW x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lnAcc D (l64AccW x)) : Binary64) =
        Model.roundAt fmt (Real.log (val x)) := by
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨hl1, hl0⟩ := ln_bounds hYb hY0
  obtain ⟨hf, v, hv, he⟩ := l64OutT_spec hl1 hl0 (lnT_err hYb hY0 hE)
  refine ⟨hf, he.trans ?_⟩
  rw [← Mathri.Real.log_eq_logb2] at hv
  exact round_eq_of_tmd64 (by unfold Mathri.TMD.logB; positivity) (Mathri.TMD.log_tmd x hx hpos) hv

/-- **What the output of the word program needs**, on every finite `x > 0`: `T' = 0` or
`T' ≥ 2^194`. -/
theorem lnAccLin_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    lnT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 = 0 ∨
      2 ^ 194 ≤ lnT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 := by
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨-, hl0⟩ := ln_bounds hYb hY0
  have hT := lnT_err hYb hY0 hE
  have hσ : |(if decide ((l64AccKer D (l64AccW x)).1 < (l64AccKer D (l64AccW x)).2) then -1 else 1
      : ℝ)| = 1 := by split_ifs <;> simp
  generalize lnT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 = T' at hT ⊢
  generalize (if decide ((l64AccKer D (l64AccW x)).1 < (l64AccKer D (l64AccW x)).2) then -1 else 1
    : ℝ) = σ at hT hσ
  generalize Real.logb 2 (val x) * Real.log 2 = Y at hT hl0
  have h1 : |σ * (T' : ℝ)| = T' := by rw [abs_mul, hσ, one_mul, Nat.abs_cast]
  rcases hl0 with h0 | hl
  · left
    simp only [h0, abs_zero, zero_mul, zero_div, add_zero, sub_zero, h1] at hT
    exact_mod_cast le_antisymm hT (Nat.cast_nonneg T')
  · right
    have h2 := abs_sub_abs_le_abs_sub (Y * 2 ^ 256) (σ * T')
    rw [abs_sub_comm, h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h2
    have h3 : (2 : ℝ) ^ 194 ≤ |Y| * 2 ^ 256 - (|Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180) := by
      have e : |Y| * 2 ^ 256 - (|Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180) =
          |Y| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by ring
      rw [e]
      have : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) ≤ |Y| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) :=
        mul_le_mul_of_nonneg_right hl (by norm_num)
      have h4 : (2 : ℝ) ^ 194 ≤ 1 / 2 ^ 55 * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by norm_num
      linarith only [this, h4]
    have h5 := h2.trans hT
    have : (2 : ℝ) ^ 194 ≤ T' := by linarith only [h5, h3]
    exact_mod_cast this

end Mathri.Log
