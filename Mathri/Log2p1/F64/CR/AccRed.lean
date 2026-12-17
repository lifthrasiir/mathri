/-
The reduction of the main accurate path of the binary64 `log2p1_cr`: the tighter check of
`log2`'s table (`lpTabOK`), the truncated `T/2^k` (`lpTq_spec`) and the word of `w·2^128`
(`lpW_spec`). Split from `Mathri.Log2p1.F64.CR.AccErr` for compile time.
-/
module

public import Mathri.Log2p1.F64.CR.Acc
public import Mathri.Log2p1.Spec
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Log1p.F64.P0.Fn
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.Log2.Red
import Mathri.Log2.Table
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The tighter check of `log2`'s table: `0 < Rn[j] < 2^45`, `Rn[iOne] = 2^43`, and `z·R` within
`2^-8 - 2^-16` of `1` at both ends of every interval. -/
def lpTabOK (D : L64AccData) : Bool :=
  D.Rn.getD iOne 0 == 2 ^ 43 &&
  (List.range 128).all fun j =>
    decide (0 < D.Rn.getD j 0) && decide (D.Rn.getD j 0 < 2 ^ 45) &&
    decide (|zLo j * ((D.Rn.getD j 0 : ℚ) / 2 ^ 43) - 1| ≤ 1 / 256 - 1 / 2 ^ 16) &&
    decide (|zHi j * ((D.Rn.getD j 0 : ℚ) / 2 ^ 43) - 1| ≤ 1 / 256 - 1 / 2 ^ 16)

theorem lpTabOK_spec {D : L64AccData} (h : lpTabOK D = true) :
    D.Rn.getD iOne 0 = 2 ^ 43 ∧ ∀ j < 128, 0 < D.Rn.getD j 0 ∧ D.Rn.getD j 0 < 2 ^ 45 ∧
      ∀ z : ℝ, (zLo j : ℝ) ≤ z → z ≤ zHi j →
        |z * ((D.Rn.getD j 0 : ℝ) / 2 ^ 43) - 1| ≤ 1 / 256 - 1 / 2 ^ 16 := by
  simp only [lpTabOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun j hj => ?_⟩
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2 j hj
  refine ⟨a, b, fun z hz1 hz2 => ?_⟩
  have c' : |(zLo j : ℝ) * ((D.Rn.getD j 0 : ℝ) / 2 ^ 43) - 1| ≤ 1 / 256 - 1 / 2 ^ 16 := by
    have := (Rat.cast_le (K := ℝ)).2 c; push_cast at this; exact this
  have d' : |(zHi j : ℝ) * ((D.Rn.getD j 0 : ℝ) / 2 ^ 43) - 1| ≤ 1 / 256 - 1 / 2 ^ 16 := by
    have := (Rat.cast_le (K := ℝ)).2 d; push_cast at this; exact this
  have hr : (0 : ℝ) ≤ (D.Rn.getD j 0 : ℝ) / 2 ^ 43 := by positivity
  have m1 := mul_le_mul_of_nonneg_right hz1 hr
  have m2 := mul_le_mul_of_nonneg_right hz2 hr
  rw [abs_le] at c' d' ⊢
  constructor <;> linarith only [c'.1, d'.2, m1, m2]

/-! ## `Tq` -/

/-- **`Tq = ⌊|T|·Rn·2^(85 - k)⌋`**, `K = k + 2048 ≥ 1994`. -/
theorem lpTq_spec {T : Binary64} (hT : Fin64 T) {Rn K : ℕ} (hRn : Rn < 2 ^ 45) (hK : 1994 ≤ K) :
    (lpTq Rn K (ExecFloat.Binary.toNatBits T) : ℝ) ≤ |val T| * Rn * 2 ^ ((2133 : ℤ) - K) ∧
      |val T| * Rn * 2 ^ ((2133 : ℤ) - K) < lpTq Rn K (ExecFloat.Binary.toNatBits T) + 1 := by
  have hw := toNatBits_lt64 T
  set w := ExecFloat.Binary.toNatBits T with hwd
  have hR0 : (0 : ℝ) ≤ Rn := Nat.cast_nonneg _
  have hRn' : (Rn : ℝ) < 2 ^ 45 := by exact_mod_cast hRn
  by_cases hz : w % 2 ^ 63 = 0
  · have hT0 : val T = 0 := (val_word_sign T hT).2.2.2 hz
    have e : lpTq Rn K w = 0 := by unfold lpTq; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [e, hT0]; simp
  by_cases hE0 : w / 2 ^ 52 % 2048 = 0
  · -- subnormal: `Tq = 0`, and the value is below `1`
    have e : lpTq Rn K w = 0 := by unfold lpTq; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [e, Nat.cast_zero, zero_add]
    have hv := val_of_word_sub T hE0
    rw [← hwd] at hv
    have hm : ((w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt w (by norm_num)
    have ha : |val T| ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
      have hs : |(if w / 2 ^ 63 = 1 then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
      rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
        abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right hm.le (by positivity)
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ^ ((2133 : ℤ) - K) ≤ 2 ^ (139 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc |val T| * Rn * 2 ^ ((2133 : ℤ) - K) ≤ (2 ^ 52 * 2 ^ (-1074 : ℤ)) * 2 ^ 45 * 2 ^ (139 : ℤ) :=
          mul_le_mul (mul_le_mul ha hRn'.le hR0 (by positivity)) h2 (by positivity) (by positivity)
      _ < 1 := by norm_num
  -- normal: `|T| = mT·2^(E - 1075)`
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by omega
  set E := w / 2 ^ 52 % 2048 with hEd
  set mT := 2 ^ 52 + w % 2 ^ 52 with hmTd
  have hax : |val T| = (mT : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    obtain ⟨-, -, -, h⟩ := sp64_abs hT hn
    rw [← hwd] at h; rw [h]
    unfold wordAbs; rw [hmTd, hEd]; congr 3 <;> [skip; congr 2] <;> omega
  have hmT : (mT : ℝ) < 2 ^ 53 := by
    have : mT < 2 ^ 53 := by omega
    exact_mod_cast this
  have hval : |val T| * Rn * 2 ^ ((2133 : ℤ) - K) =
      (mT : ℝ) * Rn * 2 ^ ((E : ℤ) + 1155 - K) / 2 ^ 97 := by
    rw [hax]
    have e : ((E : ℤ) - 1075) + ((2133 : ℤ) - K) = ((E : ℤ) + 1155 - K) + (-97 : ℤ) := by ring
    rw [show (mT : ℝ) * 2 ^ ((E : ℤ) - 1075) * Rn * 2 ^ ((2133 : ℤ) - K) =
      (mT : ℝ) * Rn * (2 ^ ((E : ℤ) - 1075) * 2 ^ ((2133 : ℤ) - K)) by ring,
      ← zpow_add₀ (by norm_num), e, zpow_add₀ (by norm_num)]
    rw [show (2 : ℝ) ^ (-97 : ℤ) = 1 / 2 ^ 97 by norm_num]; ring
  rw [hval]
  by_cases hc : E + 1155 < K
  · have e : lpTq Rn K w = 0 := by unfold lpTq; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rw [e, Nat.cast_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ^ ((E : ℤ) + 1155 - K) ≤ 2 ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [div_lt_one (by positivity)]
    have hm := mul_lt_mul'' hmT hRn' (Nat.cast_nonneg _) hR0
    calc (mT : ℝ) * Rn * 2 ^ ((E : ℤ) + 1155 - K) ≤ (mT : ℝ) * Rn * 2 ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < 2 ^ 53 * 2 ^ 45 * 2 ^ (-1 : ℤ) := mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 97 := by norm_num
  · have e : lpTq Rn K w = mT * Rn * 2 ^ (E + 1155 - K) / 2 ^ 97 := by
      unfold lpTq; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have e2 : (2 : ℝ) ^ ((E : ℤ) + 1155 - K) = ((2 ^ (E + 1155 - K) : ℕ) : ℝ) := by
      push_cast; rw [← zpow_natCast]; congr 1; omega
    rw [e, e2]
    set A := mT * Rn * 2 ^ (E + 1155 - K) with hAd
    have q1 := Nat.div_mul_le_self A (2 ^ 97)
    have q2 := Nat.lt_div_mul_add (a := A) (show 0 < 2 ^ 97 by positivity)
    have eA : (mT : ℝ) * Rn * ((2 ^ (E + 1155 - K) : ℕ) : ℝ) = (A : ℝ) := by
      rw [hAd, Nat.cast_mul, Nat.cast_mul]
    rw [eA]
    constructor
    · rw [le_div_iff₀ (by positivity)]; exact_mod_cast q1
    · rw [div_lt_iff₀ (by positivity)]
      have : (A : ℝ) < ((A / 2 ^ 97 : ℕ) : ℝ) * 2 ^ 97 + 2 ^ 97 := by exact_mod_cast q2
      linarith only [this]

private theorem subSgn (A B : ℕ) :
    (((if A < B then (B - A, true) else (A - B, false)) : ℕ × Bool).1 : ℝ) = |(A : ℝ) - B| ∧
      (((if A < B then (B - A, true) else (A - B, false)) : ℕ × Bool).2 = true ↔ (A : ℝ) - B < 0) := by
  split_ifs with h
  · have h' := (Nat.cast_lt (α := ℝ)).2 h
    refine ⟨?_, by simp only [true_iff]; linarith only [h']⟩
    rw [Nat.cast_sub h.le, abs_of_neg (by linarith only [h'])]; ring
  · have h' := (Nat.cast_le (α := ℝ)).2 (not_lt.1 h)
    refine ⟨?_, by simp only [false_iff, not_lt]; linarith only [h']⟩
    rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg (by linarith only [h'])]

/-- `lpW64` as the magnitude and sign of `P·2^32 ± Tq - 2^128`. -/
theorem lpW_spec (P Tq : ℕ) (sT : Bool) :
    ((lpW64 P Tq sT).1 : ℝ) = |(P : ℝ) * 2 ^ 32 + (if sT then -1 else 1) * Tq - 2 ^ 128| ∧
      ((lpW64 P Tq sT).2 = true ↔ (P : ℝ) * 2 ^ 32 + (if sT then -1 else 1) * Tq - 2 ^ 128 < 0) := by
  have e : (P : ℝ) * 2 ^ 32 + (if sT then -1 else 1) * Tq - 2 ^ 128 =
      ((P * 2 ^ 32 + (if sT then 0 else Tq) : ℕ) : ℝ) - ((2 ^ 128 + (if sT then Tq else 0) : ℕ) : ℝ) := by
    cases sT
    · simp only [Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, add_zero, one_mul]
    · simp only [ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, add_zero, neg_one_mul]; ring
  rw [e]
  exact subSgn _ _

/-! ## The error -/

end Mathri.Log2p1
