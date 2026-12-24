/-
The coefficient words of `Mathri.Log2.ddLog2`'s series, as `ddQOK` certifies them: every word
finite, and `(-1)^(k+1)/(k ln 2)` within `2^-104` (relatively) for `k ≤ 6` (`ddQk_spec`), `2^-50`
for `7 ≤ k ≤ 12` (`ddQs_spec`).
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.F64.Err
import Mathri.F64.MagExact
import Mathri.Log2.Table
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The coefficient words -/

theorem wq_fin {w : ℕ} (h : wq w ≠ 0) : Fin64 (d64 w) ∧ val (d64 w) = (wq w : ℝ) := by
  unfold wq at h ⊢
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) with
  | none => rw [hv] at h; exact absurd rfl h
  | some q => exact Mathri.Log2.of_toRat? hv

/-- An affine bound at both ends of the enclosure of `log 2` holds at `log 2`. -/
private theorem ln2_affine {a s ε : ℝ} (h1 : |a * Mathri.Real.ln2Lo - s| ≤ ε)
    (h2 : |a * Mathri.Real.ln2Hi - s| ≤ ε) : |a * Real.log 2 - s| ≤ ε := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  rw [abs_le] at h1 h2 ⊢
  rcases le_total 0 a with ha | ha
  · have m1 := mul_le_mul_of_nonneg_left l1 ha
    have m2 := mul_le_mul_of_nonneg_left l2 ha
    constructor <;> linarith only [h1.1, h2.2, m1, m2]
  · have m1 := mul_le_mul_of_nonpos_left l1 ha
    have m2 := mul_le_mul_of_nonpos_left l2 ha
    constructor <;> linarith only [h1.2, h2.1, m1, m2]

private theorem cast_abs {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  exact_mod_cast h

/-- A double-double coefficient: both words finite, `|l| ≤ |h|·2^-52`, and `h + l` within
`2^-104` of `(-1)^(k+1)/(k ln 2)` (multiplied out). -/
theorem ddQk_spec {k hw lw : ℕ} (h : ddQkOK k (wq hw) (wq lw) = true) :
    Fin64 (d64 hw) ∧ Fin64 (d64 lw) ∧ |val (d64 lw)| ≤ |val (d64 hw)| / 2 ^ 52 ∧
      |(val (d64 hw) + val (d64 lw)) * k * Real.log 2 - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 104 := by
  unfold ddQkOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at h
  obtain ⟨⟨hl0, hb⟩, hlo, hhi⟩ := h
  have hh0 : wq hw ≠ 0 := by
    intro h0; rw [h0, abs_zero, zero_div] at hb; exact hl0 (abs_nonpos_iff.1 hb)
  obtain ⟨fh, vh⟩ := wq_fin hh0
  obtain ⟨fl, vl⟩ := wq_fin hl0
  refine ⟨fh, fl, ?_, ?_⟩
  · rw [vh, vl]; have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this; exact this
  · have c1 := cast_abs hlo
    have c2 := cast_abs hhi
    push_cast at c1 c2
    rw [vh, vl]
    exact ln2_affine c1 c2

/-- A single-word coefficient: finite, within `2^-50` of `(-1)^(k+1)/(k ln 2)` (multiplied
out). -/
theorem ddQs_spec {k w : ℕ}
    (hlo : decide (|wq w * k * Mathri.Real.ln2Lo - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 50) = true)
    (hhi : decide (|wq w * k * Mathri.Real.ln2Hi - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 50) = true) :
    Fin64 (d64 w) ∧ |val (d64 w) * k * Real.log 2 - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 50 := by
  rw [decide_eq_true_eq] at hlo hhi
  have h0 : wq w ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul, zero_sub, abs_neg, abs_pow, abs_neg, abs_one, one_pow] at hlo
    norm_num at hlo
  obtain ⟨f, v⟩ := wq_fin h0
  refine ⟨f, ?_⟩
  have c1 := cast_abs hlo
  have c2 := cast_abs hhi
  push_cast at c1 c2
  rw [v]
  exact ln2_affine c1 c2

end Mathri.Log2
