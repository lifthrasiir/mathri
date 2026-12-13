/-
The obligations of a binary32 `log2` instance on its tables and coefficients, decided by the
kernel, and what they give on real numbers.

The entries satisfy the family's obligations (`Mathri.Log2.l2EntryOKG`) with `Lh` a multiple of
`2^-44`, `|Ll| ≤ 2^-44` and `Lh + Ll` within `2^-90` of `-log2 R` (`l2EntryOK`).

The polynomial obligation bounds the coefficients against `(-1)^(j+1)/(j·log 2)` (`l2PolyOK`).
-/
module

public import Mathri.Log2.Table
public import Mathri.Log2.F32.Red
public import Mathri.Log2.F32.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of the `i`-th entry. -/
abbrev l2EntryOK (i : ℕ) (r lh ll : ℚ) : Bool := l2EntryOKG 44 (1 / 2 ^ 44) (1 / 2 ^ 90) 41 i r lh ll

/-- The three tables. -/
abbrev l2TabOK (R Lh Ll : List (BitVec 64)) : Bool := l2TabOKG 44 (1 / 2 ^ 44) (1 / 2 ^ 90) 41 R Lh Ll

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem l2Tab_spec {R Lh Ll : List (BitVec 64)} (h : l2TabOK R Lh Ll = true) :
    R.length = 128 ∧ Lh.length = 128 ∧ Ll.length = 128 ∧ ∀ i < 128, ∃ r lh ll : ℚ,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) = r ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) = lh ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) = ll ∧
      l2EntryOK i r lh ll = true :=
  l2TabP_spec h

/-- What an entry's obligations give on real numbers. -/
theorem l2Entry_spec {i : ℕ} {r lh ll : ℚ} (h : l2EntryOK i r lh ll = true) :
    (7 / 10 : ℝ) ≤ zLo i ∧ (zHi i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      (∃ n : ℤ, (r : ℝ) = n / 2 ^ 28) ∧ (∃ n : ℤ, (lh : ℝ) = n / 2 ^ 44) ∧
      |(lh : ℝ)| ≤ 52 / 100 ∧ |(ll : ℝ)| ≤ 1 / 2 ^ 44 ∧
      (∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i → |z * r - 1| ≤ 1 / 256) ∧
      |(lh : ℝ) + ll - (-Real.log r / Real.log 2)| ≤ 1 / 2 ^ 90 ∧
      (i = iOne → r = 1 ∧ lh = 0 ∧ ll = 0) ∧
      (i ≠ iOne → ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
        |z * r - 1| ≤ 3 / 2 * |z - 1| ∧ 1 / 512 ≤ |z - 1|) := by
  have := l2EntryG_spec h
  push_cast at this
  exact this

/-! ## The polynomial -/

/-- The coefficients against `(-1)^(j+1)/(j·log 2)`, to `2^-55·|w|` over `|w| ≤ 1/256`. -/
def l2PolyOK (c1 c2 c3 c4 c5 c6 c7 : ℚ) : Bool :=
  decide (l2D c1 1 1 + 1 / 256 * l2D c2 2 (-1) + (1 / 256) ^ 2 * l2D c3 3 1 +
    (1 / 256) ^ 3 * l2D c4 4 (-1) + (1 / 256) ^ 4 * l2D c5 5 1 + (1 / 256) ^ 5 * l2D c6 6 (-1) +
    (1 / 256) ^ 6 * l2D c7 7 1 ≤ 1 / 2 ^ 55)

private theorem l2Term {w : ℝ} (hw : |w| ≤ 1 / 256) (c : ℚ) (j : ℕ) (hj : 0 < j) (s : ℚ) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |w ^ j * ((c : ℝ) - s / (j * L))| ≤ |w| * ((1 / 256) ^ (j - 1) * (l2D c j s : ℝ)) := by
  rw [abs_mul, abs_pow]
  have e : |w| ^ j = |w| * |w| ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg w)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg w) hw _) (l2D_spec c j hj s hL) (abs_nonneg _)
    (by positivity)

theorem l2PolyOK_spec {c1 c2 c3 c4 c5 c6 c7 : ℚ} (h : l2PolyOK c1 c2 c3 c4 c5 c6 c7 = true) :
    ∀ w ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
      ∀ L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi,
        |w * ((c1 : ℝ) - 1 / (1 * L)) + w ^ 2 * ((c2 : ℝ) - -1 / (2 * L)) +
          w ^ 3 * ((c3 : ℝ) - 1 / (3 * L)) + w ^ 4 * ((c4 : ℝ) - -1 / (4 * L)) +
          w ^ 5 * ((c5 : ℝ) - 1 / (5 * L)) + w ^ 6 * ((c6 : ℝ) - -1 / (6 * L)) +
          w ^ 7 * ((c7 : ℝ) - 1 / (7 * L))| ≤ |w| / 2 ^ 55 := by
  intro w hw L hL
  have hwa : |w| ≤ 1 / 256 := abs_le.2 ⟨by linarith [hw.1], hw.2⟩
  unfold l2PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  set A1 := w * ((c1 : ℝ) - 1 / (1 * L))
  set A2 := w ^ 2 * ((c2 : ℝ) - -1 / (2 * L))
  set A3 := w ^ 3 * ((c3 : ℝ) - 1 / (3 * L))
  set A4 := w ^ 4 * ((c4 : ℝ) - -1 / (4 * L))
  set A5 := w ^ 5 * ((c5 : ℝ) - 1 / (5 * L))
  set A6 := w ^ 6 * ((c6 : ℝ) - -1 / (6 * L))
  set A7 := w ^ 7 * ((c7 : ℝ) - 1 / (7 * L))
  have t1 : |A1| ≤ |w| * ((1 / 256) ^ 0 * (l2D c1 1 1 : ℝ)) := by
    simpa [A1] using l2Term hwa c1 1 (by norm_num) 1 hL
  have t2 : |A2| ≤ |w| * ((1 / 256) ^ 1 * (l2D c2 2 (-1) : ℝ)) := by
    simpa [A2] using l2Term hwa c2 2 (by norm_num) (-1) hL
  have t3 : |A3| ≤ |w| * ((1 / 256) ^ 2 * (l2D c3 3 1 : ℝ)) := by
    simpa [A3] using l2Term hwa c3 3 (by norm_num) 1 hL
  have t4 : |A4| ≤ |w| * ((1 / 256) ^ 3 * (l2D c4 4 (-1) : ℝ)) := by
    simpa [A4] using l2Term hwa c4 4 (by norm_num) (-1) hL
  have t5 : |A5| ≤ |w| * ((1 / 256) ^ 4 * (l2D c5 5 1 : ℝ)) := by
    simpa [A5] using l2Term hwa c5 5 (by norm_num) 1 hL
  have t6 : |A6| ≤ |w| * ((1 / 256) ^ 5 * (l2D c6 6 (-1) : ℝ)) := by
    simpa [A6] using l2Term hwa c6 6 (by norm_num) (-1) hL
  have t7 : |A7| ≤ |w| * ((1 / 256) ^ 6 * (l2D c7 7 1 : ℝ)) := by
    simpa [A7] using l2Term hwa c7 7 (by norm_num) 1 hL
  have s1 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6) A7
  have s2 := abs_add_le (A1 + A2 + A3 + A4 + A5) A6
  have s3 := abs_add_le (A1 + A2 + A3 + A4) A5
  have s4 := abs_add_le (A1 + A2 + A3) A4
  have s5 := abs_add_le (A1 + A2) A3
  have s6 := abs_add_le A1 A2
  have hw0 := abs_nonneg w
  have hm : |w| * (l2D c1 1 1 + 1 / 256 * l2D c2 2 (-1) + (1 / 256) ^ 2 * l2D c3 3 1 +
      (1 / 256) ^ 3 * l2D c4 4 (-1) + (1 / 256) ^ 4 * l2D c5 5 1 + (1 / 256) ^ 5 * l2D c6 6 (-1) +
      (1 / 256) ^ 6 * l2D c7 7 1 : ℝ) ≤ |w| * (1 / 2 ^ 55) := mul_le_mul_of_nonneg_left h' hw0
  linarith only [s1, s2, s3, s4, s5, s6, t1, t2, t3, t4, t5, t6, t7, hm]

end Mathri.Log2
