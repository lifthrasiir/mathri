/-
What the binary32 and binary64 `log2` share about their tables: the 128 intervals of `z` (the
values of the binary64 words `OFF + i·2^45`), the interval `iOne` around `1`, and the enclosures of
`-log r / log 2` the obligations compare the tables with.
-/
import Mathri.Log2.Red
import Mathri.Real.Log2

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `wordAbs` in `ℚ`. -/
def wordAbsQ (a : ℕ) : ℚ := ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075)

theorem wordAbs_eq (a : ℕ) : wordAbs a = (wordAbsQ a : ℝ) := by
  unfold wordAbs wordAbsQ; push_cast; rfl

/-- The bottom of the `i`-th interval of `z`. -/
def zLo (i : ℕ) : ℚ := wordAbsQ (wOff + i * 2 ^ 45)

/-- The top of the `i`-th interval of `z`. -/
def zHi (i : ℕ) : ℚ := wordAbsQ (wOff + (i + 1) * 2 ^ 45)

/-- The enclosure of `log r` by the series of degree `d`. -/
def logE (d : ℕ) (r : ℚ) : FloatLib.Numerics.RationalInterval :=
  FloatLib.Numerics.Enclosure.logSeries r d

/-- A lower bound of `-log r / log 2`. -/
def lamLo (d : ℕ) (r : ℚ) : ℚ :=
  -max ((logE d r).hi / Mathri.Real.ln2Lo) ((logE d r).hi / Mathri.Real.ln2Hi)

/-- An upper bound of `-log r / log 2`. -/
def lamHi (d : ℕ) (r : ℚ) : ℚ :=
  -min ((logE d r).lo / Mathri.Real.ln2Lo) ((logE d r).lo / Mathri.Real.ln2Hi)

/-- The index of the interval around `1`. -/
def iOne : ℕ := 76

theorem of_toRat? {v : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin64 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- `v` between the bounds `a` and `b` of an interval is within the larger of their distances. -/
theorem abs_sub_le_of_between {T v a b ε : ℝ} (ha : a ≤ v) (hb : v ≤ b) (h1 : |T - a| ≤ ε)
    (h2 : |T - b| ≤ ε) : |T - v| ≤ ε := by
  rw [abs_le] at *; constructor <;> linarith

/-- `q / L` for `L` in the enclosure of `log 2`, against the quotients at its ends. -/
theorem div_ln2_bounds (q : ℝ) {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    min (q / Mathri.Real.ln2Lo) (q / Mathri.Real.ln2Hi) ≤ q / L ∧
      q / L ≤ max (q / Mathri.Real.ln2Lo) (q / Mathri.Real.ln2Hi) := by
  have h0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hL0 : 0 < L := h0.trans_le hL.1
  rcases le_or_gt 0 q with hq | hq
  · constructor
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hq hL0 hL.2)
    · exact (div_le_div_of_nonneg_left hq h0 hL.1).trans (le_max_left _ _)
  · constructor
    · refine (min_le_left _ _).trans ?_
      rw [div_le_div_iff₀ h0 hL0]; nlinarith [hL.1]
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : (0 : ℝ) < Mathri.Real.ln2Hi := h0.trans_le (hL.1.trans hL.2)
      rw [div_le_div_iff₀ hL0 h1]; nlinarith [hL.2]

/-- A rational within `ε` of both ends of the enclosure of degree `d` is within `ε` of
`-log r / log 2`. -/
theorem lam_close {d : ℕ} {r q ε : ℚ} (hr0 : 0 < r) (hm1 : |q - lamLo d r| ≤ ε)
    (hm2 : |q - lamHi d r| ≤ ε) : |(q : ℝ) - (-Real.log r / Real.log 2)| ≤ ε := by
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  obtain ⟨e1, e2⟩ := Mathri.Real.log_mem_logSeries r hr0 d
  obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
  have hL : Real.log 2 ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi := ⟨L1, L2⟩
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨-, hu⟩ := div_ln2_bounds ((logE d r).hi : ℝ) hL
  obtain ⟨hd, -⟩ := div_ln2_bounds ((logE d r).lo : ℝ) hL
  have l1 : Real.log r / Real.log 2 ≤ (logE d r).hi / Real.log 2 :=
    div_le_div_of_nonneg_right e2 hL0.le
  have l2 : (logE d r).lo / Real.log 2 ≤ Real.log r / Real.log 2 :=
    div_le_div_of_nonneg_right e1 hL0.le
  have h1 := cast (abs_le.1 hm1).1
  have h2 := cast (abs_le.1 hm1).2
  have h3 := cast (abs_le.1 hm2).1
  have h4 := cast (abs_le.1 hm2).2
  simp only [lamLo, lamHi] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  rw [neg_div]
  refine abs_sub_le_of_between (a := (lamLo d r : ℝ)) (b := (lamHi d r : ℝ)) ?_ ?_ ?_ ?_
  · unfold lamLo; push_cast; linarith
  · unfold lamHi; push_cast; linarith
  · unfold lamLo; push_cast; rw [abs_le]; constructor <;> linarith
  · unfold lamHi; push_cast; rw [abs_le]; constructor <;> linarith

end Mathri.Log2
