/-
The obligations of a binary32 `log2` instance on its tables and coefficients, decided by the
kernel, and what they give on real numbers.

For each index `i`, with `[zlo, zhi]` the values of the words `OFF + i·2^45` and `OFF + (i+1)·2^45`
(the range of `z`), the entry `R`, `Lh`, `Ll` satisfies (`l2EntryOK`):

* `R > 0` is a multiple of `2^-28` below `3/2`, so `z·R` is exact; `Lh` is a multiple of `2^-44`;
* `|z·R - 1| ≤ 1/256` at both ends, hence on the whole interval;
* `Lh + Ll` is within `2^-90` of `-log2 R`, against FloatLib's enclosure of `log R` and the
  enclosure of `log 2`;
* the interval of index `76` contains `1` and has `R = 1`, `Lh = Ll = 0`; the others lie on one
  side of `1`, at least `1/512` away, and `|z·R - 1| ≤ 3/2·|z - 1|` on them.

The polynomial obligation bounds the coefficients against `(-1)^(j+1)/(j·log 2)` (`l2PolyOK`).
-/
import Mathri.Log2.F32.Red
import Mathri.Log2.F32.Err

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `wordAbs` in `ℚ`. -/
def wordAbsQ (a : ℕ) : ℚ := ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075)

theorem wordAbs_eq (a : ℕ) : wordAbs a = (wordAbsQ a : ℝ) := by
  unfold wordAbs wordAbsQ; push_cast; rfl

/-- The bottom of the `i`-th interval of `z`. -/
def zLo (i : ℕ) : ℚ := wordAbsQ (wOff + i * 2 ^ 45)

/-- The top of the `i`-th interval of `z`. -/
def zHi (i : ℕ) : ℚ := wordAbsQ (wOff + (i + 1) * 2 ^ 45)

/-- The enclosure of `log r` the obligations use. -/
def logE (r : ℚ) : FloatLib.Numerics.RationalInterval :=
  FloatLib.Numerics.Enclosure.logSeries r 41

/-- A lower bound of `-log r / log 2`. -/
def lamLo (r : ℚ) : ℚ := -max ((logE r).hi / Mathri.Real.ln2Lo) ((logE r).hi / Mathri.Real.ln2Hi)

/-- An upper bound of `-log r / log 2`. -/
def lamHi (r : ℚ) : ℚ := -min ((logE r).lo / Mathri.Real.ln2Lo) ((logE r).lo / Mathri.Real.ln2Hi)

/-- The index of the interval around `1`. -/
def iOne : ℕ := 76

/-- The obligations of the `i`-th entry. -/
def l2EntryOK (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo i) && decide (zHi i ≤ 141 / 100) && decide (0 < r) && decide (r ≤ 3 / 2) &&
  (r * 2 ^ 28).den == 1 && (lh * 2 ^ 44).den == 1 && decide (|lh| ≤ 52 / 100) &&
  decide (|ll| ≤ 1 / 2 ^ 44) &&
  decide (|zLo i * r - 1| ≤ 1 / 256) && decide (|zHi i * r - 1| ≤ 1 / 256) &&
  decide (|lh + ll - lamLo r| ≤ 1 / 2 ^ 90) && decide (|lh + ll - lamHi r| ≤ 1 / 2 ^ 90) &&
  (if i = iOne then
    decide (r = 1) && decide (lh = 0) && decide (ll = 0) && decide (zLo i ≤ 1) && decide (1 ≤ zHi i)
  else
    (decide (zHi i ≤ 1) || decide (1 ≤ zLo i)) &&
    decide (1 / 512 ≤ |zLo i - 1|) && decide (1 / 512 ≤ |zHi i - 1|) &&
    decide (|zLo i * r - 1| ≤ 3 / 2 * |zLo i - 1|) && decide (|zLo i * r - 1| ≤ 3 / 2 * |zHi i - 1|) &&
    decide (|zHi i * r - 1| ≤ 3 / 2 * |zLo i - 1|) && decide (|zHi i * r - 1| ≤ 3 / 2 * |zHi i - 1|))

/-- The three tables: 128 entries each, every word finite, every entry within its obligations. -/
def l2TabOK (R Lh Ll : List (BitVec 64)) : Bool :=
  R.length == 128 && Lh.length == 128 && Ll.length == 128 && (List.range 128).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) with
    | some r, some lh, some ll => l2EntryOK i r lh ll
    | _, _, _ => false

theorem of_toRat? {v : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin64 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem l2Tab_spec {R Lh Ll : List (BitVec 64)} (h : l2TabOK R Lh Ll = true) :
    R.length = 128 ∧ Lh.length = 128 ∧ Ll.length = 128 ∧ ∀ i < 128, ∃ r lh ll : ℚ,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) = r ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) = lh ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) = ll ∧
      l2EntryOK i r lh ll = true := by
  unfold l2TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  have h' := h4 i hi
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) with
  | none => rw [ha] at h'; simp at h'
  | some r =>
    cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) with
    | none => rw [ha, hb] at h'; simp at h'
    | some lh =>
      cases hc : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) with
      | none => rw [ha, hb, hc] at h'; simp at h'
      | some ll =>
        rw [ha, hb, hc] at h'
        obtain ⟨f1, v1⟩ := of_toRat? ha
        obtain ⟨f2, v2⟩ := of_toRat? hb
        obtain ⟨f3, v3⟩ := of_toRat? hc
        exact ⟨r, lh, ll, f1, v1, f2, v2, f3, v3, h'⟩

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
  unfold l2EntryOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hrd⟩, hld⟩, hlh⟩, hll⟩, hw1⟩, hw2⟩, hm1⟩, hm2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  -- `|z·r - 1|` is largest at the ends
  have hend : ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
      |z * r - 1| ≤ max |(zLo i : ℝ) * r - 1| |(zHi i : ℝ) * r - 1| := by
    intro z h1 h2
    have a1 : (zLo i : ℝ) * r ≤ z * r := mul_le_mul_of_nonneg_right h1 hr0'.le
    have a2 : z * r ≤ (zHi i : ℝ) * r := mul_le_mul_of_nonneg_right h2 hr0'.le
    rw [abs_le]
    have b1 := le_max_left |(zLo i : ℝ) * r - 1| |(zHi i : ℝ) * r - 1|
    have b2 := le_max_right |(zLo i : ℝ) * r - 1| |(zHi i : ℝ) * r - 1|
    have c1 := neg_abs_le ((zLo i : ℝ) * r - 1)
    have c2 := le_abs_self ((zHi i : ℝ) * r - 1)
    constructor <;> linarith
  have hw1' : |(zLo i : ℝ) * r - 1| ≤ 1 / 256 := by
    have := cast hw1; push_cast at this; exact this
  have hw2' : |(zHi i : ℝ) * r - 1| ≤ 1 / 256 := by
    have := cast hw2; push_cast at this; exact this
  refine ⟨by have := cast hz1; push_cast at this; exact this,
    by have := cast hz2; push_cast at this; exact this, hr0',
    by have := cast hr1; push_cast at this; exact this, ?_, ?_,
    by have := cast hlh; push_cast at this; exact this,
    by have := cast hll; push_cast at this; exact this,
    fun z h1 h2 => (hend z h1 h2).trans (max_le hw1' hw2'), ?_, ?_, ?_⟩
  · refine ⟨(r * 2 ^ 28).num, ?_⟩
    have hq : (((r * 2 ^ 28).num : ℚ) : ℝ) = ((r * 2 ^ 28 : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hrd)
    push_cast at hq; rw [hq]; field_simp
  · refine ⟨(lh * 2 ^ 44).num, ?_⟩
    have hq : (((lh * 2 ^ 44).num : ℚ) : ℝ) = ((lh * 2 ^ 44 : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hld)
    push_cast at hq; rw [hq]; field_simp
  · -- the table against `-log r / log 2`
    obtain ⟨e1, e2⟩ := Mathri.Real.log_mem_logSeries r hr0 41
    obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
    have hL : Real.log 2 ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi := ⟨L1, L2⟩
    have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨-, hu⟩ := div_ln2_bounds ((logE r).hi : ℝ) hL
    obtain ⟨hd, -⟩ := div_ln2_bounds ((logE r).lo : ℝ) hL
    have l1 : Real.log r / Real.log 2 ≤ (logE r).hi / Real.log 2 :=
      div_le_div_of_nonneg_right e2 hL0.le
    have l2 : (logE r).lo / Real.log 2 ≤ Real.log r / Real.log 2 :=
      div_le_div_of_nonneg_right e1 hL0.le
    have h1 := cast (abs_le.1 hm1).1
    have h2 := cast (abs_le.1 hm1).2
    have h3 := cast (abs_le.1 hm2).1
    have h4 := cast (abs_le.1 hm2).2
    simp only [lamLo, lamHi] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    rw [neg_div]
    refine abs_sub_le_of_between (a := (lamLo r : ℝ)) (b := (lamHi r : ℝ)) ?_ ?_ ?_ ?_
    · unfold lamLo; push_cast; linarith
    · unfold lamHi; push_cast; linarith
    · unfold lamLo; push_cast; rw [abs_le]; constructor <;> linarith
    · unfold lamHi; push_cast; rw [abs_le]; constructor <;> linarith
  · intro hi
    simp only [hi, ↓reduceIte] at hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨of_decide_eq_true hc.1.1.1.1, of_decide_eq_true hc.1.1.1.2, of_decide_eq_true hc.1.1.2⟩
  · intro hi z h1 h2
    simp only [hi, ↓reduceIte] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hs, d1⟩, d2⟩, q1⟩, q2⟩, q3⟩, q4⟩ := hc
    rw [Bool.or_eq_true] at hs
    replace hs : zHi i ≤ 1 ∨ 1 ≤ zLo i := hs.imp of_decide_eq_true of_decide_eq_true
    replace d1 := of_decide_eq_true d1
    replace d2 := of_decide_eq_true d2
    replace q1 := of_decide_eq_true q1
    replace q2 := of_decide_eq_true q2
    replace q3 := of_decide_eq_true q3
    replace q4 := of_decide_eq_true q4
    have d1' : 1 / 512 ≤ |(zLo i : ℝ) - 1| := by have := cast d1; push_cast at this; exact this
    have d2' : 1 / 512 ≤ |(zHi i : ℝ) - 1| := by have := cast d2; push_cast at this; exact this
    have q1' := cast q1
    have q2' := cast q2
    have q3' := cast q3
    have q4' := cast q4
    push_cast at q1' q2' q3' q4'
    -- `|z - 1|` is at least the smaller distance of the ends
    have hmin : min |(zLo i : ℝ) - 1| |(zHi i : ℝ) - 1| ≤ |z - 1| := by
      rcases hs with hs | hs
      · have hs' : (zHi i : ℝ) ≤ 1 := by exact_mod_cast hs
        rw [abs_of_nonpos (by linarith : z - 1 ≤ 0)]
        refine (min_le_right _ _).trans ?_
        rw [abs_of_nonpos (by linarith : (zHi i : ℝ) - 1 ≤ 0)]; linarith
      · have hs' : (1 : ℝ) ≤ zLo i := by exact_mod_cast hs
        rw [abs_of_nonneg (by linarith : 0 ≤ z - 1)]
        refine (min_le_left _ _).trans ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ (zLo i : ℝ) - 1)]; linarith
    refine ⟨(hend z h1 h2).trans ?_, (le_min d1' d2').trans hmin⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by norm_num))
    rcases min_choice |(zLo i : ℝ) - 1| |(zHi i : ℝ) - 1| with hm | hm <;> rw [hm]
    · exact max_le q1' q3'
    · exact max_le q2' q4'

/-! ## The polynomial -/

/-- The larger error of `c` against `s/(j·L)` at the ends of the enclosure of `log 2`. -/
def l2D (c : ℚ) (j : ℕ) (s : ℚ) : ℚ :=
  max |c - s / (j * Mathri.Real.ln2Lo)| |c - s / (j * Mathri.Real.ln2Hi)|

/-- The coefficients against `(-1)^(j+1)/(j·log 2)`, to `2^-55·|w|` over `|w| ≤ 1/256`. -/
def l2PolyOK (c1 c2 c3 c4 c5 c6 c7 : ℚ) : Bool :=
  decide (l2D c1 1 1 + 1 / 256 * l2D c2 2 (-1) + (1 / 256) ^ 2 * l2D c3 3 1 +
    (1 / 256) ^ 3 * l2D c4 4 (-1) + (1 / 256) ^ 4 * l2D c5 5 1 + (1 / 256) ^ 5 * l2D c6 6 (-1) +
    (1 / 256) ^ 6 * l2D c7 7 1 ≤ 1 / 2 ^ 55)

theorem l2D_spec (c : ℚ) (j : ℕ) (hj : 0 < j) (s : ℚ) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |(c : ℝ) - s / (j * L)| ≤ (l2D c j s : ℝ) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have e : ∀ M : ℝ, (s : ℝ) / (j * M) = (s / j) / M := fun M => by rw [div_div]
  obtain ⟨h1, h2⟩ := div_ln2_bounds ((s : ℝ) / j) hL
  unfold l2D; push_cast
  rw [e, e, e] at *
  have b1 := le_max_left |(c : ℝ) - s / j / Mathri.Real.ln2Lo| |(c : ℝ) - s / j / Mathri.Real.ln2Hi|
  have b2 := le_max_right |(c : ℝ) - s / j / Mathri.Real.ln2Lo| |(c : ℝ) - s / j / Mathri.Real.ln2Hi|
  have a1 := abs_le.1 (le_refl |(c : ℝ) - s / j / Mathri.Real.ln2Lo|)
  have a2 := abs_le.1 (le_refl |(c : ℝ) - s / j / Mathri.Real.ln2Hi|)
  rw [abs_le]
  rcases min_choice ((s : ℝ) / j / Mathri.Real.ln2Lo) ((s : ℝ) / j / Mathri.Real.ln2Hi) with hm | hm <;>
    rcases max_choice ((s : ℝ) / j / Mathri.Real.ln2Lo) ((s : ℝ) / j / Mathri.Real.ln2Hi) with hM | hM <;>
    rw [hm] at h1 <;> rw [hM] at h2 <;> constructor <;> linarith

theorem l2Term {w : ℝ} (hw : |w| ≤ 1 / 256) (c : ℚ) (j : ℕ) (hj : 0 < j) (s : ℚ) {L : ℝ}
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
