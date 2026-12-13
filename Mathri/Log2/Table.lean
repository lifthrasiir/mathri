/-
What the binary32 and binary64 `log2` share about their tables: the 128 intervals of `z` (the
values of the binary64 words `OFF + i·2^45`), the interval `iOne` around `1`, the enclosures of
`-log r / log 2` the obligations compare the tables with, and the obligations of an entry.

For each index `i`, with `[zlo, zhi]` the range of `z`, the entry `R`, `Lh`, `Ll` satisfies
(`l2EntryOKG G Bll ε d`):

* `R > 0` is a multiple of `2^-28` below `3/2`, so `z·R` is exact; `Lh` is a multiple of `2^-G`,
  `|Ll| ≤ Bll`;
* `|z·R - 1| ≤ 1/256` at both ends, hence on the whole interval;
* `Lh + Ll` is within `ε` of `-log2 R`, against FloatLib's enclosure of `log R` (the series of
  degree `d`) and the enclosure of `log 2`;
* the interval of index `76` contains `1` and has `R = 1`, `Lh = Ll = 0`; the others lie on one
  side of `1`, at least `1/512` away, and `|z·R - 1| ≤ 3/2·|z - 1|` on them.
-/
module

public import Mathri.Log2.Red
import Mathri.Real.Log2
public import Mathri.F64.Ops
public import Mathri.Real.Exp2

@[expose] public section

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
private theorem div_ln2_bounds (q : ℝ) {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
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

/-- On `[a, b]`, `|z·r - 1|` is at most its larger value at the ends, for `r ≥ 0`. -/
theorem abs_mul_sub_one_le_ends {a b z r : ℝ} (hr : 0 ≤ r) (h1 : a ≤ z) (h2 : z ≤ b) :
    |z * r - 1| ≤ max |a * r - 1| |b * r - 1| := by
  have a1 : a * r ≤ z * r := mul_le_mul_of_nonneg_right h1 hr
  have a2 : z * r ≤ b * r := mul_le_mul_of_nonneg_right h2 hr
  rw [abs_le]
  have b1 := le_max_left |a * r - 1| |b * r - 1|
  have b2 := le_max_right |a * r - 1| |b * r - 1|
  have c1 := neg_abs_le (a * r - 1)
  have c2 := le_abs_self (b * r - 1)
  constructor <;> linarith

/-- The obligations of the `i`-th entry: `Lh` a multiple of `2^-G`, `|Ll| ≤ Bll`, `Lh + Ll` within `ε`
of `-log r / log 2` (against the series of degree `d`). -/
def l2EntryOKG (G : ℕ) (Bll ε : ℚ) (d : ℕ) (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo i) && decide (zHi i ≤ 141 / 100) && decide (0 < r) && decide (r ≤ 3 / 2) &&
  (r * 2 ^ 28).den == 1 && (lh * 2 ^ G).den == 1 && decide (|lh| ≤ 52 / 100) &&
  decide (|ll| ≤ Bll) &&
  decide (|zLo i * r - 1| ≤ 1 / 256) && decide (|zHi i * r - 1| ≤ 1 / 256) &&
  decide (|lh + ll - lamLo d r| ≤ ε) && decide (|lh + ll - lamHi d r| ≤ ε) &&
  (if i = iOne then
    decide (r = 1) && decide (lh = 0) && decide (ll = 0) && decide (zLo i ≤ 1) && decide (1 ≤ zHi i)
  else
    (decide (zHi i ≤ 1) || decide (1 ≤ zLo i)) &&
    decide (1 / 512 ≤ |zLo i - 1|) && decide (1 / 512 ≤ |zHi i - 1|) &&
    decide (|zLo i * r - 1| ≤ 3 / 2 * |zLo i - 1|) && decide (|zLo i * r - 1| ≤ 3 / 2 * |zHi i - 1|) &&
    decide (|zHi i * r - 1| ≤ 3 / 2 * |zLo i - 1|) && decide (|zHi i * r - 1| ≤ 3 / 2 * |zHi i - 1|))

/-- The three tables: 128 entries each, every word finite, every entry within its obligations. -/
def l2TabOKP (E : ℕ → ℚ → ℚ → ℚ → Bool) (R Lh Ll : List (BitVec 64)) : Bool :=
  R.length == 128 && Lh.length == 128 && Ll.length == 128 && (List.range 128).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) with
    | some r, some lh, some ll => E i r lh ll
    | _, _, _ => false

/-- The three tables under `l2EntryOKG`. -/
abbrev l2TabOKG (G : ℕ) (Bll ε : ℚ) (d : ℕ) (R Lh Ll : List (BitVec 64)) : Bool :=
  l2TabOKP (l2EntryOKG G Bll ε d) R Lh Ll

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem l2TabP_spec {E : ℕ → ℚ → ℚ → ℚ → Bool} {R Lh Ll : List (BitVec 64)}
    (h : l2TabOKP E R Lh Ll = true) :
    R.length = 128 ∧ Lh.length = 128 ∧ Ll.length = 128 ∧ ∀ i < 128, ∃ r lh ll : ℚ,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) = r ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary64) = lh ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary64) = ll ∧
      E i r lh ll = true := by
  unfold l2TabOKP at h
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

/-- What an entry's obligations give on real numbers. -/
theorem l2EntryG_spec {G : ℕ} {Bll ε : ℚ} {d : ℕ} {i : ℕ} {r lh ll : ℚ}
    (h : l2EntryOKG G Bll ε d i r lh ll = true) :
    (7 / 10 : ℝ) ≤ zLo i ∧ (zHi i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      (∃ n : ℤ, (r : ℝ) = n / 2 ^ 28) ∧ (∃ n : ℤ, (lh : ℝ) = n / 2 ^ G) ∧
      |(lh : ℝ)| ≤ 52 / 100 ∧ |(ll : ℝ)| ≤ Bll ∧
      (∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i → |z * r - 1| ≤ 1 / 256) ∧
      |(lh : ℝ) + ll - (-Real.log r / Real.log 2)| ≤ ε ∧
      (i = iOne → r = 1 ∧ lh = 0 ∧ ll = 0) ∧
      (i ≠ iOne → ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
        |z * r - 1| ≤ 3 / 2 * |z - 1| ∧ 1 / 512 ≤ |z - 1|) := by
  unfold l2EntryOKG at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hrd⟩, hld⟩, hlh⟩, hll⟩, hw1⟩, hw2⟩, hm1⟩, hm2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  -- `|z·r - 1|` is largest at the ends
  have hend : ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
      |z * r - 1| ≤ max |(zLo i : ℝ) * r - 1| |(zHi i : ℝ) * r - 1| :=
    fun z h1 h2 => abs_mul_sub_one_le_ends hr0'.le h1 h2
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
  · refine ⟨(lh * 2 ^ G).num, ?_⟩
    have hq : (((lh * 2 ^ G).num : ℚ) : ℝ) = ((lh * 2 ^ G : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hld)
    push_cast at hq; rw [hq]; field_simp
  · -- the table against `-log r / log 2`
    have := lam_close (d := d) hr0 hm1 hm2
    push_cast at this; exact this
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

/-! ## Coefficients -/

/-- The larger error of `c` against `s/(j·L)` at the ends of the enclosure of `log 2`. -/
def l2D (c : ℚ) (j : ℕ) (s : ℚ) : ℚ :=
  max |c - s / (j * Mathri.Real.ln2Lo)| |c - s / (j * Mathri.Real.ln2Hi)|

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

end Mathri.Log2
