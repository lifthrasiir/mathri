/-
The checks of the words of the kernel `LK` that the kernel of Lean evaluates (`constOK`, `rowsOK`),
and what they give: `Mathri.Log.LK.OK` for a `λ` in `[a, b]` with `λ·log 2` in `[c1, c2]`
(`ok_of_checks`), against FloatLib's enclosure of `log R` by its series.

`R[j]` is not in the table: it is the multiple of `2^-28` next to `P[j] / a` (`rOf`), and the checks
hold it to its obligations.
-/
module

public import Mathri.Log.F32.CR.LK.Err
public import Mathri.Real.Log2
import Mathri.F64.Err
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `λ` and `λ·log 2` in rational intervals. -/
structure Encl (lam : ℝ) (a b c1 c2 : ℚ) : Prop where
  a0 : 2 / 5 ≤ a
  b0 : b ≤ 3 / 2
  la : (a : ℝ) ≤ lam
  lb : lam ≤ b
  c1 : (c1 : ℝ) ≤ lam * Real.log 2
  c2 : lam * Real.log 2 ≤ c2

/-- The value of a word, `0` if it is not finite, and whether it is. -/
def ratOf (w : ℕ) : Option ℚ := ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64)

/-- The reciprocal of a row, from `P ≈ λ·R`. -/
def rOf (a p : ℚ) : ℚ := (⌊p / a * 2 ^ 28 + 1 / 2⌋ : ℚ) / 2 ^ 28

/-- `|q - λ·x| ≤ ε` at both ends of the enclosure of `λ`. -/
def near2 (a b q x ε : ℚ) : Bool := decide (|q - a * x| ≤ ε) && decide (|q - b * x| ≤ ε)

/-- The checks of the row `j`, with the series of `log R` to degree `d`. -/
def rowOK (a b c1 c2 : ℚ) (d j : ℕ) (p l : ℚ) : Bool :=
  let r := rOf a p
  let e := FloatLib.Numerics.Enclosure.logSeries r d
  decide (2 / 5 ≤ r) && decide (r ≤ 1) && decide (|(1 + (j : ℚ) / 256) * r - 1| ≤ 1 / 509) &&
  decide (|(1 + ((j : ℚ) + 1) / 256) * r - 1| ≤ 1 / 509) && near2 a b p r (1 / 2 ^ 52) &&
  decide (|l + a * e.lo + 1023 * c1 + 1 / 2 ^ 39| +
    ((b - a) * 2 + b * (e.hi - e.lo) + 1023 * (c2 - c1)) ≤ 1 / 2 ^ 43)

/-- The checks of the rows `j`, `j + 1`, … of a table. -/
def rowsOK (a b c1 c2 : ℚ) (d : ℕ) : ℕ → List (BitVec 64) → Bool
  | j, p :: l :: T =>
    (match ratOf p.toNat, ratOf l.toNat with
      | some p, some l => rowOK a b c1 c2 d j p l
      | _, _ => false) && rowsOK a b c1 c2 d (j + 1) T
  | _, [] => true
  | _, _ => false

/-- The checks of the constants. -/
def constOK (a b c1 c2 : ℚ) (W : Words) : Bool :=
  match ratOf W.nlam, ratOf W.k, ratOf W.q0, ratOf W.q1 with
  | some nl, some k, some q0, some q1 =>
    decide (|nl + a| ≤ 1 / 2 ^ 52) && decide (|nl + b| ≤ 1 / 2 ^ 52) &&
    decide (|k - c1| ≤ 1 / 2 ^ 53) && decide (|k - c2| ≤ 1 / 2 ^ 53) &&
    near2 a b (-1 / 2 - cA) q0 (1 / 2 ^ 50) &&
    decide (0 ≤ q1) && near2 (a ^ 2) (b ^ 2) (1 / 3 + cB) q1 (1 / 2 ^ 50)
  | _, _, _, _ => false

/-! ## What they give -/

/-- `|q - y·x|` for `y` between `a` and `b` is at most its larger value at the ends. -/
private theorem near2_spec {a b q x ε : ℚ} (h : near2 a b q x ε = true) {y : ℝ} (h1 : (a : ℝ) ≤ y)
    (h2 : y ≤ b) : |(q : ℝ) - y * x| ≤ ε := by
  unfold near2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : |(q : ℝ) - a * x| ≤ ε := by have := h.1; exact_mod_cast this
  have a2 : |(q : ℝ) - b * x| ≤ ε := by have := h.2; exact_mod_cast this
  rw [abs_le] at a1 a2 ⊢
  rcases le_total 0 (x : ℝ) with hx | hx
  · have b1 := mul_le_mul_of_nonneg_right h1 hx
    have b2 := mul_le_mul_of_nonneg_right h2 hx
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, b1, b2]
  · have b1 := mul_le_mul_of_nonpos_right h1 hx
    have b2 := mul_le_mul_of_nonpos_right h2 hx
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, b1, b2]

private theorem ratOf_spec {w : ℕ} {q : ℚ} (h : ratOf w = some q) :
    Fin64 (f64w w) ∧ val (f64w w) = q :=
  Mathri.Log2.of_toRat? h

/-- A row's checks give its promise. -/
theorem rowOK_spec {lam : ℝ} {a b c1 c2 : ℚ} (he : Encl lam a b c1 c2) {d j : ℕ} {p l : ℚ}
    (h : rowOK a b c1 c2 d j p l = true) {P L : Binary64} (fP : Fin64 P) (vP : val P = p)
    (fL : Fin64 L) (vL : val L = l) : RowOK lam j P L := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  set r := rOf a p with hr
  set e := FloatLib.Numerics.Enclosure.logSeries r d with hed
  have r1 : (2 / 5 : ℝ) ≤ r := by have : ((2 / 5 : ℚ) : ℝ) ≤ r := by exact_mod_cast h1
                                  push_cast at this; exact this
  have r2 : (r : ℝ) ≤ 1 := by exact_mod_cast h2
  have r0 : (0 : ℝ) < r := by linarith only [r1]
  have r0q : 0 < r := by exact_mod_cast r0
  have e3 : |(1 + (j : ℝ) / 256) * r - 1| ≤ 1 / 509 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have e4 : |(1 + ((j : ℝ) + 1) / 256) * r - 1| ≤ 1 / 509 := by
    have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
  obtain ⟨g1, g2⟩ := Mathri.Real.log_mem_logSeries r r0q d
  rw [← hed] at g1 g2
  obtain ⟨a0, -, la, lb, k1, k2⟩ := he
  have a0' : (0 : ℝ) ≤ a := by
    have : ((2 / 5 : ℚ) : ℝ) ≤ a := by exact_mod_cast a0
    push_cast at this; linarith only [this]
  refine ⟨r, r0, r2, fun z z1 z2 => ?_, fP, ?_, fL, ?_⟩
  · have b1 := mul_le_mul_of_nonneg_right z1 r0.le
    have b2 := mul_le_mul_of_nonneg_right z2 r0.le
    rw [abs_le] at e3 e4 ⊢
    constructor <;> linarith only [b1, b2, e3.1, e4.2]
  · rw [vP]
    have := near2_spec h5 la lb
    push_cast at this; exact this
  · rw [vL]
    have h6' := (Rat.cast_le (K := ℝ)).2 h6
    push_cast at h6'
    set Λ := Real.log r with hΛ
    set c := lam * Real.log 2 with hc
    have lr : |Λ| ≤ 2 := by
      obtain ⟨x1, x2⟩ := Mathri.Real.log_bounds r0
      have : 1 / (r : ℝ) ≤ 5 / 2 := by rw [div_le_div_iff₀ r0 (by norm_num)]; linarith only [r1]
      rw [abs_le]; constructor <;> linarith only [x1, x2, this, r2]
    have t1 : |(lam - a) * Λ| ≤ (b - a) * 2 :=
      pm (by rw [abs_of_nonneg (by linarith only [la])]; linarith only [lb]) lr
    have t2 : |(a : ℝ) * (Λ - e.lo)| ≤ b * (e.hi - e.lo) :=
      pm (by rw [abs_of_nonneg a0']; linarith only [la, lb])
        (by rw [abs_of_nonneg (by linarith only [g1])]; linarith only [g2])
    have e0 : (l : ℝ) - (-(lam * Λ) - 1023 * c - 1 / 2 ^ 39) =
        (l + a * e.lo + 1023 * c1 + 1 / 2 ^ 39) + (lam - a) * Λ + a * (Λ - e.lo) +
          1023 * (c - c1) := by ring
    rw [e0]
    refine (abs_add_le _ _).trans ?_
    have s1 := abs_add_le (l + a * e.lo + 1023 * c1 + 1 / 2 ^ 39 + (lam - a) * Λ)
      (a * (Λ - e.lo) : ℝ)
    have s2 := abs_add_le (l + a * e.lo + 1023 * c1 + 1 / 2 ^ 39 : ℝ) ((lam - a) * Λ)
    have s3 : |1023 * (c - c1)| ≤ 1023 * (c2 - c1) := by
      rw [abs_of_nonneg (by linarith only [k1])]; linarith only [k2]
    linarith only [h6', t1, t2, s1, s2, s3]

/-- The rows from `j` on. -/
theorem rowsOK_spec {lam : ℝ} {a b c1 c2 : ℚ} (he : Encl lam a b c1 c2) {d : ℕ} :
    ∀ (n j : ℕ) (T : List (BitVec 64)), T.length = 2 * n → rowsOK a b c1 c2 d j T = true →
      ∀ i < n, RowOK lam (j + i) (ExecFloat.Binary.ofNatBits (T.getD (2 * i) 0).toNat)
        (ExecFloat.Binary.ofNatBits (T.getD (2 * i + 1) 0).toNat)
  | 0, _, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, j, [], hl, _ => by simp at hl
  | n + 1, j, [_], hl, _ => by simp at hl; omega
  | n + 1, j, p :: l :: T, hl, h => by
    intro i hi
    rw [rowsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases i with _ | i
    · cases hp : ratOf p.toNat with
      | none => rw [hp] at h1; simp at h1
      | some P =>
        cases hq : ratOf l.toNat with
        | none => rw [hp, hq] at h1; simp at h1
        | some L =>
          rw [hp, hq] at h1
          obtain ⟨f1, v1⟩ := ratOf_spec hp
          obtain ⟨f2, v2⟩ := ratOf_spec hq
          exact rowOK_spec he h1 f1 v1 f2 v2
    · have := rowsOK_spec he n (j + 1) T (by simp at hl; omega) h2 i (by omega)
      rw [show j + (i + 1) = j + 1 + i by omega, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
        show 2 * i + 1 + 1 + 1 = (2 * i + 1) + 1 + 1 by omega]
      simpa only [List.getD_cons_succ] using this

/-- **The checks give what the kernel needs.** -/
theorem ok_of_checks {lam : ℝ} {a b c1 c2 : ℚ} (he : Encl lam a b c1 c2) {W : Words} {d : ℕ}
    (hl : W.tab.length = 512) (hc : constOK a b c1 c2 W = true)
    (hr : rowsOK a b c1 c2 d 0 W.tab = true) : OK lam W := by
  have la0 : (2 / 5 : ℝ) ≤ lam := by
    have : ((2 / 5 : ℚ) : ℝ) ≤ a := by exact_mod_cast he.a0
    push_cast at this; linarith only [this, he.la]
  have lb0 : lam ≤ 3 / 2 := by
    have : (b : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast he.b0
    push_cast at this; linarith only [this, he.lb]
  have a0' : (0 : ℝ) ≤ a := by
    have : ((2 / 5 : ℚ) : ℝ) ≤ a := by exact_mod_cast he.a0
    push_cast at this; linarith only [this]
  unfold constOK at hc
  cases h1 : ratOf W.nlam with
  | none => rw [h1] at hc; simp at hc
  | some nl =>
  cases h2 : ratOf W.k with
  | none => rw [h1, h2] at hc; simp at hc
  | some k =>
  cases h3 : ratOf W.q0 with
  | none => rw [h1, h2, h3] at hc; simp at hc
  | some q0 =>
  cases h4 : ratOf W.q1 with
  | none => rw [h1, h2, h3, h4] at hc; simp at hc
  | some q1 =>
  rw [h1, h2, h3, h4] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1', c2'⟩, c3'⟩, c4'⟩, c5'⟩, -⟩, c7'⟩ := hc
  obtain ⟨f1, v1⟩ := ratOf_spec h1
  obtain ⟨f2, v2⟩ := ratOf_spec h2
  obtain ⟨f3, v3⟩ := ratOf_spec h3
  obtain ⟨f4, v4⟩ := ratOf_spec h4
  refine ⟨la0, lb0, ⟨f1, ?_⟩, ⟨f2, ?_⟩, ⟨f3, ?_⟩, ⟨f4, ?_⟩, hl, fun j hj => ?_⟩
  · rw [v1]
    have x1 := (Rat.cast_le (K := ℝ)).2 c1'
    have x2 := (Rat.cast_le (K := ℝ)).2 c2'
    push_cast at x1 x2
    rw [abs_le] at x1 x2 ⊢
    constructor <;> linarith only [x1.1, x2.2, he.la, he.lb]
  · rw [v2]
    have x1 := (Rat.cast_le (K := ℝ)).2 c3'
    have x2 := (Rat.cast_le (K := ℝ)).2 c4'
    push_cast at x1 x2
    rw [abs_le] at x1 x2 ⊢
    constructor <;> linarith only [x1.2, x2.1, he.c1, he.c2]
  · rw [v3, abs_sub_comm]
    have := near2_spec c5' he.la he.lb
    push_cast at this ⊢; exact this
  · rw [v4, abs_sub_comm]
    have := near2_spec c7' (y := lam ^ 2) (by push_cast; exact pow_le_pow_left₀ a0' he.la 2)
      (by push_cast; exact pow_le_pow_left₀ (by linarith only [la0]) he.lb 2)
    push_cast at this ⊢; exact this
  · have := rowsOK_spec he 256 0 W.tab hl hr j hj
    rwa [Nat.zero_add] at this

end Mathri.Log.LK
