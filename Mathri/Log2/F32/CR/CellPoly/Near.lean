/-
The inputs of `mathri_log2f_cr` and `mathri_logf_cr` whose result lies near a point of the 25-bit
grid (the lists of `Mathri.TMD.log2f_cell` and `Mathri.TMD.logf_cell`).

For such an input `x` and the reduction `x = 2^k·z` (`z` in the interval `j`, given by the list
`red`), the check `lcpNearOK1` computes in rational arithmetic the kernel's real result `V = s·Q`
(`s = 1` for `log2f`, the value of `LN2` for `logf`), widens it by the kernel's error `lcpE`
(`Mathri.Log2.lcpKerM_Q`, and for `logf` the last product), and asks that the magnitude of every
real in that interval lie strictly inside the cell `n` and have the sign of `log x`. The reduction
the program takes is the listed one: `k` and `j` are unique (`red_unique`).

The inputs that fail are evaluated in each mode instead (`lcpHardEval`, with `cpInCellMS`), as are
the exceptions, whose listed binary64 must lie in the cell (`lcpExcOK`).
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Err
public import Mathri.F32.CellPoly
public import Mathri.F32.CellNeg
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The rational check -/

/-- A table's entry `j` in `ℚ` (0 for a word that is not finite). -/
def tabQ (T : List (BitVec 64)) (j : ℕ) : ℚ :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)).getD 0

/-- The polynomial in `ℚ`. -/
def lcpPolyQ (c : CPC) (w : ℚ) : ℚ :=
  w * (c.c1 + w * (c.c2 + w * (c.c3 + w * (c.c4 + w * (c.c5 + w * c.c6)))))

/-- `lcpW` in `ℚ`. -/
def lcpWq (W : L2Words) (j : ℕ) (z : ℚ) : ℚ := z * tabQ W.R j - 1

/-- `lcpQ` in `ℚ`. -/
def lcpQq (W : L2Words) (c : CPC) (k : ℤ) (j : ℕ) (z : ℚ) : ℚ :=
  k + tabQ W.Lh j + tabQ W.Ll j + lcpPolyQ c (lcpWq W j z)

/-- The factor of the result: `1`, or `LN2` for `logf` (`s`, the value of the word `wLn2`). -/
def lcpS (s : Option ℚ) : ℚ := s.getD 1

/-- The kernel's error around `s·Q`: `e = 2^-52·(|Q| + 9/2·|w| + 2^-43)` against `Q`, and for `logf`
`s·e + 2^-52·s·(|Q| + e) + 2^-1000`. -/
def lcpEq (s : Option ℚ) (Q w : ℚ) : ℚ :=
  let e := (|Q| + 9 / 2 * |w| + 1 / 2 ^ 43) / 2 ^ 52
  match s with
  | none => e
  | some s => s * e + s * (|Q| + e) / 2 ^ 52 + 1 / 2 ^ 1000

/-- `lcpEq` on real numbers. -/
noncomputable def lcpE (s : Option ℚ) (Q w : ℝ) : ℝ :=
  let e := (|Q| + 9 / 2 * |w| + 1 / 2 ^ 43) / 2 ^ 52
  match s with
  | none => e
  | some s => s * e + s * (|Q| + e) / 2 ^ 52 + 1 / 2 ^ 1000

theorem lcpEq_cast (s : Option ℚ) (Q w : ℚ) : ((lcpEq s Q w : ℚ) : ℝ) = lcpE s Q w := by
  cases s <;> simp [lcpEq, lcpE]

/-- Every real within `e` of `V` is nonzero, has the sign `neg`, and its magnitude lies strictly
inside the cell `n`. -/
def cpCellS (n : ℕ) (neg : Bool) (V e : ℚ) : Bool :=
  decide (e < |V|) && (decide (V < 0) == neg) && decide (g25Q n < |V| - e) &&
    decide (|V| + e < g25Q (n + 1)) && decide (|V| + e ≤ 16777215 * 2 ^ 104)

/-- The check of one listed input: the word `wd` of `x`, the cell `n`, the reduction `(k, j)`. -/
def lcpNearOK1 (W : L2Words) (c : CPC) (s : Option ℚ) (wd n : ℕ) (k : ℤ) (j : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wd : Binary32) with
  | none => false
  | some x =>
    decide (j < 128) && decide (zLo j ≤ x / 2 ^ k) && decide (x / 2 ^ k < zHi j) &&
      cpCellS n (decide (x < 1)) (lcpS s * lcpQq W c k j (x / 2 ^ k))
        (lcpEq s (lcpQq W c k j (x / 2 ^ k)) (lcpWq W j (x / 2 ^ k)))

/-- The tables' words are finite, and every listed input not in `skip` passes with its reduction
in `red`. -/
def lcpNearOK (W : L2Words) (c : CPC) (s : Option ℚ) (near : List (ℕ × ℕ))
    (red : List (ℕ × (ℤ × ℕ))) (skip : List ℕ) : Bool :=
  (List.range 128).all (fun j =>
      (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat : Binary64)).isSome &&
      (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat : Binary64)).isSome &&
      (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat : Binary64)).isSome) &&
    near.all fun p => skip.contains p.1 ||
      match red.lookup p.1 with
      | some kj => lcpNearOK1 W c s p.1 p.2 kj.1 kj.2
      | none => false

/-! ## The reduction is unique -/

private theorem zLo_le {i i' : ℕ} (h : i ≤ i') : (zLo i : ℝ) ≤ zLo i' := by
  unfold zLo; rw [← wordAbs_eq, ← wordAbs_eq]
  rcases Nat.lt_or_ge i i' with hl | hl
  · exact (wordAbs_lt (by unfold wOff; omega) (by
      have : i * 2 ^ 45 < i' * 2 ^ 45 := Nat.mul_lt_mul_of_pos_right hl (by norm_num)
      omega)).le
  · rw [show i = i' by omega]

private theorem zHi_eq (i : ℕ) : (zHi i : ℝ) = zLo (i + 1) := rfl

private theorem zHi_127 : (zHi 127 : ℝ) = 2 * zLo 0 := by
  have : zHi 127 = 2 * zLo 0 := by
    unfold zHi zLo wordAbsQ wOff; norm_num
  rw [this]; push_cast; ring

/-- The interval `j` of `z` is the only one that holds `z`. -/
private theorem j_unique {j j' : ℕ} {z : ℝ} (h1 : (zLo j : ℝ) ≤ z) (h2 : z < zHi j)
    (h1' : (zLo j' : ℝ) ≤ z) (h2' : z < zHi j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := zLo_le (show j + 1 ≤ j' by omega)
    rw [← zHi_eq] at this; linarith
  · have := zLo_le (show j' + 1 ≤ j by omega)
    rw [← zHi_eq] at this; linarith

/-- **The reduction is unique**: `x = 2^k·z` with `z` in some interval of the table. -/
theorem red_unique {X : ℝ} {k k' : ℤ} {j j' : ℕ} {z z' : ℝ} (hj : j < 128) (hj' : j' < 128)
    (h1 : (zLo j : ℝ) ≤ z) (h2 : z < zHi j) (hz : z * 2 ^ k = X)
    (h1' : (zLo j' : ℝ) ≤ z') (h2' : z' < zHi j') (hz' : z' * 2 ^ k' = X) :
    k = k' ∧ j = j' ∧ z = z' := by
  have a1 := zLo_le (Nat.zero_le j)
  have a2 : (zHi j : ℝ) ≤ zHi 127 := by rw [zHi_eq, zHi_eq]; exact zLo_le (by omega)
  have a1' := zLo_le (Nat.zero_le j')
  have a2' : (zHi j' : ℝ) ≤ zHi 127 := by rw [zHi_eq, zHi_eq]; exact zLo_le (by omega)
  rw [zHi_127] at a2 a2'
  have h0 : (0 : ℝ) < zLo 0 := by
    have : (0 : ℚ) < zLo 0 := by unfold zLo wordAbsQ wOff; norm_num
    exact_mod_cast this
  have hk : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- `z = z'·2^(k' - k) ≥ 2z'`
      have e : z = z' * 2 ^ (k' - k) := by
        rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, hz', ← hz]; field_simp
      have h2p : (2 : ℝ) ≤ 2 ^ (k' - k) := by
        have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ k' - k by omega)
        simpa using this
      have : 2 * z' ≤ z := by rw [e]; nlinarith
      linarith
    · have e : z' = z * 2 ^ (k - k') := by
        rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, hz, ← hz']; field_simp
      have h2p : (2 : ℝ) ≤ 2 ^ (k - k') := by
        have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ k - k' by omega)
        simpa using this
      have : 2 * z ≤ z' := by rw [e]; nlinarith
      linarith
  subst hk
  have hzz : z = z' := by
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    exact mul_right_cancel₀ h2k (hz.trans hz'.symm)
  subst hzz
  exact ⟨rfl, j_unique h1 h2 h1' h2', rfl⟩

/-! ## What the check gives -/

private theorem tabQ_eq {T : List (BitVec 64)} {j : ℕ}
    (h : (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)).isSome) :
    ((tabQ T j : ℚ) : ℝ) = tabV T j := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  unfold tabQ tabV
  rw [hq, Option.getD_some]
  exact (ExecFloat.Binary.toReal_of_toRat?_eq_some hq).symm

/-- **A listed input that passes**: every real within the kernel's error of `s·Q` lies in the cell
`n` with the sign of `log x`. -/
theorem lcpNearOK_spec {W : L2Words} {c : CPC} {s : Option ℚ} {near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {skip : List ℕ} (hok : lcpNearOK W c s near red skip = true)
    {x : Binary32} {n : ℕ} (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n)
    (hs : skip.contains (ExecFloat.Binary.toNatBits x) = false)
    {k : ℤ} {j : ℕ} {z : ℝ} (hj : j < 128) (h1 : (zLo j : ℝ) ≤ z) (h2 : z < zHi j)
    (hz : z * 2 ^ k = F32.val x) {y : ℝ}
    (hy : |y - lcpS s * lcpQ W c k j z| ≤ lcpE s (lcpQ W c k j z) (lcpW W j z)) :
    y ≠ 0 ∧ (y < 0 ↔ F32.val x < 1) ∧ F32.g25 n < |y| ∧ |y| < F32.g25 (n + 1) ∧ |y| ≤ F32.maxR := by
  simp only [lcpNearOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨htab, hall⟩ := hok
  have hp := hall _ (mem_of_lookup hl)
  simp only [hs, Bool.false_or] at hp
  cases hr : red.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hr] at hp; exact absurd hp (by simp)
  | some kj =>
  rw [hr] at hp
  obtain ⟨k', j'⟩ := kj
  unfold lcpNearOK1 at hp
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at hp
  cases hx : ExecFloat.Binary.toRat? x with
  | none => rw [hx] at hp; exact absurd hp (by simp)
  | some q =>
  rw [hx] at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hj', hz1⟩, hz2⟩, hc⟩ := hp
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hx
  -- the listed reduction is the program's
  have hz1' : (zLo j' : ℝ) ≤ ((q / 2 ^ k' : ℚ) : ℝ) := by exact_mod_cast hz1
  have hz2' : ((q / 2 ^ k' : ℚ) : ℝ) < zHi j' := by exact_mod_cast hz2
  have hzq : ((q / 2 ^ k' : ℚ) : ℝ) * 2 ^ k' = F32.val x := by
    rw [hxq]; push_cast; field_simp
  obtain ⟨rfl, rfl, hzz⟩ := red_unique hj hj' h1 h2 hz hz1' hz2' hzq
  -- the real values are those of the check
  have hR := (htab j hj).1.1
  have hLh := (htab j hj).1.2
  have hLl := (htab j hj).2
  have hW : lcpW W j z = ((lcpWq W j (q / 2 ^ k) : ℚ) : ℝ) := by
    rw [lcpW, lcpWq, hzz, ← tabQ_eq hR]; push_cast; ring
  have hQ : lcpQ W c k j z = ((lcpQq W c k j (q / 2 ^ k) : ℚ) : ℝ) := by
    rw [lcpQ, lcpQq, hW, ← tabQ_eq hLh, ← tabQ_eq hLl, lcpPolyR, lcpPolyQ]; push_cast; ring
  rw [hQ, hW, ← lcpEq_cast] at hy
  have hy' : |y - ((lcpS s * lcpQq W c k j (q / 2 ^ k) : ℚ) : ℝ)| ≤
      ((lcpEq s (lcpQq W c k j (q / 2 ^ k)) (lcpWq W j (q / 2 ^ k)) : ℚ) : ℝ) := by
    rw [Rat.cast_mul]; exact hy
  set V := lcpS s * lcpQq W c k j (q / 2 ^ k)
  set e := lcpEq s (lcpQq W c k j (q / 2 ^ k)) (lcpWq W j (q / 2 ^ k))
  unfold cpCellS at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨he, hsg⟩, hlo⟩, hhi⟩, hmx⟩ := hc
  have he' : (e : ℝ) < |(V : ℝ)| := by exact_mod_cast he
  have hlo' : F32.g25 n < |(V : ℝ)| - e := by rw [← g25Q_eq]; exact_mod_cast hlo
  have hhi' : |(V : ℝ)| + e < F32.g25 (n + 1) := by rw [← g25Q_eq]; exact_mod_cast hhi
  have hmx' : |(V : ℝ)| + e ≤ F32.maxR := by
    have : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
    rw [← this]; exact_mod_cast hmx
  have ha := abs_sub_abs_le_abs_sub y V
  have hb := abs_sub_abs_le_abs_sub (V : ℝ) y
  rw [abs_sub_comm] at hb
  have hyab := abs_le.1 hy'
  -- the sign
  have hsgn : (y < 0 ↔ (V : ℝ) < 0) := by
    constructor
    · intro hy0
      by_contra hV
      push Not at hV
      rw [abs_of_nonneg hV] at he'
      linarith
    · intro hV0
      rw [abs_of_neg hV0] at he'
      linarith
  have hsx : ((V : ℝ) < 0 ↔ F32.val x < 1) := by
    have : (V < 0 ↔ q < 1) := by
      constructor
      · intro h; have := hsg ▸ (decide_eq_true h : decide (V < 0) = true); simpa using this
      · intro h; have : decide (V < 0) = true := hsg.trans (decide_eq_true h); simpa using this
    rw [hxq]; exact_mod_cast this
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0] at hyab
    rcases le_or_gt 0 (V : ℝ) with hV | hV
    · rw [abs_of_nonneg hV] at he'; linarith [hyab.1]
    · rw [abs_of_neg hV] at he'; linarith [hyab.2]
  exact ⟨hy0, hsgn.trans hsx, by linarith, by linarith, by linarith⟩

/-! ## Inputs evaluated in each mode, and exceptions -/

/-- A nonzero binary64 of the sign `neg`, at most the largest binary32 in magnitude, whose
magnitude lies in the cell `n`; on its lower end only in a mode that rounds toward zero there, on
its upper end only in one that rounds away (`Mathri.F32.isRound_of_cell_closed_signed`). -/
def cpInCellMS (m : Mode) (n : ℕ) (neg : Bool) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (q ≠ 0) && (decide (q < 0) == neg) &&
    (decide (g25Q n < |q|) || (decide (g25Q n = |q|) && F32.towardZeroMag m neg)) &&
    (decide (|q| < g25Q (n + 1)) || (decide (|q| = g25Q (n + 1)) && F32.awayMag m neg)) &&
    decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- The binary32 of the word `wd` is finite, positive and no power of two: the numerator or the
denominator of its value is no power of two. -/
def cpNotPow2 (wd : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wd : Binary32) with
  | some q => decide (0 < q) &&
      !(decide (q.num.natAbs = 2 ^ Nat.log2 q.num.natAbs) && decide (q.den = 2 ^ Nat.log2 q.den))
  | none => false

/-- Every exception `(w, z)` is a binary32 word that is no power of two, listed in `near` with a
cell `n` that holds the magnitude of the binary64 `z` strictly, with the sign of `log x`. -/
def lcpExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) && cpNotPow2 p.1 &&
    match near.lookup p.1, ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits p.1 : Binary32) with
    | some n, some x => allModes.all fun m => cpInCellMS m n (decide (x < 1)) (f64w p.2)
    | _, _ => false

theorem cpInCellMS_spec {m : Mode} {n : ℕ} {neg : Bool} {z : Binary64}
    (h : cpInCellMS m n neg z = true) {v : ℝ} (hv : v < 0 ↔ neg = true)
    (hv1 : F32.g25 n < |v|) (hv2 : |v| < F32.g25 (n + 1)) :
    F32.IsRound m v (rndM m z) := by
  unfold cpInCellMS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    obtain ⟨fz, vz⟩ := (of_toRat? hq)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h0, hsg⟩, hlo⟩, hhi⟩, hmx⟩ := h
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast h0
    have hsg' : ((q : ℝ) < 0 ↔ v < 0) := by
      rw [hv, ← hsg]; simp
    have hneg : decide ((q : ℝ) < 0) = neg := by
      rw [← hsg]; simp
    have hmx' : |(q : ℝ)| ≤ F32.maxR := by
      have : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
      rw [← this]; exact_mod_cast hmx
    rw [← vz] at hq0 hsg' hmx' hneg
    refine F32.isRound_of_cell_closed_signed m n fz hq0 hsg' hmx' ?_ ?_ ?_ ?_ hv1 hv2
    · rcases hlo with h | ⟨h, -⟩
      · rw [vz, ← g25Q_eq]; exact_mod_cast h.le
      · rw [vz, ← g25Q_eq]; exact_mod_cast h.le
    · rcases hhi with h | ⟨h, -⟩
      · rw [vz, ← g25Q_eq]; exact_mod_cast h.le
      · rw [vz, ← g25Q_eq]; exact_mod_cast h.le
    · intro he
      rcases hlo with h | ⟨-, ht⟩
      · rw [vz, ← g25Q_eq] at he
        have : g25Q n = |q| := by exact_mod_cast he
        exact absurd this h.ne
      · rw [hneg]; exact ht
    · intro he
      rcases hhi with h | ⟨-, ht⟩
      · rw [vz, ← g25Q_eq] at he
        have : |q| = g25Q (n + 1) := by exact_mod_cast he
        exact absurd this h.ne
      · rw [hneg]; exact ht

/-- A power of two has a power of two as numerator and denominator. -/
theorem cpNotPow2_spec {x : Binary32} (h : cpNotPow2 (ExecFloat.Binary.toNatBits x) = true) :
    F32.Fin32 x ∧ 0 < F32.val x ∧ ∀ k : ℤ, F32.val x ≠ 2 ^ k := by
  unfold cpNotPow2 at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  cases hx : ExecFloat.Binary.toRat? x with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some q =>
  rw [hx] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hq0, hnp⟩ := h
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hnp
  have hf : F32.Fin32 x := Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel x) hx
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hx
  refine ⟨hf, by rw [hxq]; exact_mod_cast hq0, fun k hk => ?_⟩
  have hq2 : (q : ℝ) = (2 : ℝ) ^ k := hxq ▸ hk
  have hqk : q = (2 : ℚ) ^ k := by
    apply Rat.cast_injective (α := ℝ); rw [hq2]; push_cast; rfl
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have e : q = ((2 ^ a : ℕ) : ℚ) := by rw [hqk]; push_cast; rfl
    rw [e, Rat.num_natCast, Rat.den_natCast] at hnp
    simp [Nat.log2_two_pow] at hnp
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, k = -((a + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    have e : q = (((2 ^ (a + 1) : ℕ) : ℚ))⁻¹ := by
      rw [hqk, ha, zpow_neg, zpow_natCast]; push_cast; rfl
    have hp : 0 < 2 ^ (a + 1) := by positivity
    rw [e, Rat.inv_natCast_num_of_pos hp, Rat.inv_natCast_den_of_pos hp] at hnp
    rcases hnp with h | h
    · exact h (by decide)
    · exact h (by rw [Nat.log2_two_pow])

end Mathri.Log2
