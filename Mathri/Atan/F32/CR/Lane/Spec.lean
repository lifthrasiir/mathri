/-
The programs of `Mathri.Atan.F32.CR.Lane.Fn` are correctly rounded in every rounding mode: what the four functions
share, from the error of a kernel (`Mathri.Atan.F32.CR.Lane.Acc`), a cell axiom and the evaluation of the inputs it
lists (`odd_round`, `pos_round`), and the promises of `mathri_asinf_cr` and `mathri_acosf_cr` (`asin_spec`,
`acos_spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.SmallSpec
public import Mathri.Atan.F32.CR.Lane.Data
public import Mathri.Atan.F32.CR.Lane.Acc
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.SqErr
import Mathri.F32.Bits
import Mathri.F32.CellReal
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeRound
import Mathri.F32.CellNeg
import Mathri.F32.CellPoly
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.Lane

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow Mathri.CellPoly Mathri.Log2 FloatLib.Floats _root_.Real
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The listed inputs -/

/-- A nonzero binary64 of the sign `neg`, at most the largest binary32 in magnitude, which rounds in the mode `m` to
what the cell `n` with that sign does: in the cell or next to it. -/
def rndInCell (m : Mode) (n : ℕ) (neg : Bool) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z, ExecFloat.Binary.toRat? (rndM m z) with
  | some q, some r => decide (q ≠ 0) && (decide (q < 0) == neg) && decide (|q| ≤ 16777215 * 2 ^ 104) &&
      decide (r = if neg then -g25Q (F32.cellSel m.negate n) else g25Q (F32.cellSel m n))
  | _, _ => false

theorem rndInCell_spec {m : Mode} {n : ℕ} {neg : Bool} {z : Binary64} (h : rndInCell m n neg z = true) {v : ℝ}
    (hv : v < 0 ↔ neg = true) (hv1 : F32.g25 n < |v|) (hv2 : |v| < F32.g25 (n + 1)) :
    F32.IsRound m v (rndM m z) := by
  unfold rndInCell at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  generalize hr : ExecFloat.Binary.toRat? (rndM m z) = o' at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
  cases o' with
  | none => exact absurd h (by simp)
  | some r =>
    obtain ⟨fz, vz⟩ := of_toRat? hq
    have vr : F32.val (rndM m z) = r := ExecFloat.Binary.toReal_of_toRat?_eq_some hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, hsg⟩, hmx⟩, hc⟩ := h
    have hmx' : |val z| ≤ F32.maxR := by
      have : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
      rw [vz, ← this]; exact_mod_cast hmx
    have hz : F32.val (rndM m z) = Model.roundAt F32.fmt (val z) m := by
      have h2 := (Model.cast_finite_roundAt F32.fmt_ieee m fz hmx').2
      unfold rndM F32.val
      exact (ExecFloat.Binary.toReal_ofModel _).trans h2
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast h0
    cases neg with
    | true =>
      have hvn := hv.2 rfl
      have hqn : val z < 0 := by rw [vz]; exact_mod_cast of_decide_eq_true hsg
      rw [abs_of_neg hvn] at hv1 hv2
      have e := Model.roundAt_neg F32.fmt (-v) m
      rw [neg_neg, F32.roundAt_cell m.negate n hv1 hv2] at e
      refine rndM_isRound_neg m fz hqn (neg_le_of_abs_le hmx') hvn ?_
      rw [← hz, vr, hc, e, ← g25Q_eq]; simp
    | false =>
      have hvn : 0 ≤ v := not_lt.1 fun h => absurd (hv.1 h) (by simp)
      have hv0 : 0 < v := lt_of_le_of_ne hvn fun h => by
        rw [← h, abs_zero] at hv1; exact absurd hv1 (not_lt.2 (g25_nonneg n))
      have hqn : 0 < val z := by
        rw [vz]; exact lt_of_le_of_ne (by exact_mod_cast not_lt.1 (of_decide_eq_false hsg)) (Ne.symm hq0)
      rw [abs_of_pos hv0] at hv1 hv2
      refine rndM_isRound m fz hqn (le_of_abs_le hmx') hv0 ?_
      rw [← hz, vr, hc, F32.roundAt_cell m n hv1 hv2, ← g25Q_eq]; simp

/-- At every input that an axiom lists for an odd function, and at its negative, the kernel `K` rounds as the
listed cell. -/
def nearOdd (m : Mode) (K : Binary32 → Binary64) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => rndInCell m p.2 false (K (ExecFloat.Binary.ofNatBits p.1)) &&
    rndInCell m p.2 true (K (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)))

/-- The same for a positive function, whose list holds both signs. -/
def nearPos (m : Mode) (K : Binary32 → Binary64) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => rndInCell m p.2 false (K (ExecFloat.Binary.ofNatBits p.1))

/-- A check of a list, from that of its pieces of `c` entries. -/
theorem all_pieces {α : Type} (f : α → Bool) (L : List α) (c k : ℕ) (hc : 0 < c) (hL : L.length ≤ k * c)
    (h : ∀ i < k, ((L.drop (i * c)).take c).all f = true) : L.all f = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hi : j / c < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have e := Nat.div_add_mod j c
  have hm := Nat.mod_lt j hc
  rw [Nat.mul_comm] at e
  refine List.all_eq_true.1 (h (j / c) hi) _ (List.mem_iff_getElem.2 ⟨j % c, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]; simp only [e]

theorem nearOdd_pieces {m : Mode} {K : Binary32 → Binary64} {L : List (ℕ × ℕ)} (k : ℕ) (hL : L.length ≤ k * 10)
    (h : ∀ i < k, nearOdd m K ((L.drop (i * 10)).take 10) = true) : nearOdd m K L = true :=
  all_pieces _ L 10 k (by norm_num) hL h

theorem nearPos_pieces {m : Mode} {K : Binary32 → Binary64} {L : List (ℕ × ℕ)} (k : ℕ) (hL : L.length ≤ k * 10)
    (h : ∀ i < k, nearPos m K ((L.drop (i * 10)).take 10) = true) : nearPos m K L = true :=
  all_pieces _ L 10 k (by norm_num) hL h

section
variable {m : Mode} {M : ℕ} (hM : 1 ≤ M) {K : Binary32 → Binary64} {near : List (ℕ × ℕ)} {x : Binary32}
  {F : ℝ} (hF0 : F ≠ 0) (hF4 : |F| ≤ 4)
include hM hF0 hF4

/-- **An odd function**, from its error off the listed inputs, the axiom and the listed inputs. -/
theorem odd_round (hN : nearOdd m K near = true) (hs : F < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)
    (hax : AxCell M near (ExecFloat.Binary.toNatBits x % 2 ^ 31) |F|)
    (hy : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none →
      Fin64 (K x) ∧ |val (K x) - F| ≤ 1 / 2 ^ M * |F|) : F32.IsRound m F (rndM m (K x)) := by
  unfold AxCell at hax
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    rw [hl] at hax
    exact isRound_of_near m hM (hy hl).1 hF0 hF4 (hy hl).2 (.inr hax)
  | some n =>
    rw [hl] at hax
    have h2 := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true] at h2
    obtain ⟨p, q⟩ := h2
    have hx := ExecFloat.Binary.ofNatBits_toNatBits x
    have hu := F32.bits32_lt x
    by_cases hc : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [Nat.mod_eq_of_lt hc, hx] at p
      exact rndInCell_spec p (by rw [hs]; constructor <;> intro h <;> [omega; cases h]) hax.1 hax.2
    · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega, hx] at q
      exact rndInCell_spec q (by rw [hs]; exact iff_of_true (by omega) rfl) hax.1 hax.2

/-- **A positive function.** -/
theorem pos_round (hF : 0 < F) (hN : nearPos m K near = true)
    (hax : AxCell M near (ExecFloat.Binary.toNatBits x) F)
    (hy : near.lookup (ExecFloat.Binary.toNatBits x) = none →
      Fin64 (K x) ∧ |val (K x) - F| ≤ 1 / 2 ^ M * |F|) : F32.IsRound m F (rndM m (K x)) := by
  have ha := abs_of_pos hF
  unfold AxCell at hax
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax
    exact isRound_of_near m hM (hy hl).1 hF0 hF4 (hy hl).2 (.inr (by rw [ha]; exact hax))
  | some n =>
    rw [hl] at hax
    have p := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    rw [ExecFloat.Binary.ofNatBits_toNatBits x] at p
    exact rndInCell_spec p (iff_of_false (not_lt.2 hF.le) (by simp)) (by rw [ha]; exact hax.1)
      (by rw [ha]; exact hax.2)

end

/-! ## The exceptions are listed inputs -/

/-- `|x|` is that of the word `w`. -/
private theorem word_of_abs {x : Binary32} (hx : F32.Fin32 x) {w : ℕ} (hw : 2 ^ 23 ≤ w)
    (h : |F32.val x| = F32.wordAbs32 w) : ExecFloat.Binary.toNatBits x % 2 ^ 31 = w := by
  obtain ⟨c1, -, c3⟩ := F32.word_cmp32 hx hw
  by_contra hc
  rcases Nat.lt_or_gt_of_ne hc with h' | h'
  · exact absurd h (c1 h').ne
  · exact absurd h (c3 h').ne'

private theorem of_word64 {y : Binary64} {W : BitVec 64} (h : Row.word64 y = W) :
    y = ExecFloat.Binary.ofNatBits W.toNat := by
  rw [← h, Row.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]

/-- The exception of an arcsine: `W` is `|x|` of a listed word `w`. -/
def ExAbs (C : Coef) (near : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ C.ex, ∃ w, 2 ^ 23 ≤ w ∧ val (ExecFloat.Binary.ofNatBits p.1.toNat : Binary64) = F32.wordAbs32 w ∧
    near.lookup w ≠ none

/-- The exception of an arccosine: `W` is `x < 0` of a listed word `w + 2^31`. -/
def ExNeg (C : Coef) (near : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ C.ex, ∃ w, 2 ^ 23 ≤ w ∧ val (ExecFloat.Binary.ofNatBits p.1.toNat : Binary64) = -F32.wordAbs32 w ∧
    0 < F32.wordAbs32 w ∧ near.lookup (w + 2 ^ 31) ≠ none

theorem exF_abs (m : Mode) {C : Coef} {near : List (ℕ × ℕ)} (hC : ExAbs C near) {x : Binary32} (hx : F32.Fin32 x)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none) (y : Binary64) :
    exF C (Row.word64 (mag (extM m x))) y = y := by
  unfold exF
  cases he : C.ex with
  | none => rfl
  | some p =>
    obtain ⟨w, h1, h2, h3⟩ := hC p he
    refine ite_eq_right fun h => h3 ?_
    obtain ⟨fz, vz⟩ := extM_spec m hx
    rw [← of_word64 h, (mag_spec fz).2, vz] at h2
    rw [← word_of_abs hx h1 h2]; exact hl

theorem exF_neg (m : Mode) {C : Coef} {near : List (ℕ × ℕ)} (hC : ExNeg C near) {x : Binary32} (hx : F32.Fin32 x)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = none) (y : Binary64) :
    exF C (Row.word64 (extM m x)) y = y := by
  unfold exF
  cases he : C.ex with
  | none => rfl
  | some p =>
    obtain ⟨w, h1, h2, h0, h3⟩ := hC p he
    refine ite_eq_right fun h => h3 ?_
    rw [← of_word64 h, (extM_spec m hx).2] at h2
    have hw := word_of_abs hx h1 (by rw [h2, abs_neg, abs_of_pos h0])
    have hb := F32.bits32_lt x
    have hs := (F32.val_word_sign x hx).1
    have : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := fun h => by
      have := hs h; linarith only [this, h2, h0]
    rw [show w + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega]; exact hl

/-! ## The shell -/

/-- The word `x` is beyond `1`, or NaN. -/
theorem out_word {x : Binary32} (h : ¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1)) :
    (0x3f800000#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat := by
  rw [F32.ax_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  by_contra hc
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨-, b2, b3, -⟩ := arc_abs_bounds hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h' | h'
  · exact h ⟨hx, (b2 h').le⟩
  · exact h ⟨hx, (b3 (by omega)).le⟩

theorem in_word {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ 1) :
    ¬ (0x3f800000#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat := by
  rw [F32.ax_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  exact fun hc => absurd ((arc_abs_bounds hx).2.2.2 hc) (not_lt.2 h)

/-- `laneF` off `[-1, 1]`. -/
theorem laneF_nan (m : Mode) (L : Binary32 → Binary64) : ArcNaN32 (laneF m L) := fun x h => by
  unfold laneF; rw [ite_eq_left (out_word h)]; decide +kernel

theorem laneF_in (m : Mode) (L : Binary32 → Binary64) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ 1) :
    laneF m L x = rndM m (L x) := by
  unfold laneF; rw [ite_eq_right (in_word hx h)]

/-- An input of `[-1, 1]` that is no zero: below `1`, or `1`, or `-1`. -/
theorem one_cases {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ 1) :
    |F32.val x| < 1 ∨ x = ExecFloat.Binary.ofNatBits 0x3f800000 ∨ x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
  obtain ⟨-, b2, -, b4⟩ := arc_abs_bounds hx
  have hb := F32.bits32_lt x
  have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases Nat.lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h' | h' | h'
  · exact .inl (b2 h')
  · rcases (by omega : ExecFloat.Binary.toNatBits x = 0x3f800000 ∨ ExecFloat.Binary.toNatBits x = 0xbf800000)
      with e | e <;> rw [e] at hx'
    · exact .inr (.inl hx')
    · exact .inr (.inr hx')
  · exact absurd (b4 h') (not_lt.2 h)

/-- The two zeros. -/
theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h
  have hb := F32.bits32_lt x
  have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with e | e <;> rw [e] at hx'
  · exact .inl hx'
  · exact .inr hx'

/-- A nonzero binary32 value of at most `1` is its rounding. -/
theorem isRound_self (m : Mode) {y : Binary32} (fy : F32.Fin32 y) {F : ℝ} (hF0 : F ≠ 0) (hF1 : |F| ≤ 1)
    (hy : F32.val y = F) : F32.IsRound m F y := by
  have e : Model.roundAt F32.fmt F m = F :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (hy ▸ F32.onGrid_val fy)) _
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound
  rw [e, ite_eq_left (hF1.trans hM)]
  exact ⟨fy, hy, fun h => absurd h hF0⟩

/-- `+0` is the rounding of `0`. -/
theorem isRound_zero (m : Mode) : F32.IsRound m 0 (ExecFloat.Binary.ofNatBits 0) := by
  obtain ⟨hzf, hzv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have e : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound
  rw [e, abs_zero, ite_eq_left (by linarith only [hM])]
  exact ⟨hzf, by rw [hzv, Rat.cast_zero], fun _ => iff_of_false (by decide) (lt_irrefl _)⟩

end Mathri.Atan.Lane
