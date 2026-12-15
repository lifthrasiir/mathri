/-
The checks of the CellPoly `tanpif` that the kernel decides (docs/pif.md, "CellPoly"): the
listed inputs' rational quotient `Q = Qs/Qc` of the two kernels' polynomials, strictly inside the
cell of `|tan(πx)|` with its relative error `ε` (`ptNearOK`), and for the tiny ones the product
`|x|·π₆₄` (`ptTinyOK`); the exceptions, in the domain of the axiom, with a binary64 `z` in that
cell and of the sign of `tan(πx)` (`ptExcOK`), and with both signs of each word (`ptPairsOK`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Check
public import Mathri.Pi.F32.CR.CellPoly.Near

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The quotient `Qs/Qc` of the polynomials at the two reduced arguments of the fractional part
`f` of `|x|`. -/
def ptQ (c : ℚ) (cs : List ℚ) (f : ℚ) : ℚ :=
  pcRQ false f * pcHornerQ (pcRQ false f * pcRQ false f) c cs /
    (pcRQ true f * pcHornerQ (pcRQ true f * pcRQ true f) c cs)

/-- The check of one listed input: the word `w` of `|x|`, the cell `n` of `|tan(πx)|`. -/
def ptNearOK1 (c : ℚ) (cs : List ℚ) (ε : ℚ) (w n : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | none => false
  | some a => pcCellOK ε n (ptQ c cs (a - ⌊a⌋))

/-- `w` is the word of an exception. -/
def ptIsExc (E : List (ℕ × ℕ)) (w : ℕ) : Bool := E.any fun e => e.1 == w

/-- Every listed input that is neither tiny (`ptTinyOK`) nor an exception passes. -/
def ptNearOK (c : ℚ) (cs : List ℚ) (ε : ℚ) (near E : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < 0x31000000) || ptIsExc E p.1 || ptNearOK1 c cs ε p.1 p.2

/-- Both signs of every exception's word are exceptions. -/
def ptPairsOK (E : List (ℕ × ℕ)) : Bool :=
  E.all fun e => ptIsExc E (e.1 % 2 ^ 31) && ptIsExc E (e.1 % 2 ^ 31 + 2 ^ 31)

/-- The binary32 of the word `w` is finite, with `2^-29 ≤ |x| < 2^21` and `4x` no integer. -/
def ptDom (w : ℕ) : Bool :=
  decide (w < 2 ^ 32) && decide (0x31000000 ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x4a000000) &&
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | some q => (4 * q).den != 1
  | none => false

/-- The sign of the binary64 of the word `zw` is that of `tan(πx)` for the binary32 of the word
`w`: `tan(πx) < 0` exactly when `x < 0` matches a fractional part of `|x|` below `1/2`. -/
def ptSgnOK (w zw : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32),
    ExecFloat.Binary.toRat? (f64w zw) with
  | some a, some q => decide (q < 0 ↔ (a < 0 ↔ |a| - ⌊|a|⌋ < 1 / 2))
  | _, _ => false

/-- The exceptions: in the domain, listed in `near` with a cell that holds `|z|`, and `z` of the
sign of `tan(πx)`. -/
def ptExcOK (near E : List (ℕ × ℕ)) : Bool :=
  E.all fun p => ptDom p.1 &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => pcInCellAbs n (f64w p.2) && ptSgnOK p.1 p.2
    | none => false

/-- `π` in binary64, as a rational. -/
def ptPiQ : ℚ := 884279719003555 / 281474976710656

/-- The check of one listed tiny input (`|x| < 2^-29`, the word `w` of `|x|`): `|x|·π₆₄` with the
error of one rounding, `2^-52 + 2^-60`, strictly inside the cell `n`. -/
def ptTinyOK1 (w n : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | none => false
  | some a => pcCellOK (1 / 2 ^ 52 + 1 / 2 ^ 60) n (a * ptPiQ)

/-- Every listed tiny input passes. -/
def ptTinyOK (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x31000000 ≤ p.1) || ptTinyOK1 p.1 p.2

/-- **A listed input that passes**: for every `K` within 1 of `|x|`, a real within `ε·Q` of the
quotient `Q` of the polynomials lies in the cell `n`. -/
theorem ptNearOK_spec {c : ℚ} {cs : List ℚ} {ε : ℚ} {near E : List (ℕ × ℕ)}
    (hok : ptNearOK c cs ε near E = true) {x : Binary32} {n : ℕ}
    (hl : (ExecFloat.Binary.toNatBits x, n) ∈ near)
    (hlo : 0x31000000 ≤ ExecFloat.Binary.toNatBits x)
    (hs : ptIsExc E (ExecFloat.Binary.toNatBits x) = false)
    {K : ℤ} (hK : |F32.val x - K| ≤ 1) {y : ℝ}
    (hy : |y - pcRR false (F32.val x - K) *
          hornerR (pcRR false (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) /
        (pcRR true (F32.val x - K) *
          hornerR (pcRR true (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))))| ≤
      (ε : ℝ) * (pcRR false (F32.val x - K) *
          hornerR (pcRR false (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) /
        (pcRR true (F32.val x - K) *
          hornerR (pcRR true (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ)))))) :
    F32.g25 n < y ∧ y < F32.g25 (n + 1) := by
  simp only [ptNearOK, List.all_eq_true] at hok
  have h1 := hok _ hl
  simp only [show ¬ ExecFloat.Binary.toNatBits x < 0x31000000 by omega, decide_false, hs,
    Bool.false_or] at h1
  unfold ptNearOK1 at h1
  rw [ExecFloat.Binary.ofNatBits_toNatBits x] at h1
  split at h1
  · exact absurd h1 (by simp)
  rename_i a ha
  have hxa : F32.val x = a := ExecFloat.Binary.toReal_of_toRat?_eq_some ha
  have hfl : ⌊F32.val x⌋ = ⌊a⌋ := by rw [hxa]; exact_mod_cast Rat.floor_cast a
  have hr : ∀ cos : Bool, pcRR cos (F32.val x - K) = ((pcRQ cos (a - ⌊a⌋) : ℚ) : ℝ) := by
    intro cos; rw [pcRR_floor cos hK, pcRQ_cast, hfl, hxa]; push_cast; rfl
  have hQ : pcRR false (F32.val x - K) *
          hornerR (pcRR false (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) /
        (pcRR true (F32.val x - K) *
          hornerR (pcRR true (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ)))) =
      ((ptQ c cs (a - ⌊a⌋) : ℚ) : ℝ) := by
    rw [hr false, hr true, ptQ, Rat.cast_div, Rat.cast_mul, Rat.cast_mul, pcHornerQ_cast,
      pcHornerQ_cast, Rat.cast_mul, Rat.cast_mul, sq, sq]
  rw [hQ] at hy
  simp only [pcCellOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  generalize ptQ c cs (a - ⌊a⌋) = Q at hy h1
  obtain ⟨c1, c2⟩ := h1
  have r1 := (Rat.cast_lt (K := ℝ)).2 c1
  have r2 := (Rat.cast_lt (K := ℝ)).2 c2
  push_cast at r1 r2
  rw [g25Q_eq] at r1 r2
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  constructor <;> linarith

/-- What `ptDom` gives about `x`. -/
theorem ptDom_spec {x : Binary32} (h : ptDom (ExecFloat.Binary.toNatBits x) = true) :
    F32.Fin32 x ∧ 0x31000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4a000000 ∧ ∀ k : ℤ, 4 * F32.val x ≠ k := by
  unfold ptDom at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  generalize hq : ExecFloat.Binary.toRat? x = o at h3
  cases o with
  | none => exact absurd h3 (by simp)
  | some q =>
    have hf : F32.Fin32 x :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel x) hq
    have hv : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, h1, h2, fun k hk => ?_⟩
    rw [hv] at hk
    have : 4 * q = k := by exact_mod_cast hk
    simp only [this, Rat.den_intCast] at h3
    simp at h3

/-- **The sign of `tan(πa)`** off the multiples of `1/2`: negative exactly when `a < 0` matches a
fractional part of `|a|` below `1/2`. -/
theorem pt_tan_neg_iff {a : ℝ} (hq : ∀ k : ℤ, 2 * a ≠ k) :
    Real.tan (Real.pi * a) < 0 ↔ (a < 0 ↔ |a| - ⌊|a|⌋ < 1 / 2) := by
  have hpi := Real.pi_pos
  set A := |a| with hAdef
  have hf0 : 0 ≤ A - ⌊A⌋ := Int.fract_nonneg A
  have hf1 : A - ⌊A⌋ < 1 := Int.fract_lt_one A
  have h2A : ∀ k : ℤ, 2 * A ≠ k := by
    intro k hk
    rcases abs_choice a with e | e <;> rw [hAdef, e] at hk
    · exact hq k hk
    · exact hq (-k) (by push_cast; linarith)
  have hfz : A - ⌊A⌋ ≠ 0 := fun e => h2A (2 * ⌊A⌋) (by push_cast; linarith)
  have hfh : A - ⌊A⌋ ≠ 1 / 2 := fun e => h2A (2 * ⌊A⌋ + 1) (by push_cast; linarith)
  have hT : Real.tan (Real.pi * A) = Real.tan (Real.pi * (A - ⌊A⌋)) := by
    rw [← Real.tan_add_int_mul_pi (Real.pi * (A - ⌊A⌋)) ⌊A⌋]; ring_nf
  have hsgn : (A - ⌊A⌋ < 1 / 2 → 0 < Real.tan (Real.pi * A)) ∧
      (1 / 2 < A - ⌊A⌋ → Real.tan (Real.pi * A) < 0) := by
    rw [hT]
    refine ⟨fun h => Real.tan_pos_of_pos_of_lt_pi_div_two ?_ ?_, fun h => ?_⟩
    · exact mul_pos hpi (lt_of_le_of_ne hf0 (Ne.symm hfz))
    · nlinarith
    · have e : Real.pi * (A - ⌊A⌋) = Real.pi * (A - ⌊A⌋ - 1) + ((1 : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [e, Real.tan_add_int_mul_pi]
      exact Real.tan_neg_of_neg_of_pi_div_two_lt (by nlinarith) (by nlinarith)
  have ha0 : a ≠ 0 := fun e => hq 0 (by rw [e]; simp)
  rcases lt_or_gt_of_ne ha0 with hn | hp
  · have e : Real.tan (Real.pi * a) = -Real.tan (Real.pi * A) := by
      rw [hAdef, abs_of_neg hn, mul_neg, Real.tan_neg, neg_neg]
    rw [e]
    simp only [hn, true_iff, Left.neg_neg_iff]
    constructor
    · intro h
      by_contra hc
      exact absurd (hsgn.2 (lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hfh))) (not_lt.2 h.le)
    · exact hsgn.1
  · have e : Real.tan (Real.pi * a) = Real.tan (Real.pi * A) := by
      rw [hAdef, abs_of_pos hp]
    rw [e]
    simp only [not_lt.2 hp.le, false_iff]
    constructor
    · intro h hc; exact absurd (hsgn.1 hc) (not_lt.2 h.le)
    · intro h
      exact hsgn.2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hfh))

/-- What `ptSgnOK` gives: the sign of `z` is that of `tan(πx)`. -/
theorem ptSgnOK_spec {x : Binary32} {zw : ℕ} (h : ptSgnOK (ExecFloat.Binary.toNatBits x) zw = true)
    (hq : ∀ k : ℤ, 2 * F32.val x ≠ k) :
    (val (f64w zw) < 0 ↔ Real.tan (Real.pi * F32.val x) < 0) := by
  unfold ptSgnOK at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  split at h
  · rename_i a q ha hz
    simp only [decide_eq_true_eq] at h
    have hxa : F32.val x = a := ExecFloat.Binary.toReal_of_toRat?_eq_some ha
    have hzq : val (f64w zw) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hz
    rw [pt_tan_neg_iff hq, hzq, hxa, Rat.cast_lt_zero, h, Rat.cast_lt_zero]
    have e : |(a : ℝ)| - ⌊|(a : ℝ)|⌋ = ((|a| - ⌊|a|⌋ : ℚ) : ℝ) := by
      rw [← Rat.cast_abs, Rat.floor_cast]; push_cast; rfl
    rw [e, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, Rat.cast_lt]
  · exact absurd h (by simp)

/-- **A listed tiny input**: a real within `2^-52 + 2^-60` of `|x|·π₆₄` lies in its cell. -/
theorem ptTinyOK_spec {near : List (ℕ × ℕ)} (hok : ptTinyOK near = true) {x : Binary32} {n : ℕ}
    (hl : (ExecFloat.Binary.toNatBits x, n) ∈ near)
    (ht : ExecFloat.Binary.toNatBits x < 0x31000000) {y : ℝ}
    (hy : |y - F32.val x * (ptPiQ : ℝ)| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 60) * (F32.val x * (ptPiQ : ℝ))) :
    F32.g25 n < y ∧ y < F32.g25 (n + 1) := by
  simp only [ptTinyOK, List.all_eq_true] at hok
  have h1 := hok _ hl
  simp only [show ¬ (0x31000000 ≤ ExecFloat.Binary.toNatBits x) by omega, decide_false,
    Bool.false_or] at h1
  unfold ptTinyOK1 at h1
  rw [ExecFloat.Binary.ofNatBits_toNatBits x] at h1
  split at h1
  · exact absurd h1 (by simp)
  rename_i a ha
  have hxa : F32.val x = a := ExecFloat.Binary.toReal_of_toRat?_eq_some ha
  rw [hxa] at hy
  simp only [pcCellOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨c1, c2⟩ := h1
  have r1 := (Rat.cast_lt (K := ℝ)).2 c1
  have r2 := (Rat.cast_lt (K := ℝ)).2 c2
  push_cast at r1 r2
  rw [g25Q_eq] at r1 r2
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  constructor <;> linarith

/-- `ptIsExc` as membership. -/
theorem ptIsExc_iff (E : List (ℕ × ℕ)) (w : ℕ) : ptIsExc E w = true ↔ ∃ p ∈ E, p.1 = w := by
  simp [ptIsExc]

end Mathri.Pi
