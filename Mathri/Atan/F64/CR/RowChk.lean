/-
The check of a table of polynomials for `S(w) = arcsin(√w)/√w`, `0 ≤ w ≤ 1/4`, by integer arithmetic.

A table holds rows of eight binary64 words `c₀ … c₇`; row `j ≤ 32` stands for
`c₀ + c₁ + t·(c₂ + c₃·t + … + c₇·t⁵)` near `κ·S(j/128 + t)`, `|t| ≤ 2^-8` (`κ = 1`, or `1/π` for
`asinpi`, `acospi`). The proved degree-17 polynomial `1 + w·P(w)` of `Mathri.Atan.F64.CR.SqApprox` is
within `2^-68·1.01` of `S`, so a row needs only a comparison of polynomials with rational coefficients:
their difference, times `2^456` in `u = 2^12·t`, is shifted to the centres of 16 boxes of half-width
`1`, where the sum of the absolute values of its coefficients bounds it (`rowBox`; the coefficients
from `u⁹` on are bounded once for the row). `rowOK` also bounds
the coefficients, for the rounding errors. `row_spec`: what a row that passes gives.
-/
module

public import Mathri.Atan.F64.CR.SqData
public import Mathri.Real.Tanh
import Mathri.Atan.F64.CR.SqApprox
import Mathri.Atan.F32.Table

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sinh Mathri.Atan.F64.CR.SqData FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2^109` times the coefficients of `1 + w·P(w)`. -/
def rowT : List ℤ := (2 ^ 109 : ℤ) :: sqCrP.map fun a => (a * 2 ^ 109).num

/-- The rational `c·2^240` as an integer, if it is one. -/
def rowInt (c : ℚ) : Option ℤ := if (c * 2 ^ 240).den = 1 then some (c * 2 ^ 240).num else none

/-- `2^456·(κ·(1 + w·P(w)) - row(t))` as a polynomial in `u = 2^12·t`, `w = j/128 + t`, for the
integers `C` of the row (`c₀ + c₁, c₂, …, c₇`, times `2^240`), `κ = k/2^131`. -/
def rowDiff (k : ℤ) (j : ℕ) (C : List ℤ) : List ℤ :=
  zadd (zshift (32 * j : ℕ) (zscale 12 (rowT.map (k * ·))))
    ((zscale 12 (C ++ List.replicate 12 0)).map ((-1) * ·))

/-- `|a₀| + 16·|a₁| + 16²·|a₂| + …`: a bound of the polynomial for `|u| ≤ 16`. -/
def zabs16 : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + 16 * zabs16 p

/-- The polynomial is at most `B` on the boxes around the centres `2i - 15`: the sum of the absolute
values of its first nine coefficients, shifted there, and once the bound of the others. -/
def rowBox (D : List ℤ) (B : ℤ) (lo n : ℕ) : Bool :=
  let D0 := D.take 9
  let r := B - 16 ^ 9 * zabs16 (D.drop 9)
  (List.range' lo n).all fun i => decide (zabs (zshift (2 * (i : ℤ) - 15) D0) ≤ r)

/-- The values of a row's words. -/
def rowVals (T : List (BitVec 64)) (j : ℕ) : List ℚ :=
  (List.range 8).map fun i =>
    (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (8 * j + i) 0).toNat : Binary64)).getD
      0

/-- The words of a row are finite. -/
def rowFin (T : List (BitVec 64)) (j : ℕ) : Bool :=
  (List.range 8).all fun i =>
    (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (8 * j + i) 0).toNat :
      Binary64)).isSome

/-- The check of row `j`: the approximation within `B/2^456`, the sizes against `q` and `d`. -/
def rowOK (k B : ℤ) (q d : ℚ) (T : List (BitVec 64)) (j : ℕ) : Bool :=
  rowFin T j &&
  match rowVals T j with
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    (match rowInt (c0 + c1), rowInt c2, rowInt c3, rowInt c4, rowInt c5, rowInt c6, rowInt c7 with
      | some a, some b2, some b3, some b4, some b5, some b6, some b7 =>
        rowBox (rowDiff k j [a, b2, b3, b4, b5, b6, b7]) B (if j = 0 then 8 else 0)
          (if j = 0 ∨ j = 32 then 8 else 16)
      | _, _, _, _, _, _, _ => false) &&
    decide (0 ≤ c0) && decide (c0 ≤ 5 * q) && decide (|c1| ≤ 1 / 2 ^ 53) &&
    decide (|c3| ≤ q) && decide (|c4| ≤ q) && decide (|c5| ≤ q) && decide (|c6| ≤ q) &&
    decide (|c7| ≤ q) && decide (|c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ q) &&
    decide (|c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ d)
  | _ => false

/-! ## Soundness -/

private theorem zabs0 (p : List ℤ) : 0 ≤ zabs p := by
  induction p with
  | nil => simp [zabs]
  | cons a p ih => simp only [zabs]; have := abs_nonneg a; omega

private theorem zabs_le (p : List ℤ) {s : ℝ} (hs : |s| ≤ 1) : |zev p s| ≤ zabs p := by
  induction p with
  | nil => simp [zev, zabs]
  | cons a p ih =>
    simp only [zev, zabs]; push_cast
    have h1 : |s * zev p s| ≤ zabs p := by
      rw [abs_mul]
      calc |s| * |zev p s| ≤ 1 * zabs p := mul_le_mul hs ih (abs_nonneg _) zero_le_one
        _ = zabs p := one_mul _
    exact (abs_add_le _ _).trans (by linarith only [h1])

private theorem zev_mapc (a : ℤ) (q : List ℤ) (x : ℝ) : zev (q.map (a * ·)) x = a * zev q x := by
  induction q with
  | nil => simp [zev]
  | cons b q ih => simp only [List.map, zev, ih]; push_cast; ring

private theorem rowT_ev (w : ℝ) : zev rowT w = 2 ^ 109 * (1 + w * hb sqCrP w) := by
  have h : rowT = (2 ^ 109 : ℤ) :: sqCrP.map (fun a => (a * 2 ^ 109).num) := rfl
  have hd : ∀ a ∈ sqCrP, (a * 2 ^ 109).den = 1 := by decide +kernel
  have key : ∀ l : List ℚ, (∀ a ∈ l, (a * 2 ^ 109).den = 1) →
      zev (l.map fun a => (a * 2 ^ 109).num) w = 2 ^ 109 * hb l w := by
    intro l
    induction l with
    | nil => intro _; simp [zev, hb]
    | cons a l ih =>
      intro hl
      have ha := (Rat.den_eq_one_iff _).1 (hl a (by simp))
      have ha' : (((a * 2 ^ 109).num : ℤ) : ℝ) = a * 2 ^ 109 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) ha; push_cast at this; exact this
      simp only [List.map, zev, hb, ih fun b hb => hl b (by simp [hb]), ha']; ring
  rw [h]; simp only [zev, key _ hd]; push_cast; ring

private theorem rowInt_spec {c : ℚ} {n : ℤ} (h : rowInt c = some n) : (n : ℝ) = 2 ^ 240 * c := by
  unfold rowInt at h
  split_ifs at h with hd
  have ha := (Rat.den_eq_one_iff _).1 hd
  have ha' : (((c * 2 ^ 240).num : ℤ) : ℝ) = c * 2 ^ 240 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) ha; push_cast at this; exact this
  rw [← Option.some.inj h, ha']; ring

private theorem zabs16_le (p : List ℤ) {u : ℝ} (hu : |u| ≤ 16) : |zev p u| ≤ zabs16 p := by
  induction p with
  | nil => simp [zev, zabs16]
  | cons a p ih =>
    simp only [zev, zabs16]; push_cast
    have h1 : |u * zev p u| ≤ 16 * zabs16 p := by
      rw [abs_mul]; exact mul_le_mul hu ih (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [h1])

private theorem zev_split (n : ℕ) (p : List ℤ) (u : ℝ) :
    zev p u = zev (p.take n) u + u ^ n * zev (p.drop n) u := by
  induction n generalizing p with
  | zero => simp [zev]
  | succ n ih =>
    cases p with
    | nil => simp [zev]
    | cons a p => simp only [List.take_succ_cons, List.drop_succ_cons, zev, ih p]; ring

private theorem rowBox_spec {D : List ℤ} {B : ℤ} {lo n : ℕ} (h : rowBox D B lo n = true) (hn : 0 < n)
    (hln : lo + n ≤ 16)
    {u : ℝ} (h0 : 2 * (lo : ℝ) - 16 ≤ u) (h1 : u ≤ 2 * ((lo : ℝ) + n) - 16) : |zev D u| ≤ B := by
  unfold rowBox at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have hv : 0 ≤ (u + 16) / 2 := by
    have : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
    linarith only [h0, this]
  have hf1 := Nat.floor_le hv
  have hf2 := Nat.lt_floor_add_one ((u + 16) / 2)
  have hlo : lo ≤ ⌊(u + 16) / 2⌋₊ := Nat.le_floor (by linarith only [h0])
  set i := min ⌊(u + 16) / 2⌋₊ (lo + n - 1) with hi
  have hb := h i (by rw [List.mem_range'_1]; omega)
  simp only [decide_eq_true_eq] at hb
  have hs : |u - ((2 * (i : ℤ) - 15 : ℤ) : ℝ)| ≤ 1 := by
    push_cast
    rcases le_total ⌊(u + 16) / 2⌋₊ (lo + n - 1) with hle | hle
    · rw [hi, min_eq_left hle, abs_le]; constructor <;> linarith only [hf1, hf2]
    · rw [hi, min_eq_right hle]
      have hc : ((lo + n - 1 : ℕ) : ℝ) = lo + n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hl : ((lo + n - 1 : ℕ) : ℝ) ≤ ⌊(u + 16) / 2⌋₊ := by exact_mod_cast hle
      rw [hc] at hl ⊢
      rw [abs_le]; constructor <;> linarith only [hf1, hl, h1]
  have k1 := zabs_le (zshift (2 * (i : ℤ) - 15) (D.take 9)) hs
  rw [zev_shift, add_sub_cancel] at k1
  have hu : |u| ≤ 16 := by
    have h2 : (lo : ℝ) + n ≤ 16 := by exact_mod_cast hln
    have h3 : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith only [h0, h1, h2, h3]
  have k2 := zabs16_le (D.drop 9) hu
  have k3 : |u ^ 9 * zev (D.drop 9) u| ≤ 16 ^ 9 * zabs16 (D.drop 9) := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 9) k2 (abs_nonneg _) (by positivity)
  have hb' : (zabs (zshift (2 * (i : ℤ) - 15) (D.take 9)) : ℝ) ≤
      B - 16 ^ 9 * zabs16 (D.drop 9) := by exact_mod_cast hb
  rw [zev_split 9 D u]
  have k4 := abs_add_le (zev (D.take 9) u) (u ^ 9 * zev (D.drop 9) u)
  linarith only [k1, k3, k4, hb']

private theorem rowDiff_ev (k : ℤ) (j : ℕ) {C : List ℤ} (hC : C.length = 7) (t : ℝ) :
    zev (rowDiff k j C) (2 ^ 12 * t) =
      2 ^ 216 * (k * (2 ^ 109 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t))) - zev C t) := by
  have hT : (rowT.map (k * ·)).length = 19 := by
    rw [List.length_map]; decide +kernel
  have e1 := zev_scale 12 (rowT.map (k * ·)) (((32 * j : ℕ) : ℤ) + 2 ^ 12 * t)
  have e2 := zev_scale 12 (C ++ List.replicate 12 0) (2 ^ 12 * t)
  have hz : ∀ (l : List ℤ) (x : ℝ), zev (l ++ List.replicate 12 0) x = zev l x := by
    intro l x
    induction l with
    | nil => simp [zev, List.replicate]
    | cons a l ih => simp only [List.cons_append, zev, ih]
  rw [hT, zev_mapc, rowT_ev] at e1
  rw [hz, List.length_append, hC, List.length_replicate] at e2
  rw [show (((32 * j : ℕ) : ℤ) + 2 ^ 12 * t : ℝ) / 2 ^ 12 = j / 128 + t by push_cast; ring] at e1
  rw [show (2 ^ 12 * t : ℝ) / 2 ^ 12 = t by field_simp] at e2
  unfold rowDiff
  rw [zev_add, zev_shift, zev_mapc]
  have h12 : (2 : ℝ) ^ 12 ≠ 0 := by positivity
  apply mul_left_cancel₀ h12
  rw [mul_add, e1]
  push_cast at e2 ⊢
  linear_combination -e2

/-- **A row that passes**: its words are finite, and its polynomial is within `B/2^456` of
`(k/2^131)·(1 + w·P(w))`, `w = j/128 + t`, for every `|t| ≤ 2^-8` with `0 ≤ w ≤ 1/4`; with the bounds
of its coefficients. -/
theorem row_spec {k B : ℤ} {q d : ℚ} {T : List (BitVec 64)} {j : ℕ} (hj : j ≤ 32)
    (h : rowOK k B q d T j = true) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : ℝ,
      (∀ i, i < 8 → Fin64 (d64 (T.getD (8 * j + i) 0).toNat) ∧
        val (d64 (T.getD (8 * j + i) 0).toNat) = [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0) ∧
      (∀ t : ℝ, |t| ≤ 1 / 2 ^ 8 → 0 ≤ (j : ℝ) / 128 + t → (j : ℝ) / 128 + t ≤ 1 / 4 →
        |(k : ℝ) / 2 ^ 131 * (1 + ((j : ℝ) / 128 + t) * hb sqCrP ((j : ℝ) / 128 + t)) -
          (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))| ≤ (B : ℝ) / 2 ^ 456) ∧
      0 ≤ c0 ∧ c0 ≤ 5 * q ∧ |c1| ≤ 1 / 2 ^ 53 ∧ |c3| ≤ q ∧ |c4| ≤ q ∧ |c5| ≤ q ∧ |c6| ≤ q ∧
      |c7| ≤ q ∧ |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ q ∧ |c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ d := by
  unfold rowOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hf, h⟩ := h
  have hv : ∀ i, i < 8 → Fin64 (d64 (T.getD (8 * j + i) 0).toNat) ∧
      val (d64 (T.getD (8 * j + i) 0).toNat) = (((rowVals T j).getD i 0 : ℚ) : ℝ) := by
    intro i hi
    unfold rowFin at hf
    have h1 := (List.all_eq_true.1 hf) i (List.mem_range.2 hi)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨f, v⟩ := of_toRat? hr
    refine ⟨f, v.trans ?_⟩
    unfold rowVals
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, hr]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hV⟩ : ∃ c0 c1 c2 c3 c4 c5 c6 c7,
      rowVals T j = [c0, c1, c2, c3, c4, c5, c6, c7] := ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hV] at h hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => (Rat.cast_le (K := ℝ)).2 h
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, fun i hi => ⟨(hv i hi).1, (hv i hi).2.trans ?_⟩, ?_,
    by exact_mod_cast a0, by have := cast a1; push_cast at this; exact this,
    by have := cast a2; push_cast at this; exact this, by exact_mod_cast a3, by exact_mod_cast a4,
    by exact_mod_cast a5, by exact_mod_cast a6, by exact_mod_cast a7,
    by have := cast a8; push_cast at this; exact this,
    by have := cast a9; push_cast at this; exact this⟩
  · interval_cases i <;> rfl
  intro t ht hw0 hw1
  cases i0 : rowInt (c0 + c1) with
  | none => rw [i0] at h0; simp at h0
  | some b0 =>
  cases i2 : rowInt c2 with
  | none => rw [i0, i2] at h0; simp at h0
  | some b2 =>
  cases i3 : rowInt c3 with
  | none => rw [i0, i2, i3] at h0; simp at h0
  | some b3 =>
  cases i4 : rowInt c4 with
  | none => rw [i0, i2, i3, i4] at h0; simp at h0
  | some b4 =>
  cases i5 : rowInt c5 with
  | none => rw [i0, i2, i3, i4, i5] at h0; simp at h0
  | some b5 =>
  cases i6 : rowInt c6 with
  | none => rw [i0, i2, i3, i4, i5, i6] at h0; simp at h0
  | some b6 =>
  cases i7 : rowInt c7 with
  | none => rw [i0, i2, i3, i4, i5, i6, i7] at h0; simp at h0
  | some b7 =>
  rw [i0, i2, i3, i4, i5, i6, i7] at h0
  dsimp only at h0
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hbox : |zev (rowDiff k j [b0, b2, b3, b4, b5, b6, b7]) (2 ^ 12 * t)| ≤ B := by
    refine rowBox_spec h0 (by split_ifs <;> norm_num) (by split_ifs <;> omega) ?_ ?_
    · by_cases hj0 : j = 0
      · subst hj0; push_cast at hw0; simp only [↓reduceIte]; push_cast; linarith only [hw0]
      · simp only [hj0, ↓reduceIte]; push_cast; linarith only [t1]
    · by_cases hj0 : j = 0
      · subst hj0; simp only [true_or, ↓reduceIte]; push_cast; linarith only [t2]
      · by_cases hj1 : j = 32
        · subst hj1
          push_cast at hw1
          simp only [hj0, or_true, ↓reduceIte]; push_cast; linarith only [hw1]
        · simp only [hj0, hj1, or_self, ↓reduceIte]; push_cast; linarith only [t2]
  rw [rowDiff_ev k j rfl] at hbox
  have e : (k : ℝ) / 2 ^ 131 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t)) -
      (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) =
      (2 ^ 216 * (k * (2 ^ 109 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t))) -
        zev [b0, b2, b3, b4, b5, b6, b7] t)) / 2 ^ 456 := by
    have j0 := rowInt_spec i0
    push_cast at j0
    simp only [zev, j0, rowInt_spec i2, rowInt_spec i3, rowInt_spec i4, rowInt_spec i5,
      rowInt_spec i6, rowInt_spec i7]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 456)]
  exact div_le_div_of_nonneg_right hbox (by positivity)

end Mathri.Atan
