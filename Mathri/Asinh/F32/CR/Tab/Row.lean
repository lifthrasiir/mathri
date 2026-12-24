/-
The rows of the tables of `asinhf` and `acoshf` against the polynomials `T` of their cells
(`rowA`, `rowC`), the checks of the whole tables (`asTabOK`, `acTabOK`), and what they give for
every cell on the real numbers (`RowA`, `RowC`):

* the coefficients are finite, and those past the first are small on the cell, so that the
  polynomial is evaluated within a few units in the last place;
* `P(d) = (1 - ε)·f(x)` within `7ε/16·f(x)` (`ε = 2^-38`, `f = arsinh`), or `12ε/16·f(x)`
  (`ε = 2^-36`, `f = arcosh(x)/√(x - 1)`).
-/
module

public import Mathri.Asinh.F32.CR.Tab.Check
public import Mathri.F64.Ops
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.Real Mathri.Real.Cheb Mathri.F64 FloatLib.Floats

/-- The binary64 of the word `k` of a table. -/
def ent (W : List (BitVec 64)) (k : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (W.getD k 0).toNat

/-- The value of the word `k`, if finite. -/
def entQ (W : List (BitVec 64)) (k : ℕ) : Option ℚ := ExecFloat.Binary.toRat? (ent W k)

theorem entQ_spec {W : List (BitVec 64)} {k : ℕ} {q : ℚ} (h : entQ W k = some q) :
    Fin64 (ent W k) ∧ val (ent W k) = q :=
  Mathri.Log2.of_toRat? h

/-! ## `asinhf` -/

/-- The checks of the row `i` of `asinhf` against `T`, on the coefficients. -/
def rowAQ (h : ℚ) (t : List ℤ) (c0 c1 c2 c3 c4 c5 : ℚ) : Bool :=
  decide (1 / 32 ≤ c0) && decide (c0 ≤ 3) && decide (|c1 * h| ≤ c0 / 16) &&
  decide (|c2 * h ^ 2| ≤ c0 / 256) && decide (|c3 * h ^ 3| ≤ c0 / 256) &&
  decide (|c4 * h ^ 4| ≤ c0 / 256) && decide (|c5 * h ^ 5| ≤ c0 / 256) &&
  decide (2 ^ 85 ≤ zlow t) &&
  nearZ [c0, c1 * h, c2 * h ^ 2, c3 * h ^ 3, c4 * h ^ 4, c5 * h ^ 5] t 38 (3 * 2 ^ 49)

def rowA (W : List (BitVec 64)) (i : ℕ) (t : List ℤ) : Bool :=
  match entQ W (8 * i), entQ W (8 * i + 1), entQ W (8 * i + 2), entQ W (8 * i + 3),
    entQ W (8 * i + 4), entQ W (8 * i + 5) with
  | some c0, some c1, some c2, some c3, some c4, some c5 => rowAQ (hA i) t c0 c1 c2 c3 c4 c5
  | _, _, _, _, _, _ => false

/-- The checks of the table `W` with the polynomials `ts`, `t0` that of the cell `[0, 2^-4]`. -/
def asTabOK (W : List (BitVec 64)) (t0 : List ℤ) (ts : List (List ℤ)) : Bool :=
  W.length == 1024 && ts.length == 112 && asCellZ 32 1 0 t0 &&
    asWalk (rowA W) 0 (zat1 t0) ts

/-- What a row of `asinhf` promises: the polynomial `c0 + … + c5·d^5` on `d = h·s`. -/
structure RowA (c h : ℝ) (p0 p1 p2 p3 p4 p5 : Binary64) : Prop where
  f0 : Fin64 p0
  f1 : Fin64 p1
  f2 : Fin64 p2
  f3 : Fin64 p3
  f4 : Fin64 p4
  f5 : Fin64 p5
  lo : 1 / 32 ≤ val p0
  hi : val p0 ≤ 3
  b1 : |val p1 * h| ≤ val p0 / 16
  b2 : |val p2 * h ^ 2| ≤ val p0 / 256
  b3 : |val p3 * h ^ 3| ≤ val p0 / 256
  b4 : |val p4 * h ^ 4| ≤ val p0 / 256
  b5 : |val p5 * h ^ 5| ≤ val p0 / 256
  near : ∀ s : ℝ, |s| ≤ 1 → 1 / 64 ≤ Real.arsinh (c + h * s) ∧
    |val p0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 + val p3 * (h * s) ^ 3 +
      val p4 * (h * s) ^ 4 + val p5 * (h * s) ^ 5 - (1 - 1 / 2 ^ 38) * Real.arsinh (c + h * s)| ≤
      7 / 2 ^ 42 * Real.arsinh (c + h * s)

theorem rowA_spec {W : List (BitVec 64)} {i : ℕ} {t : List ℤ} (hk : rowA W i t = true) {E : ℝ}
    (hE : E ≤ 1 / 2 ^ 49)
    (hT : ∀ s : ℝ, |s| ≤ 1 → |pv (tOf t) s - Real.arsinh ((cA i : ℝ) + hA i * s)| ≤ E) :
    RowA (cA i) (hA i) (ent W (8 * i)) (ent W (8 * i + 1)) (ent W (8 * i + 2)) (ent W (8 * i + 3))
      (ent W (8 * i + 4)) (ent W (8 * i + 5)) := by
  unfold rowA at hk
  cases h0 : entQ W (8 * i) with
  | none => rw [h0] at hk; simp at hk
  | some c0 =>
  cases h1 : entQ W (8 * i + 1) with
  | none => rw [h0, h1] at hk; simp at hk
  | some c1 =>
  cases h2 : entQ W (8 * i + 2) with
  | none => rw [h0, h1, h2] at hk; simp at hk
  | some c2 =>
  cases h3 : entQ W (8 * i + 3) with
  | none => rw [h0, h1, h2, h3] at hk; simp at hk
  | some c3 =>
  cases h4 : entQ W (8 * i + 4) with
  | none => rw [h0, h1, h2, h3, h4] at hk; simp at hk
  | some c4 =>
  cases h5 : entQ W (8 * i + 5) with
  | none => rw [h0, h1, h2, h3, h4, h5] at hk; simp at hk
  | some c5 =>
  rw [h0, h1, h2, h3, h4, h5] at hk
  simp only [rowAQ, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ := hk
  obtain ⟨f0, v0⟩ := entQ_spec h0
  obtain ⟨f1, v1⟩ := entQ_spec h1
  obtain ⟨f2, v2⟩ := entQ_spec h2
  obtain ⟨f3, v3⟩ := entQ_spec h3
  obtain ⟨f4, v4⟩ := entQ_spec h4
  obtain ⟨f5, v5⟩ := entQ_spec h5
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  refine ⟨f0, f1, f2, f3, f4, f5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [v0]; have := cast k1; push_cast at this; exact this
  · rw [v0]; have := cast k2; push_cast at this; exact this
  · rw [v0, v1]; have := cast k3; push_cast at this; exact this
  · rw [v0, v2]; have := cast k4; push_cast at this; exact this
  · rw [v0, v3]; have := cast k5; push_cast at this; exact this
  · rw [v0, v4]; have := cast k6; push_cast at this; exact this
  · rw [v0, v5]; have := cast k7; push_cast at this; exact this
  · have n := nearZ_spec k9 hs
    have q := hT s hs
    have l := plow_le hs (tOf t)
    have k8' : (1 : ℝ) / 32 ≤ (plow (tOf t) : ℝ) := by
      have : (2 : ℚ) ^ 85 ≤ zlow t := by exact_mod_cast k8
      rw [tOf, plow_sc (by positivity)]
      have h2 : ((1 / 32 : ℚ) : ℝ) ≤ ((1 / 2 ^ 90 * zlow t : ℚ) : ℝ) := by
        refine cast (le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))); norm_num
      push_cast at h2 ⊢; exact h2
    push_cast at n
    rw [v0, v1, v2, v3, v4, v5]
    simp only [pv_cons, pv_nil] at n
    push_cast at n
    set y := Real.arsinh ((cA i : ℝ) + hA i * s)
    obtain ⟨t1, t2⟩ := abs_le.1 (q.trans hE)
    have y1 : (1 : ℝ) / 64 ≤ y := by
      linarith only [l, k8', t2, show (1 : ℝ) / 2 ^ 49 ≤ 1 / 64 by norm_num]
    refine ⟨y1, ?_⟩
    have e : (c0 : ℝ) + c1 * (hA i * s) + c2 * (hA i * s) ^ 2 + c3 * (hA i * s) ^ 3 +
        c4 * (hA i * s) ^ 4 + c5 * (hA i * s) ^ 5 =
        c0 + s * (c1 * hA i + s * (c2 * hA i ^ 2 + s * (c3 * hA i ^ 3 + s * (c4 * hA i ^ 4 +
          s * (c5 * hA i ^ 5 + s * 0))))) := by ring
    rw [e]
    rw [abs_le] at n ⊢
    constructor <;> nlinarith only [n.1, n.2, t1, t2, y1, l]

/-- **Every row of `asinhf`.** -/
theorem asTab_spec {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (h : asTabOK W t0 ts = true) : W.length = 1024 ∧ ∀ i < 112,
      RowA (cA i) (hA i) (ent W (8 * i)) (ent W (8 * i + 1)) (ent W (8 * i + 2))
        (ent W (8 * i + 3)) (ent W (8 * i + 4)) (ent W (8 * i + 5)) := by
  unfold asTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun i hi => ?_⟩
  have a := asCell_spec (asCell_of_Z h3 (c := 1 / 32) (h := 1 / 32) (by norm_num) (by norm_num))
    (E := 0) (by norm_num) (s := 1) (by norm_num)
  have e0 : ((1 / 32 : ℚ) : ℝ) + ((1 / 32 : ℚ) : ℝ) * 1 = (cA 0 : ℝ) - hA 0 := by
    unfold cA hA; norm_num
  rw [e0] at a
  have ev : ((zat1 t0 : ℤ) : ℝ) / 2 ^ 90 = pv (tOf t0) 1 := by
    have := pvQ_cast 1 (tOf t0)
    rw [tOf, pvQ_sc_one] at this
    rw [tOf]; push_cast at this; rw [← this]; ring
  have a' : |((zat1 t0 : ℤ) : ℝ) / 2 ^ 90 - Real.arsinh ((cA 0 : ℝ) - hA 0)| ≤ ((3 * gap : ℚ) : ℝ) := by
    rw [ev]; push_cast at a ⊢; linarith only [a]
  obtain ⟨T, c1, c2⟩ := asWalk_spec ts 0 _ _ h4 a' (by unfold gap; norm_num) i (by rw [h2]; exact hi)
  rw [Nat.zero_add] at c1 c2
  refine rowA_spec c1 ?_ c2
  rw [h2]; unfold gap; norm_num

/-! ## `acoshf` -/

/-- The checks of the row `i` of `acoshf` against `T`, on the coefficients. -/
def rowCQ (h : ℚ) (t : List ℤ) (c0 c1 c2 c3 : ℚ) : Bool :=
  decide (1 / 2 ≤ c0) && decide (c0 ≤ 3 / 2) && decide (|c1 * h| ≤ c0 / 16) &&
  decide (|c2 * h ^ 2| ≤ c0 / 256) && decide (|c3 * h ^ 3| ≤ c0 / 256) &&
  decide (2 ^ 89 ≤ zlow t) &&
  nearZ [c0, c1 * h, c2 * h ^ 2, c3 * h ^ 3] t 36 (11 * 2 ^ 50)

def rowC (W : List (BitVec 64)) (i : ℕ) (t : List ℤ) : Bool :=
  match entQ W (4 * i), entQ W (4 * i + 1), entQ W (4 * i + 2), entQ W (4 * i + 3) with
  | some c0, some c1, some c2, some c3 => rowCQ (hC i) t c0 c1 c2 c3
  | _, _, _, _ => false

def acTabOK (W : List (BitVec 64)) (ts : List (List ℤ)) : Bool :=
  W.length == 1024 && ts.length == 192 && acWalk (rowC W) 0 (zatm1 (ts.headD [])) ts

/-- What a row of `acoshf` promises: the polynomial `c0 + … + c3·d^3` on `d = h·s`, against
`G(t) = arcosh (1 + t) / √t` at `t = c + h·s`. -/
structure RowC (c h : ℝ) (p0 p1 p2 p3 : Binary64) : Prop where
  f0 : Fin64 p0
  f1 : Fin64 p1
  f2 : Fin64 p2
  f3 : Fin64 p3
  lo : 1 / 2 ≤ val p0
  hi : val p0 ≤ 3 / 2
  b1 : |val p1 * h| ≤ val p0 / 16
  b2 : |val p2 * h ^ 2| ≤ val p0 / 256
  b3 : |val p3 * h ^ 3| ≤ val p0 / 256
  near : ∀ s : ℝ, |s| ≤ 1 → 0 < c + h * s → ∃ y : ℝ, 1 / 4 ≤ y ∧
    √(c + h * s) * y = Real.arcosh (1 + (c + h * s)) ∧
    |val p0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 + val p3 * (h * s) ^ 3 -
      (1 - 1 / 2 ^ 36) * y| ≤ 12 / 2 ^ 40 * y

theorem rowC_spec {W : List (BitVec 64)} {i : ℕ} {t : List ℤ} (hk : rowC W i t = true) {E : ℝ}
    (hE : E ≤ 1 / 2 ^ 49)
    (hT : ∀ s : ℝ, |s| ≤ 1 → |√((cC i : ℝ) + hC i * s) * pv (tOf t) s -
      Real.arcosh (1 + √((cC i : ℝ) + hC i * s) ^ 2)| ≤ E * √((cC i : ℝ) + hC i * s)) :
    RowC (cC i) (hC i) (ent W (4 * i)) (ent W (4 * i + 1)) (ent W (4 * i + 2)) (ent W (4 * i + 3)) := by
  unfold rowC at hk
  cases h0 : entQ W (4 * i) with
  | none => rw [h0] at hk; simp at hk
  | some c0 =>
  cases h1 : entQ W (4 * i + 1) with
  | none => rw [h0, h1] at hk; simp at hk
  | some c1 =>
  cases h2 : entQ W (4 * i + 2) with
  | none => rw [h0, h1, h2] at hk; simp at hk
  | some c2 =>
  cases h3 : entQ W (4 * i + 3) with
  | none => rw [h0, h1, h2, h3] at hk; simp at hk
  | some c3 =>
  rw [h0, h1, h2, h3] at hk
  simp only [rowCQ, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k8⟩, k9⟩ := hk
  obtain ⟨f0, v0⟩ := entQ_spec h0
  obtain ⟨f1, v1⟩ := entQ_spec h1
  obtain ⟨f2, v2⟩ := entQ_spec h2
  obtain ⟨f3, v3⟩ := entQ_spec h3
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  refine ⟨f0, f1, f2, f3, ?_, ?_, ?_, ?_, ?_, fun s hs hpos => ?_⟩
  · rw [v0]; have := cast k1; push_cast at this; exact this
  · rw [v0]; have := cast k2; push_cast at this; exact this
  · rw [v0, v1]; have := cast k3; push_cast at this; exact this
  · rw [v0, v2]; have := cast k4; push_cast at this; exact this
  · rw [v0, v3]; have := cast k5; push_cast at this; exact this
  · have n := nearZ_spec k9 hs
    have q := hT s hs
    have l := plow_le hs (tOf t)
    have k8' : (1 : ℝ) / 2 ≤ (plow (tOf t) : ℝ) := by
      have : (2 : ℚ) ^ 89 ≤ zlow t := by exact_mod_cast k8
      rw [tOf, plow_sc (by positivity)]
      have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((1 / 2 ^ 90 * zlow t : ℚ) : ℝ) := by
        refine cast (le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))); norm_num
      push_cast at h2 ⊢; exact h2
    push_cast at n
    rw [v0, v1, v2, v3]
    simp only [pv_cons, pv_nil] at n
    push_cast at n
    set w := √((cC i : ℝ) + hC i * s) with hw
    have w0 : 0 < w := Real.sqrt_pos.2 hpos
    have w2 : w ^ 2 = (cC i : ℝ) + hC i * s := Real.sq_sqrt hpos.le
    rw [w2] at q
    set A := Real.arcosh (1 + ((cC i : ℝ) + hC i * s))
    have q' : |pv (tOf t) s - A / w| ≤ E := by
      have e : pv (tOf t) s - A / w = (w * pv (tOf t) s - A) / w := by field_simp
      rw [e, abs_div, abs_of_pos w0, div_le_iff₀ w0]; exact q
    obtain ⟨t1, t2⟩ := abs_le.1 (q'.trans hE)
    have y1 : (1 : ℝ) / 4 ≤ A / w := by
      linarith only [l, k8', t2, show (1 : ℝ) / 2 ^ 49 ≤ 1 / 4 by norm_num]
    refine ⟨A / w, y1, by field_simp, ?_⟩
    have e : (c0 : ℝ) + c1 * (hC i * s) + c2 * (hC i * s) ^ 2 + c3 * (hC i * s) ^ 3 =
        c0 + s * (c1 * hC i + s * (c2 * hC i ^ 2 + s * (c3 * hC i ^ 3 + s * 0))) := by ring
    rw [e]
    rw [abs_le] at n ⊢
    constructor <;> nlinarith only [n.1, n.2, t1, t2, y1, l]

/-- **Every row of `acoshf`.** -/
theorem acTab_spec {W : List (BitVec 64)} {ts : List (List ℤ)} (h : acTabOK W ts = true) :
    W.length = 1024 ∧ ∀ i < 192,
      RowC (cC i) (hC i) (ent W (4 * i)) (ent W (4 * i + 1)) (ent W (4 * i + 2)) (ent W (4 * i + 3)) := by
  unfold acTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  refine ⟨h1, fun i hi => ?_⟩
  have e0 : (cC 0 : ℝ) - hC 0 = 0 := by unfold cC hC; norm_num
  obtain ⟨T, c1, c2⟩ := acWalk_spec ts 0 _ (2 * gap) h4 le_rfl (by
    rw [e0, Real.sqrt_zero]; norm_num) i (by rw [h2]; exact hi)
  rw [Nat.zero_add] at c1 c2
  refine rowC_spec c1 (E := ((2 * gap : ℚ) : ℝ) + gap * ts.length) ?_ c2
  rw [h2]; unfold gap; norm_num

end Mathri.Asinh.Tab
