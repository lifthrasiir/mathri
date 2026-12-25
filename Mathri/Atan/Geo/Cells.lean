/-
The cells of `x·S(x²)` (`Mathri.ArcGeo`) for the programs on `u = 1 + x²` (`atan`) and `u = 1 - x²`
(`asin`, `acos`): `2^b` cells for each binade of `u`, geometric in the distance to the singularity of
`S`, so that one degree of polynomial serves them all.

The cell `p`, counted from `x = 0`, has centre `C0/2^s` and half-width `H0/2^s` in `w = x²`
(`s = b + 1`, for `asin` with the number of its binades more). The certified polynomial of a cell
(`Anch.q`) covers `1 + 2^-10` times its half-width, room for the rounding of `u`. `Anch.ok` checks it by the
differential equation and at the ends of the cell; `Anch.close`: then it is within `2^-65` of `S`. `Anch.okE` is
the check with bounds of its own, `Anch.close_of` what it gives.
-/
module

public import Mathri.Real.ArcGeo

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.Poly Mathri.ArcGeo

/-- The cells, and what the certified polynomials start from. -/
structure Anch where
  asn : Bool
  /-- `2^b` cells for each binade. -/
  b : ℕ
  /-- The number of binades (of `u` below 1 for `asn`). -/
  nb : ℕ
  /-- `2^110·S` at the centres. -/
  q : List ℤ
  /-- `2^110/√(1 - w)` at the centres (`asn`). -/
  v : List ℤ
  /-- `2^110·S` at the ends of the cells, from 0. -/
  e : List ℤ

namespace Anch

/-- `w` in units of `2^-s0`. -/
def s0 (A : Anch) : ℕ := if A.asn then A.b + 1 + A.nb else A.b + 1

/-- The half-width. -/
def H0 (A : Anch) (p : ℕ) : ℕ := if A.asn then 2 ^ (A.nb - 1 - p / 2 ^ A.b) else 2 ^ (p / 2 ^ A.b)

/-- The centre. -/
def C0 (A : Anch) (p : ℕ) : ℕ :=
  if A.asn then 2 ^ A.s0 - A.H0 p * (2 ^ (A.b + 2) - 1 - 2 * (p % 2 ^ A.b))
  else A.H0 p * (2 ^ (A.b + 1) + 1 + 2 * (p % 2 ^ A.b)) - 2 ^ (A.b + 1)

/-- The scale, the centre and the half-width of the certified polynomial's cell. -/
def S (A : Anch) : ℕ := A.s0 + 10
def C (A : Anch) (p : ℕ) : ℤ := (2 ^ 10 * A.C0 p : ℕ)
def H (A : Anch) (p : ℕ) : ℤ := (1025 * A.H0 p : ℕ)

/-- `2^110/√(1 - w)`, a polynomial. -/
def pV (A : Anch) (p : ℕ) : List ℤ := serV ((2 ^ A.S : ℕ) - A.C p) (A.H p) 15 0 (A.v.getD p 0)

/-- The certified polynomial of the cell `p`: `2^110·S(w)` in `y`, `w = (C + H·y)/2^S`. -/
def pQ (A : Anch) (p : ℕ) : List ℤ :=
  serQ (A.C p) (A.H p) 0 (A.q.getD p 0)
    (if A.asn then A.pV p else
      serA ((2 ^ A.S : ℕ) + A.C p) (A.H p) 15 ((2 ^ (110 + A.S) : ℕ) / ((2 ^ A.S : ℕ) + A.C p)))

/-- The bounds of the checks, in units of `2^-110`. -/
def E : ℕ := 2 ^ 41
def Eη : ℕ := 2 ^ 30

/-- The geometry of the cell `p`: it starts where the one before ends. -/
def geoOK (A : Anch) (p : ℕ) : Bool :=
  decide (0 < A.H0 p) && decide (A.H0 p ≤ A.C0 p) &&
  decide (if p = 0 then A.C0 0 = A.H0 0 else
    A.C0 (p - 1) + A.H0 (p - 1) + A.H0 p = A.C0 p ∧ 3 * A.H0 p ≤ A.C0 p)

/-- The check of the cell `p`, with the bounds `e` of the equation and `η` of the ends. -/
def okE (A : Anch) (e η p : ℕ) : Bool :=
  A.geoOK p && force (A.pQ p) fun Q =>
    (if A.asn then force (A.pV p) fun V => asinOK 110 A.S (A.C p) (A.H p) Q V (2 ^ 36) e
      else atanOK 110 A.S (A.C p) (A.H p) Q e) &&
    edgeOK Q (-1024) 1025 (A.e.getD p 0) η && edgeOK Q 1024 1025 (A.e.getD (p + 1) 0) η

/-- The check of the cell `p`. -/
def ok (A : Anch) (p : ℕ) : Bool := A.okE E Eη p

/-- The number of cells. -/
def N (A : Anch) : ℕ := A.nb * 2 ^ A.b

/-- `x²` in the cell `p`, widened. -/
def In (A : Anch) (p : ℕ) (w : ℝ) : Prop := |w - A.C p / 2 ^ A.S| ≤ A.H p / 2 ^ A.S

/-- The certified polynomial at `w`. -/
noncomputable def Qv (A : Anch) (p : ℕ) (w : ℝ) : ℝ :=
  ev (A.pQ p) ((w - A.C p / 2 ^ A.S) / (A.H p / 2 ^ A.S))

/-- **The certified polynomials are close to `S`**, from the bounds of the checks. -/
theorem close_of {A : Anch} {e η : ℕ} (h : ∀ p < A.N, A.okE e η p = true) (hN : A.N ≤ 256) {p : ℕ}
    (hp : p < A.N) {x : ℝ} (hx : 0 ≤ x) (hW : A.In p (x ^ 2)) :
    |x * (A.Qv p (x ^ 2) / 2 ^ 110) - F A.asn x| ≤
      (3 * (if A.asn then (e : ℝ) + 2 ^ 41 else 2 * e : ℝ) + 1024 * η) / 2 ^ 110 * x := by
  have hS : (0 : ℝ) < 2 ^ A.S := by positivity
  have hS0 : (0 : ℝ) < 2 ^ A.s0 := by positivity
  have hSS : (2 : ℝ) ^ A.S = 2 ^ A.s0 * 1024 := by unfold S; rw [pow_add]; norm_num
  have hgeo : ∀ p < A.N, 0 < A.H0 p ∧ A.H0 p ≤ A.C0 p ∧ (if p = 0 then A.C0 0 = A.H0 0 else
      A.C0 (p - 1) + A.H0 (p - 1) + A.H0 p = A.C0 p ∧ 3 * A.H0 p ≤ A.C0 p) := by
    intro p hp
    have := h p hp
    simp only [okE, geoOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩
  have hedge : ∀ p < A.N, edgeOK (A.pQ p) (-1024) 1025 (A.e.getD p 0) η = true ∧
      edgeOK (A.pQ p) 1024 1025 (A.e.getD (p + 1) 0) η = true := by
    intro p hp
    have := h p hp
    simp only [okE, force_eq, Bool.and_eq_true] at this
    exact ⟨this.2.1.2, this.2.2⟩
  have hH : ∀ p < A.N, (0 : ℝ) < A.H p := fun p hp => by
    unfold H; have := (hgeo p hp).1; exact_mod_cast (by omega : 0 < 1025 * A.H0 p)
  have hres : ∀ p < A.N, (A.asn = true → (A.C p : ℝ) / 2 ^ A.S + A.H p / 2 ^ A.S < 1) ∧
      ∀ y : ℝ, |y| ≤ 1 → |ev (A.pQ p) y + 2 * ((A.C p : ℝ) / 2 ^ A.S + A.H p / 2 ^ A.S * y) /
        (A.H p / 2 ^ A.S) * ev (deriv (A.pQ p)) y -
          2 ^ 110 * G A.asn (A.C p / 2 ^ A.S + A.H p / 2 ^ A.S * y)| ≤
            (if A.asn then (e : ℝ) + 2 ^ 41 else 2 * e : ℝ) := by
    intro p hp
    have := h p hp
    simp only [okE, force_eq, Bool.and_eq_true] at this
    have := this.2.1.1
    cases ha : A.asn with
    | false =>
      rw [ha] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨-, k⟩ := atanOK_spec this
      exact ⟨fun e => absurd e (by simp), fun y hy => (k y hy).trans (by simp)⟩
    | true =>
      rw [ha] at this
      simp only [↓reduceIte] at this
      obtain ⟨-, k1, k⟩ := asinOK_spec this
      exact ⟨fun _ => k1, fun y hy => (k y hy).trans (by norm_num)⟩
  -- the ends of the cells
  let bd : ℕ → ℝ := fun p => if p = 0 then 0 else ((A.C0 (p - 1) + A.H0 (p - 1) : ℕ) : ℝ) / 2 ^ A.s0
  have hbd1 : ∀ p, bd (p + 1) = ((A.C0 p : ℝ) + A.H0 p) / 2 ^ A.s0 := fun p => by
    simp only [bd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; rfl
  have hbd0 : ∀ p < A.N, bd p = ((A.C0 p : ℝ) - A.H0 p) / 2 ^ A.s0 := by
    intro p hp
    obtain ⟨-, -, g⟩ := hgeo p hp
    by_cases h0 : p = 0
    · subst h0
      simp only [↓reduceIte] at g
      simp only [bd, ↓reduceIte, g, sub_self, zero_div]
    · rw [ite_eq_right h0] at g
      simp only [bd, h0, ↓reduceIte]
      have : ((A.C0 (p - 1) + A.H0 (p - 1) : ℕ) : ℝ) + A.H0 p = A.C0 p := by exact_mod_cast g.1
      rw [← this]; ring
  have hCr : ∀ p, (A.C p : ℝ) = 1024 * A.C0 p := fun p => by unfold C; push_cast; norm_num
  have hHr : ∀ p, (A.H p : ℝ) = 1025 * A.H0 p := fun p => by unfold H; push_cast; norm_num
  have hyl : ∀ p < A.N, (bd p - A.C p / 2 ^ A.S) / (A.H p / 2 ^ A.S) = ((-1024 : ℤ) : ℝ) / (1025 : ℤ) := by
    intro p hp
    have h0 : (0 : ℝ) < A.H0 p := by exact_mod_cast (hgeo p hp).1
    rw [hbd0 p hp, hCr, hHr, hSS]; push_cast; field_simp; ring
  have hyu : ∀ p < A.N, (bd (p + 1) - A.C p / 2 ^ A.S) / (A.H p / 2 ^ A.S) =
      ((1024 : ℤ) : ℝ) / (1025 : ℤ) := by
    intro p hp
    have h0 : (0 : ℝ) < A.H0 p := by exact_mod_cast (hgeo p hp).1
    rw [hbd1, hCr, hHr, hSS]; push_cast; field_simp; ring
  have hin : ∀ p < A.N, ∀ w : ℝ, |(w - A.C p / 2 ^ A.S) / (A.H p / 2 ^ A.S)| ≤ 1 → A.In p w := by
    intro p hp w hw
    rw [abs_div, abs_of_pos (div_pos (hH p hp) hS), div_le_one (div_pos (hH p hp) hS)] at hw
    exact hw
  have key := chain (f := fun x => 2 ^ 110 * F A.asn x) (Q := A.Qv) (W := A.In) (b := bd)
    (e := fun p => (A.e.getD p 0 : ℤ)) (N := A.N)
    (ε := if A.asn then (e : ℝ) + 2 ^ 41 else 2 * e) (η := (η : ℝ))
    (by simp [F_zero]) (by split_ifs <;> positivity) (by positivity) (by simp [bd])
    (fun p hp => by
      rw [hbd0 p hp, hbd1]
      have h0 : (0 : ℝ) < A.H0 p := by exact_mod_cast (hgeo p hp).1
      exact div_le_div_of_nonneg_right (by linarith only [h0]) hS0.le)
    (fun p hp => hin p hp _ (by rw [hyl p hp]; norm_num [abs_le]))
    (fun p hp => hin p hp _ (by rw [hyu p hp]; norm_num [abs_le]))
    (fun p hp w hw hWw => by
      rw [hbd0 p hp]
      obtain ⟨-, -, g⟩ := hgeo p hp
      by_cases h0 : p = 0
      · subst h0
        simp only [↓reduceIte] at g
        rw [g, sub_self, zero_div]; linarith only [hw]
      · rw [ite_eq_right h0] at g
        have g2 : 3 * (A.H0 p : ℝ) ≤ A.C0 p := by exact_mod_cast g.2
        have g3 : (0 : ℝ) ≤ A.H0 p := Nat.cast_nonneg _
        have g4 := (abs_le.1 hWw).1
        rw [hCr, hHr, hSS] at g4
        have g5 : (1024 * (A.C0 p : ℝ) - 1025 * A.H0 p) / (2 ^ A.s0 * 1024) ≤ w := by
          rw [sub_div]; linarith only [g4]
        rw [div_le_iff₀ (by positivity)] at g5
        rw [div_le_iff₀ hS0]
        linarith only [g5, g2, g3])
    (fun p hp x0 x hx0 hx m0 m1 =>
      step (div_pos (hH p hp) hS) (hres p hp).2 (hres p hp).1 hx0 hx m0 m1)
    (fun p hp => by
      have := edgeOK_spec (by norm_num) (hedge p hp).1
      unfold Qv; rw [hyl p hp]; exact this)
    (fun p hp => by
      have := edgeOK_spec (by norm_num) (hedge p hp).2
      unfold Qv; rw [hyu p hp]; exact this)
    hp hx hW
  have hp' : (p : ℝ) ≤ 256 := by exact_mod_cast (by omega : p ≤ 256)
  have e' : x * (A.Qv p (x ^ 2) / 2 ^ 110) - F A.asn x =
      (x * A.Qv p (x ^ 2) - 2 ^ 110 * F A.asn x) / 2 ^ 110 := by field_simp
  rw [e', abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 110), div_le_iff₀ (by positivity)]
  refine key.trans ?_
  generalize (if A.asn then (e : ℝ) + 2 ^ 41 else 2 * e : ℝ) = B
  rw [show (3 * B + 1024 * (η : ℝ)) / 2 ^ 110 * x * 2 ^ 110 = (3 * B + 1024 * η) * x by field_simp]
  have := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) η)
  exact mul_le_mul_of_nonneg_right (by linarith only [this]) hx

/-- **The certified polynomials are close to `S`.** -/
theorem close {A : Anch} (h : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {p : ℕ} (hp : p < A.N)
    {x : ℝ} (hx : 0 ≤ x) (hW : A.In p (x ^ 2)) :
    |x * (A.Qv p (x ^ 2) / 2 ^ 110) - F A.asn x| ≤ 1 / 2 ^ 65 * x :=
  (close_of h hN hp hx hW).trans (mul_le_mul_of_nonneg_right
    (by unfold E Eη; push_cast; split_ifs <;> norm_num) hx)

end Anch

end Mathri.Atan.Geo
