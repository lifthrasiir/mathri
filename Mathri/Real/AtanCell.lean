/-
A polynomial against `κ·arctan` on a cell, by computation (`AtanCell.ok`, `AtanCell.ok_spec`).

The cell is `c + h·x`, `|x| ≤ 1`, with `c = C/2^S` and `h = H/2^S`; the polynomials in `x` are
integers in units of `2^-K` (`Mathri.Poly`). `ser` computes a Taylor polynomial of
`arctan(c + h·x)` from the recurrence of `h/(1 + (c + h·x)²)`; the check needs nothing of how it
was found, only that its derivative times `1 + (c + h·x)²` is `h` but for a small remainder, and
its constant coefficient, which FloatLib's enclosure of `arctan c` provides. The difference of the
given polynomial and `κ` times that one is then bounded by `Poly.supLe`.
-/
module

public import Mathri.Real.PolyBound
public import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace Mathri.AtanCell

open Mathri.Poly FloatLib.Numerics Real

/-- The coefficients `b_k` of `2^K·h/(1 + (c + h·x)²)`, from `b_(k-1)` and `b_(k-2)`:
`(1 + c²)·b_k + 2·c·h·b_(k-1) + h²·b_(k-2) = 0`. -/
def dser (S C H : ℤ) : ℕ → ℤ → ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, b1, b2 =>
    forceZ (-(2 * C * H * b1 + H * H * b2) / (S * S + C * C)) fun b => b :: dser S C H n b b1

/-- The coefficients divided by `k`, `k + 1`, …. -/
def integ : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: p => (a / k) :: integ (k + 1) p

/-- A polynomial close to `2^K·arctan(c + h·x)`, its constant coefficient `t0` given; `S` is the
denominator of `c` and `h` here. -/
def ser (K n : ℕ) (S C H t0 : ℤ) : List ℤ :=
  let b0 := (2 ^ K : ℕ) * S * H / (S * S + C * C)
  t0 :: integ 1 (b0 :: dser S C H n b0 0)

/-- An integer close to `2^K·q`. -/
def flr (K : ℕ) (q : ℚ) : ℤ := (2 ^ K : ℕ) * q.num / q.den

/-- What a check depends on, but for the cell and its polynomial. -/
structure Cfg where
  /-- The unit `2^-K`. -/
  K : ℕ
  /-- `c` and `h` are multiples of `2^-S`. -/
  S : ℕ
  /-- The degree of the Taylor polynomial, less two. -/
  n : ℕ
  /-- The degree of the enclosure of `arctan c`. -/
  d : ℕ
  /-- `κ` is within `ek·2^-K` of `k0·2^-K`, and at most 1. -/
  k0 : ℤ
  ek : ℕ

/-- The check: `P` is within `E·2^-K` of `κ·arctan(c + h·x)`; `E1` and `E0` bound the remainder of
the derivative and the error of the constant coefficient, `A` the arctangent. -/
def ok (G : Cfg) (C H : ℤ) (P : List ℤ) (E1 E0 E A : ℕ) : Bool :=
  let U := Enclosure.atan ((C : ℚ) / 2 ^ G.S) G.d
  let t0 := flr G.K U.lo
  force (ser G.K G.n (2 ^ G.S : ℕ) C H t0) fun Q => force P fun P =>
  decide ((t0 - E0 : ℚ) ≤ U.lo * 2 ^ G.K) && decide (U.hi * 2 ^ G.K ≤ t0 + E0) &&
  -- the derivative's remainder, in units of `2^-(K + 2·S)`
  decide (l1 (add (mulLin C H (mulLin C H (deriv Q)))
      (add (smul (4 ^ G.S : ℕ) (deriv Q)) [-(H * (2 ^ (G.K + G.S) : ℕ))])) ≤ E1 * 4 ^ G.S) &&
  decide (l1 Q ≤ A * 2 ^ G.K) &&
  -- the difference, in units of `2^-2K`
  force (add (smul (2 ^ G.K : ℕ) P) (smul (-G.k0) Q)) (supLe · (E * 2 ^ G.K))

/-- **The check bounds the error.** -/
theorem ok_spec {G : Cfg} {C H : ℤ} {P : List ℤ} {E1 E0 E A : ℕ}
    (h : ok G C H P E1 E0 E A = true) {κ : ℝ} (hκ : |κ * 2 ^ G.K - G.k0| ≤ G.ek) (h0 : 0 ≤ κ)
    (h1 : κ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    |ev P x - κ * arctan ((C + H * x) / 2 ^ G.S) * 2 ^ G.K| ≤ E + E1 + E0 + A * G.ek := by
  simp only [ok, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, hA⟩, hP⟩ := h
  set Q := ser G.K G.n (2 ^ G.S : ℕ) C H (flr G.K (Enclosure.atan ((C : ℚ) / 2 ^ G.S) G.d).lo) with hQ
  obtain ⟨c1, c2⟩ := Enclosure.contains_atan ((C : ℚ) / 2 ^ G.S) G.d
  set U := Enclosure.atan ((C : ℚ) / 2 ^ G.S) G.d
  have hK : (0 : ℝ) < 2 ^ G.K := by positivity
  have hS : (0 : ℝ) < 2 ^ G.S := by positivity
  -- the constant coefficient
  have hQ0 : ev Q 0 = flr G.K U.lo := by rw [hQ]; simp [ser, ev]
  have ha' : ((flr G.K U.lo : ℤ) : ℝ) - E0 ≤ U.lo * 2 ^ G.K := by exact_mod_cast ha
  have hb' : (U.hi : ℝ) * 2 ^ G.K ≤ (flr G.K U.lo : ℤ) + E0 := by exact_mod_cast hb
  have hc : |arctan ((C + H * 0) / 2 ^ G.S) * 2 ^ G.K - ev Q 0| ≤ E0 := by
    rw [hQ0, mul_zero, add_zero]
    push_cast at c1 c2
    have d1 := mul_le_mul_of_nonneg_right c1 hK.le
    have d2 := mul_le_mul_of_nonneg_right c2 hK.le
    rw [abs_le]
    constructor <;> linarith only [d1, d2, ha', hb']
  -- the derivative
  have hder : ∀ y : ℝ, |y| ≤ 1 → HasDerivAt (fun y => arctan ((C + H * y) / 2 ^ G.S) * 2 ^ G.K)
      (1 / (1 + ((C + H * y) / 2 ^ G.S) ^ 2) * (H / 2 ^ G.S) * 2 ^ G.K) y := fun y _ => by
    have := ((((hasDerivAt_id y).const_mul (H : ℝ)).const_add (C : ℝ)).div_const (2 ^ G.S)).arctan
    simpa using this.mul_const (2 ^ G.K)
  have hrem : ∀ y : ℝ, |y| ≤ 1 →
      |1 / (1 + ((C + H * y) / 2 ^ G.S) ^ 2) * (H / 2 ^ G.S) * 2 ^ G.K - ev (deriv Q) y| ≤ (E1 : ℝ) := by
    intro y hy
    have r := (ev_le_l1 _ hy).trans (by exact_mod_cast hd : _ ≤ (E1 * 4 ^ G.S : ℝ))
    simp only [ev_add, ev_mulLin, ev_smul, ev, mul_zero, add_zero] at r
    push_cast at r
    set t : ℝ := (C + H * y) / 2 ^ G.S with ht
    have et : (C + H * y : ℝ) = t * 2 ^ G.S := by rw [ht]; field_simp
    have h4 : (4 : ℝ) ^ G.S = 2 ^ G.S * 2 ^ G.S := by rw [← mul_pow]; norm_num
    rw [et, h4, pow_add] at r
    have e : t * 2 ^ G.S * (t * 2 ^ G.S * ev (deriv Q) y) +
        (2 ^ G.S * 2 ^ G.S * ev (deriv Q) y + -(H * (2 ^ G.K * 2 ^ G.S))) =
        ((1 + t ^ 2) * ev (deriv Q) y - H / 2 ^ G.S * 2 ^ G.K) * (2 ^ G.S * 2 ^ G.S) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (mul_pos hS hS)] at r
    have r' := le_of_mul_le_mul_right r (mul_pos hS hS)
    have hp : 0 < 1 + t ^ 2 := by positivity
    have e2 : 1 / (1 + t ^ 2) * (H / 2 ^ G.S) * 2 ^ G.K - ev (deriv Q) y =
        -(((1 + t ^ 2) * ev (deriv Q) y - H / 2 ^ G.S * 2 ^ G.K) / (1 + t ^ 2)) := by
      field_simp; ring
    rw [e2, abs_neg, abs_div, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg t])).trans r'
  have hT := abs_sub_le_of_deriv hder hrem hx
  have hT' := hT.trans (add_le_add_left hc _)
  -- the difference
  have hB := supLe_spec hP hx
  rw [ev_add, ev_smul, ev_smul] at hB
  push_cast at hB
  have hQA := (ev_le_l1 Q hx).trans (by exact_mod_cast hA : _ ≤ (A * 2 ^ G.K : ℝ))
  set F := arctan ((C + H * x) / 2 ^ G.S) * 2 ^ G.K
  set q := ev Q x
  have e : (ev P x - κ * F) * 2 ^ G.K =
      (2 ^ G.K * ev P x + -G.k0 * q) + (G.k0 - κ * 2 ^ G.K) * q + κ * 2 ^ G.K * (q - F) := by ring
  have b1 : |(G.k0 - κ * 2 ^ G.K) * q| ≤ G.ek * (A * 2 ^ G.K) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hκ hQA (abs_nonneg _) (Nat.cast_nonneg _)
  have b2 : |κ * 2 ^ G.K * (q - F)| ≤ 1 * 2 ^ G.K * (E0 + E1) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg h0 hK.le), abs_sub_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hK.le) hT' (abs_nonneg _) (by positivity)
  have hall : |ev P x - κ * F| * 2 ^ G.K ≤ (E + E1 + E0 + A * G.ek) * 2 ^ G.K := by
    rw [← abs_of_pos hK, ← abs_mul, abs_of_pos hK, e]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith only [hB, b1, b2]
  have := le_of_mul_le_mul_right hall hK
  rwa [mul_assoc κ]

end Mathri.AtanCell
