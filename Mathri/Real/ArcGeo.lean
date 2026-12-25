/-
`arctan` and `arcsin` as `x·S(x²)`: polynomials against `S` on cells of `w = x²`, by computation.

`S(w)` satisfies `S + 2w·S' = g(w)`, `g(w) = 1/(1 + w)` for `arctan` and `1/√(1 - w)` for `arcsin`
(the derivative of the function at `x`). A polynomial `Q` in `y`, `w = c + h·y`, that satisfies this
up to `ε` on a cell makes `x·Q(x²)` follow the function within `ε·|x - x₀|` between two points of the
cell (`step`). The cells start at `w = 0`, where both sides are 0, and neighbours agree at their
common end up to a small `η`: so every polynomial is close to `S` on its cell (`chain`), and no
value of the function has to be enclosed.

The checks (`atanOK`, `asinOK`, `edgeOK`) are integer arithmetic on polynomials in units of `2^-K`
(`Mathri.Poly`); `serQ`, `serV` compute the Taylor polynomials that pass them from the values at the
centre, by the recurrences of the differential equation.
-/
module

public import Mathri.Real.PolyBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathri.Real.ArcCell

@[expose] public section

namespace Mathri.ArcGeo

open Mathri.Poly Real

/-- The function. -/
noncomputable def F (asn : Bool) : ℝ → ℝ := if asn then arcsin else arctan

/-- Its derivative at `x`, as a function of `w = x²`. -/
noncomputable def G (asn : Bool) (w : ℝ) : ℝ := if asn then 1 / √(1 - w) else 1 / (1 + w)

theorem F_zero (asn : Bool) : F asn 0 = 0 := by cases asn <;> simp [F]

theorem hasDerivAt_F {asn : Bool} {x : ℝ} (h : asn = true → x ^ 2 < 1) :
    HasDerivAt (F asn) (G asn (x ^ 2)) x := by
  cases asn with
  | false => simpa [F, G] using hasDerivAt_arctan x
  | true =>
    have h1 : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 (h rfl)
    obtain ⟨a, b⟩ := abs_lt.1 h1
    simpa [F, G] using hasDerivAt_arcsin (by linarith only [a]) (by linarith only [b])

/-! ## One cell -/

/-- `Q` at `w = c + h·y`. -/
noncomputable def at_ (Q : List ℤ) (c h w : ℝ) : ℝ := ev Q ((w - c) / h)

/-- **Within a cell** `x·Q(x²)` follows the function. -/
theorem step {asn : Bool} {Q : List ℤ} {k c h ε : ℝ} (hh : 0 < h)
    (hr : ∀ y, |y| ≤ 1 → |ev Q y + 2 * (c + h * y) / h * ev (deriv Q) y - k * G asn (c + h * y)| ≤ ε)
    (ha : asn = true → c + h < 1) {x0 x : ℝ} (h0 : 0 ≤ x0) (hx : 0 ≤ x)
    (m0 : |x0 ^ 2 - c| ≤ h) (m1 : |x ^ 2 - c| ≤ h) :
    |(x * at_ Q c h (x ^ 2) - k * F asn x) - (x0 * at_ Q c h (x0 ^ 2) - k * F asn x0)| ≤
      ε * |x - x0| := by
  have hmem : ∀ z ∈ Set.uIcc x0 x, |z ^ 2 - c| ≤ h := by
    intro z hz
    obtain ⟨a0, a1⟩ := abs_le.1 m0
    obtain ⟨b0, b1⟩ := abs_le.1 m1
    rw [abs_le]
    rcases Set.mem_uIcc.1 hz with ⟨z1, z2⟩ | ⟨z1, z2⟩
    · have c1 := pow_le_pow_left₀ h0 z1 2
      have c2 := pow_le_pow_left₀ (h0.trans z1) z2 2
      constructor <;> linarith only [a0, b1, c1, c2]
    · have c1 := pow_le_pow_left₀ hx z1 2
      have c2 := pow_le_pow_left₀ (hx.trans z1) z2 2
      constructor <;> linarith only [a1, b0, c1, c2]
  have hy : ∀ z, |z ^ 2 - c| ≤ h → |(z ^ 2 - c) / h| ≤ 1 := fun z hz => by
    rw [abs_div, abs_of_pos hh]; exact (div_le_one hh).2 hz
  have hd : ∀ z ∈ Set.uIcc x0 x, HasDerivAt (fun z => z * at_ Q c h (z ^ 2) - k * F asn z)
      (1 * at_ Q c h (z ^ 2) + z * (ev (deriv Q) ((z ^ 2 - c) / h) * (2 * z / h)) -
        k * G asn (z ^ 2)) z := by
    intro z hz
    have hz' := hmem z hz
    have i : HasDerivAt (fun z : ℝ => (z ^ 2 - c) / h) (2 * z / h) z := by
      simpa using ((hasDerivAt_pow 2 z).sub_const c).div_const h
    have q : HasDerivAt (fun z : ℝ => at_ Q c h (z ^ 2))
        (ev (deriv Q) ((z ^ 2 - c) / h) * (2 * z / h)) z :=
      (hasDerivAt_ev Q ((z ^ 2 - c) / h)).comp z i
    exact ((hasDerivAt_id z).mul q).sub ((hasDerivAt_F fun e => by
      have := (abs_le.1 hz').2; linarith only [this, ha e]).const_mul k)
  have hb := (convex_uIcc x0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
    (fun z hz => (hd z hz).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]
      have r := hr _ (hy z (hmem z hz))
      rw [show c + h * ((z ^ 2 - c) / h) = z ^ 2 by field_simp; ring] at r
      refine le_trans (le_of_eq (congrArg _ ?_)) r
      unfold at_; ring) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hb

/-! ## The chain of cells -/

/-- **Every polynomial is close to `S`** on its cell: `b p` are the ends the cells share, `W p` the
cells, which may be wider. -/
theorem chain {f : ℝ → ℝ} (hf : f 0 = 0) {Q : ℕ → ℝ → ℝ} {W : ℕ → ℝ → Prop} {b e : ℕ → ℝ} {N : ℕ}
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (b0 : b 0 = 0) (hb : ∀ p < N, b p ≤ b (p + 1))
    (w0 : ∀ p < N, W p (b p)) (w1 : ∀ p < N, W p (b (p + 1)))
    (hw : ∀ p < N, ∀ w, 0 ≤ w → W p w → b p ≤ 4 * w)
    (hs : ∀ p < N, ∀ x0 x, 0 ≤ x0 → 0 ≤ x → W p (x0 ^ 2) → W p (x ^ 2) →
      |(x * Q p (x ^ 2) - f x) - (x0 * Q p (x0 ^ 2) - f x0)| ≤ ε * |x - x0|)
    (e0 : ∀ p < N, |Q p (b p) - e p| ≤ η) (e1 : ∀ p < N, |Q p (b (p + 1)) - e (p + 1)| ≤ η)
    {p : ℕ} (hp : p < N) {x : ℝ} (hx : 0 ≤ x) (hW : W p (x ^ 2)) :
    |x * Q p (x ^ 2) - f x| ≤ (3 * ε + 4 * p * η) * x := by
  have hbn : ∀ p, p ≤ N → 0 ≤ b p := by
    intro p
    induction p with
    | zero => intro _; rw [b0]
    | succ p ih => intro h; exact (ih (by omega)).trans (hb p (by omega))
  have key : ∀ p < N, |√(b p) * Q p (b p) - f √(b p)| ≤ (ε + 2 * p * η) * √(b p) := by
    intro p
    induction p with
    | zero => intro _; rw [b0]; simp [hf]
    | succ p ih =>
      intro h
      have hp : p < N := by omega
      have s0 := Real.sq_sqrt (hbn p hp.le)
      have s1 := Real.sq_sqrt (hbn (p + 1) h.le)
      have hm : √(b p) ≤ √(b (p + 1)) := Real.sqrt_le_sqrt (hb p hp)
      have k1 := hs p hp _ _ (Real.sqrt_nonneg (b p)) (Real.sqrt_nonneg (b (p + 1)))
        (by rw [s0]; exact w0 p hp) (by rw [s1]; exact w1 p hp)
      rw [s0, s1, abs_of_nonneg (sub_nonneg.2 hm)] at k1
      have k2 := ih hp
      have k3 : |Q (p + 1) (b (p + 1)) - Q p (b (p + 1))| ≤ 2 * η := by
        have := abs_sub_le (Q (p + 1) (b (p + 1))) (e (p + 1)) (Q p (b (p + 1)))
        rw [abs_sub_comm (e (p + 1))] at this
        linarith only [this, e0 _ h, e1 p hp]
      have k4 : |√(b (p + 1)) * (Q (p + 1) (b (p + 1)) - Q p (b (p + 1)))| ≤
          √(b (p + 1)) * (2 * η) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left k3 (Real.sqrt_nonneg _)
      have k5 : (ε + 2 * p * η) * √(b p) ≤ ε * √(b p) + 2 * p * η * √(b (p + 1)) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (p : ℝ) * η)
        linarith only [this]
      obtain ⟨a1, a2⟩ := abs_le.1 k1
      obtain ⟨a3, a4⟩ := abs_le.1 k2
      obtain ⟨a5, a6⟩ := abs_le.1 k4
      push_cast
      rw [abs_le]
      constructor <;> linarith only [a1, a2, a3, a4, a5, a6, k5]
  have s0 := Real.sq_sqrt (hbn p hp.le)
  have k1 := hs p hp _ x (Real.sqrt_nonneg (b p)) hx (by rw [s0]; exact w0 p hp) hW
  rw [s0] at k1
  have k2 := key p hp
  have k3 : √(b p) ≤ 2 * x := by
    refine Real.sqrt_le_iff.2 ⟨by linarith only [hx], ?_⟩
    have := hw p hp _ (sq_nonneg x) hW
    linarith only [this]
  have k4 : |x - √(b p)| ≤ x := by
    rw [abs_le]; constructor <;> linarith only [k3, Real.sqrt_nonneg (b p)]
  have k5 := mul_le_mul_of_nonneg_left k4 hε
  have k6 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ ε + 2 * (p : ℝ) * η)
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨a3, a4⟩ := abs_le.1 k2
  rw [abs_le]
  constructor <;> linarith only [a1, a2, a3, a4, k5, k6]

/-! ## The checks -/

/-- The Taylor polynomial of `S` in `y`, from its value `q` and the coefficients of `2^K·g`:
`2C·(k + 1)·q_(k+1) = H·(g_k - (2k + 1)·q_k)`. -/
def serQ (C H : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | _, q, [] => [q]
  | k, q, g :: gs =>
    q :: forceZ (H * (g - (2 * k + 1 : ℕ) * q) / (2 * C * (k + 1 : ℕ))) fun r => serQ C H (k + 1) r gs

/-- `g/(1 + w)`-like: the coefficients of `2^K/(1 + w)`, `D = 2^S + C`. -/
def serA (D H : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, g => g :: forceZ (-(g * H) / D) fun r => serA D H n r

/-- The coefficients of `2^K/√(1 - w)`, `D = 2^S - C`. -/
def serV (D H : ℤ) : ℕ → ℕ → ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, k, g => g :: forceZ (g * H * (2 * k + 1 : ℕ) / (D * (2 * k + 2 : ℕ))) fun r =>
      serV D H n (k + 1) r

/-- `H·Q + 2(C + H·y)·Q'`. -/
def lhs (C H : ℤ) (Q : List ℤ) : List ℤ := add (smul H Q) (mulLin (2 * C) (2 * H) (deriv Q))

/-- The equation of `arctan` up to `2·E·2^-K`; the cell may start a little below 0. -/
def atanOK (K S : ℕ) (C H : ℤ) (Q : List ℤ) (E : ℕ) : Bool :=
  force (lhs C H Q) fun L => decide ((l1 (add (mulLin ((2 ^ S : ℕ) + C) H L)
    [-(H * (2 ^ (K + S) : ℕ))]) : ℤ) ≤ E * H * ((2 ^ S : ℕ) + (C - H))) &&
    decide (2 * (H - C) ≤ (2 ^ S : ℕ)) && decide (0 < H)

/-- The equation of `arcsin` up to `E·2^-K`, `V ≈ 2^K/√(1 - w)`. -/
def asinOK (K S : ℕ) (C H : ℤ) (Q V : List ℤ) (E1 E : ℕ) : Bool :=
  decide ((l1 (add (mulLin ((2 ^ S : ℕ) - C) (-H) (mul V V)) [-(2 ^ (2 * K + S) : ℕ)])) ≤
      E1 * 2 ^ (K + S)) && posOK V &&
    decide ((l1 (add (lhs C H Q) (smul (-H) V)) : ℤ) ≤ E * H) && decide (0 < H) &&
    decide (((2 ^ S : ℕ) : ℤ) ≤ 512 * ((2 ^ S : ℕ) - C - H))

/-- `b^n·Q(a/b)`, `n` the length of `Q`, with `b^n`. -/
def evh (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | q :: l => match evh a b l with
    | (v, p) => forceZ (b * p) fun bp => forceZ (q * bp + a * v) fun v => (v, bp)

/-- `Q(a/b)` is within `E` of `e`. -/
def edgeOK (Q : List ℤ) (a b e : ℤ) (E : ℕ) : Bool :=
  match evh a b Q with
  | (v, p) => decide (|v - e * p| ≤ E * p)

theorem evh_spec {a b : ℤ} (hb : 0 < b) : ∀ Q : List ℤ,
    0 < (evh a b Q).2 ∧ ((evh a b Q).1 : ℝ) = (evh a b Q).2 * ev Q (a / b)
  | [] => by simp [evh, ev]
  | q :: l => by
    obtain ⟨h1, h2⟩ := evh_spec hb l
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [evh, forceZ_eq, ev]
    refine ⟨mul_pos hb h1, ?_⟩
    push_cast; rw [h2]; field_simp

theorem edgeOK_spec {Q : List ℤ} {a b e : ℤ} {E : ℕ} (hb : 0 < b) (h : edgeOK Q a b e E = true) :
    |ev Q (a / b) - e| ≤ E := by
  obtain ⟨h1, h2⟩ := evh_spec (a := a) hb Q
  have h3 : |(evh a b Q).1 - e * (evh a b Q).2| ≤ E * (evh a b Q).2 := of_decide_eq_true h
  have h4 : |((evh a b Q).1 : ℝ) - e * (evh a b Q).2| ≤ E * (evh a b Q).2 := by exact_mod_cast h3
  have h5 : (0 : ℝ) < (evh a b Q).2 := by exact_mod_cast h1
  rw [h2, show ((evh a b Q).2 : ℝ) * ev Q (a / b) - e * (evh a b Q).2 =
    (ev Q (a / b) - e) * (evh a b Q).2 by ring, abs_mul, abs_of_pos h5] at h4
  exact le_of_mul_le_mul_right h4 h5

private theorem ev_lhs (C H : ℤ) (Q : List ℤ) (y : ℝ) :
    ev (lhs C H Q) y = H * ev Q y + 2 * (C + H * y) * ev (deriv Q) y := by
  unfold lhs; rw [ev_add, ev_smul, ev_mulLin]; push_cast; ring

/-- **The check of `arctan`'s equation.** -/
theorem atanOK_spec {K S : ℕ} {C H : ℤ} {Q : List ℤ} {E : ℕ} (h : atanOK K S C H Q E = true) :
    0 < H ∧ ∀ y : ℝ, |y| ≤ 1 →
      |ev Q y + 2 * ((C : ℝ) / 2 ^ S + H / 2 ^ S * y) / (H / 2 ^ S) * ev (deriv Q) y -
        2 ^ K * G false (C / 2 ^ S + H / 2 ^ S * y)| ≤ 2 * E := by
  simp only [atanOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hC⟩, hH⟩ := h
  refine ⟨hH, fun y hy => ?_⟩
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hC' : 2 * ((H : ℝ) - C) ≤ 2 ^ S := by exact_mod_cast hC
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have r := ev_le_l1 (add (mulLin ((2 ^ S : ℕ) + C) H (lhs C H Q)) [-(H * (2 ^ (K + S) : ℕ))]) hy
  have r' := r.trans (by exact_mod_cast h1 : _ ≤ (E * H * (2 ^ S + (C - H)) : ℝ))
  rw [ev_add, ev_mulLin, ev_lhs] at r'
  simp only [ev, mul_zero, add_zero] at r'
  push_cast at r'
  have hy1 := mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hH'.le
  have hw : -(2 ^ S / 2) ≤ C + H * y := by linarith only [hy1, hC']
  have hp : (0 : ℝ) < 2 ^ S + C + H * y := by linarith only [hS, hw]
  have e1 : (2 ^ S + C + H * y) * (H * ev Q y + 2 * (C + H * y) * ev (deriv Q) y) +
      -(H * 2 ^ (K + S)) = (ev Q y + 2 * ((C : ℝ) / 2 ^ S + H / 2 ^ S * y) / (H / 2 ^ S) *
        ev (deriv Q) y - 2 ^ K * G false (C / 2 ^ S + H / 2 ^ S * y)) * ((2 ^ S + C + H * y) * H) := by
    have hd : (1 + (C / 2 ^ S + H / 2 ^ S * y) : ℝ) = (2 ^ S + C + H * y) / 2 ^ S := by
      field_simp; ring
    simp only [G, Bool.false_eq_true, ↓reduceIte]
    rw [hd, pow_add]; field_simp; ring
  rw [e1, abs_mul, abs_of_pos (mul_pos hp hH')] at r'
  refine le_of_mul_le_mul_right (r'.trans ?_) (mul_pos hp hH')
  have : (E : ℝ) * H * (2 ^ S + (C - H)) ≤ E * H * (2 * (2 ^ S + C + H * y)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hy1, hp]) (by positivity)
  linarith only [this]

/-- **The check of `arcsin`'s equation.** -/
theorem asinOK_spec {K S : ℕ} {C H : ℤ} {Q V : List ℤ} {E1 E : ℕ}
    (h : asinOK K S C H Q V E1 E = true) :
    0 < H ∧ (C : ℝ) / 2 ^ S + H / 2 ^ S < 1 ∧ ∀ y : ℝ, |y| ≤ 1 →
      |ev Q y + 2 * ((C : ℝ) / 2 ^ S + H / 2 ^ S * y) / (H / 2 ^ S) * ev (deriv Q) y -
        2 ^ K * G true (C / 2 ^ S + H / 2 ^ S * y)| ≤ E + 32 * E1 := by
  simp only [asinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hV⟩, h2⟩, hH⟩, h5⟩ := h
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have h5' : (2 ^ S : ℝ) ≤ 512 * (2 ^ S - C - H) := by exact_mod_cast h5
  refine ⟨hH, ?_, fun y hy => ?_⟩
  · rw [← add_div, div_lt_one hS]; linarith only [h5', hS]
  have hHy := mul_le_mul_of_nonneg_left (abs_le.1 hy).2 hH'.le
  set b : ℝ := 1 - (C / 2 ^ S + H / 2 ^ S * y) with hbd
  have hbS : b * 2 ^ S = 2 ^ S - C - H * y := by rw [hbd]; field_simp; ring
  have hb1 : 1 / 512 ≤ b := by
    refine le_of_mul_le_mul_right ?_ hS
    rw [hbS]; linarith only [h5', hHy]
  have hb0 : 0 < b := by linarith only [hb1]
  -- `V` is close to `2^K/√b`
  have r := (ev_le_l1 (add (mulLin ((2 ^ S : ℕ) - C) (-H) (mul V V)) [-(2 ^ (2 * K + S) : ℕ)]) hy).trans
    (by exact_mod_cast h1 : _ ≤ (E1 * 2 ^ (K + S) : ℝ))
  rw [ev_add, ev_mulLin, ev_mul] at r
  simp only [ev, mul_zero, add_zero] at r
  push_cast at r
  have hV0 := posOK_spec hV hy
  have c := ArcCell.invSqrt_close hb0 (div_nonneg hV0 hK.le) (ε := E1 / 2 ^ K) (by
    have e1 : (2 ^ S - C + -H * y : ℝ) * (ev V y * ev V y) + -2 ^ (2 * K + S) =
        ((ev V y / 2 ^ K) ^ 2 * b - 1) * (2 ^ K * 2 ^ K * 2 ^ S) := by
      rw [show (2 ^ S - C + -H * y : ℝ) = b * 2 ^ S by rw [hbS]; ring, pow_add, two_mul, pow_add]
      field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K * 2 ^ K * 2 ^ S), pow_add] at r
    rw [le_div_iff₀ hK]
    refine le_of_mul_le_mul_right ?_ (mul_pos hK hS)
    linarith only [r])
  have hsb : 1 / 32 ≤ √b := Real.le_sqrt_of_sq_le (by linarith only [hb1])
  have hsb0 : 0 < √b := by linarith only [hsb]
  have c' : |ev V y - 2 ^ K * (1 / √b)| ≤ 32 * E1 := by
    have e2 : ev V y - 2 ^ K * (1 / √b) = 2 ^ K * (ev V y / 2 ^ K - 1 / √b) := by field_simp
    rw [e2, abs_mul, abs_of_pos hK]
    refine (mul_le_mul_of_nonneg_left c hK.le).trans ?_
    rw [show (2 : ℝ) ^ K * (E1 / 2 ^ K / √b) = E1 / √b by field_simp, div_le_iff₀ hsb0]
    have := mul_le_mul_of_nonneg_left hsb (by positivity : (0 : ℝ) ≤ 32 * E1)
    linarith only [this]
  -- the equation
  have q := (ev_le_l1 (add (lhs C H Q) (smul (-H) V)) hy).trans
    (by exact_mod_cast h2 : _ ≤ (E * H : ℝ))
  rw [ev_add, ev_lhs, ev_smul] at q
  push_cast at q
  have q' : |ev Q y + 2 * ((C : ℝ) / 2 ^ S + H / 2 ^ S * y) / (H / 2 ^ S) * ev (deriv Q) y -
      ev V y| ≤ E := by
    refine le_of_mul_le_mul_right ?_ hH'
    rw [← abs_of_pos hH', ← abs_mul, abs_of_pos hH']
    refine le_trans (le_of_eq (congrArg _ ?_)) q
    field_simp; ring
  have hG : G true (C / 2 ^ S + H / 2 ^ S * y) = 1 / √b := by simp only [G, ↓reduceIte]; rw [hbd]
  rw [hG]
  exact (abs_sub_le _ (ev V y) _).trans (add_le_add q' c')

end Mathri.ArcGeo
