/-
Polynomials against the inverse of `erf`, from its differential equation.

`y = erf⁻¹ t` solves `(2/√π)·y'·e^(-y²) = 1`. For a polynomial `p` put
`W = A·p'·e^(κ·v + B - p²)`: `W' = W·D/p'` with the polynomial `D = p'' + κ·p' - 2·p·p'²`
(`odeD`), so that a small `D` keeps `W` near its value at one point (`weight_near`). No bound of the
inverse itself is needed.

* `center_ode`: `κ = 0`, `W(0) ≈ 1`: `erf (p t) - t` has the derivative `W - 1`, so `p t` is close to
  `erf⁻¹ t`, relatively.
* `tail_ode`: with `s = κ·(C + v)` and `u = e^(-s)`, `erfc (p v) - u` has the derivative
  `κ·u·(1 - W)`. From the right end of the cell the error decreases with `u`, so that `p v` is
  close to `erfc⁻¹ u` however wide the cell is in `s`;
* `lin_ode`: the same for a polynomial of `u` itself, `u = c - v`: `κ = 0`, and `erfc (q v) - (c - v)`
  has the derivative `1 - W`.
-/
module

public import Mathri.Real.ListPoly
public import Mathri.Special.Erfinv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.Real FloatLib.Numerics

/-- The derivative of a polynomial: `(c + x·q)' = q + x·q'`. -/
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pder cs)

theorem hasDerivAt_pv (x : ℝ) : ∀ p : List ℚ, HasDerivAt (pv p) (pv (pder p) x) x
  | [] => hasDerivAt_const x (0 : ℝ)
  | c :: cs => by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_pv x cs)).const_add (c : ℝ)
    have e : pv (pder (c :: cs)) x = 1 * pv cs x + id x * pv (pder cs) x := by
      simp only [pder, pv_padd, pv_cons, id]; push_cast; ring
    rw [e]; exact h

/-- `D = p'' + κ·p' - 2·p·p'²`. -/
def odeD (p : List ℚ) (κ : ℚ) : List ℚ :=
  let d := pder p
  padd (pder d) (padd (psmul κ d) (psmul (-2) (pmul p (pmul d d))))

theorem pv_odeD (p : List ℚ) (κ : ℚ) (x : ℝ) : pv (odeD p κ) x =
    pv (pder (pder p)) x + (κ * pv (pder p) x - 2 * pv p x * pv (pder p) x ^ 2) := by
  simp only [odeD, pv_padd, pv_psmul, pv_pmul]; push_cast; ring

/-! ## Monotone functions from their derivative on an interval -/

private theorem mono_aux {f f' : ℝ → ℝ} {a b : ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    f x ≤ f y := by
  have hm : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun z _ => (h z).continuousAt.continuousWithinAt)
      (fun z _ => (h z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    rw [(h z).deriv]; exact hn z (interior_subset hz)
  exact hm ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

/-! ## The weight -/

/-- `W = A·p'·e^(κ·v + B - p²)`. -/
noncomputable def weight (p : List ℚ) (κ : ℚ) (A B v : ℝ) : ℝ :=
  A * pv (pder p) v * Real.exp (κ * v + B - pv p v ^ 2)

private theorem hasDerivAt_weight (p : List ℚ) (κ : ℚ) (A B v : ℝ) :
    HasDerivAt (weight p κ A B)
      (A * Real.exp (κ * v + B - pv p v ^ 2) * pv (odeD p κ) v) v := by
  have h0 := hasDerivAt_pv v p
  have h1 := hasDerivAt_pv v (pder p)
  have he := ((((hasDerivAt_id v).const_mul (κ : ℝ)).add_const B).sub (h0.pow 2)).exp
  have h := (h1.const_mul A).mul he
  refine h.congr_deriv ?_
  rw [pv_odeD]
  simp only [id, Pi.sub_apply, Pi.pow_apply]
  push_cast
  ring

private theorem exp_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; linarith)
  have := (abs_le.1 h).2
  nlinarith only [this, h0, h1]

/-- **The weight stays near its value at one point `y`** where `|D| ≤ δ`, `m ≤ p'` on `[-r, r]`:
within `b + 5·L` of `1` when it is within `b ≤ 1/2` of it at `y`, `2·r·δ/m ≤ L ≤ 1/4`. -/
theorem weight_near {p : List ℚ} {κ : ℚ} {A B r δ m b L : ℝ} (hA : 0 < A) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hD : ∀ v, |v| ≤ r → |pv (odeD p κ) v| ≤ δ)
    (hd : ∀ v, |v| ≤ r → m ≤ pv (pder p) v) {y : ℝ} (hy : |y| ≤ r)
    (hb : |weight p κ A B y - 1| ≤ b) (hb1 : b ≤ 1 / 2) (hL : 2 * r * (δ / m) ≤ L)
    (hL1 : L ≤ 1 / 4) {v : ℝ} (hv : |v| ≤ r) : |weight p κ A B v - 1| ≤ b + 5 * L := by
  set W := weight p κ A B with hW
  set l := δ / m with hl
  have hl0 : 0 ≤ l := div_nonneg hδ hm.le
  have hIcc : ∀ x ∈ Set.Icc (-r) r, |x| ≤ r := fun x hx => abs_le.2 hx
  have key : ∀ x, |x| ≤ r → |A * Real.exp (κ * x + B - pv p x ^ 2) * pv (odeD p κ) x| ≤ l * W x := by
    intro x hx
    have hdx := hd x hx
    have he : 0 < A * Real.exp (κ * x + B - pv p x ^ 2) := mul_pos hA (Real.exp_pos _)
    rw [abs_mul, abs_of_pos he]
    have h1 : δ ≤ l * pv (pder p) x := by
      calc δ = l * m := by rw [hl]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdx hl0
    calc _ ≤ A * Real.exp (κ * x + B - pv p x ^ 2) * (l * pv (pder p) x) :=
          mul_le_mul_of_nonneg_left ((hD x hx).trans h1) he.le
      _ = l * W x := by rw [hW]; unfold weight; ring
  have hWpos : ∀ x, |x| ≤ r → 0 < W x := fun x hx =>
    mul_pos (mul_pos hA (hm.trans_le (hd x hx))) (Real.exp_pos _)
  -- `W·e^(l·x)` increases, `-W·e^(-l·x)` too
  have up : ∀ x z, -r ≤ x → x ≤ z → z ≤ r → W x * Real.exp (l * x) ≤ W z * Real.exp (l * z) := by
    intro x z hx hxz hz
    refine mono_aux (f := fun x => W x * Real.exp (l * x)) (a := -r) (b := r) (fun x =>
      (hasDerivAt_weight p κ A B x).mul ((hasDerivAt_id x).const_mul l).exp) (fun x hx => ?_)
      hx hxz hz
    have k := (abs_le.1 (key x (hIcc x hx))).1
    have he := Real.exp_pos (l * x)
    simp only [id, mul_one]
    have : 0 ≤ Real.exp (l * x) * (A * Real.exp (κ * x + B - pv p x ^ 2) * pv (odeD p κ) x + l * W x) :=
      mul_nonneg he.le (by linarith only [k])
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring
  have dn : ∀ x z, -r ≤ x → x ≤ z → z ≤ r → W z * Real.exp (-(l * z)) ≤ W x * Real.exp (-(l * x)) := by
    intro x z hx hxz hz
    have := mono_aux (f := fun x => -(W x * Real.exp (-(l * x)))) (a := -r) (b := r) (fun x =>
      ((hasDerivAt_weight p κ A B x).mul (((hasDerivAt_id x).const_mul l).neg).exp).neg)
      (fun x hx => by
        have k := (abs_le.1 (key x (hIcc x hx))).2
        have he := Real.exp_pos (-(l * x))
        simp only [id, mul_one, Pi.neg_apply]
        have : 0 ≤ Real.exp (-(l * x)) * (l * W x -
            A * Real.exp (κ * x + B - pv p x ^ 2) * pv (odeD p κ) x) :=
          mul_nonneg he.le (by linarith only [k])
        calc (0 : ℝ) ≤ _ := this
          _ = _ := by ring) hx hxz hz
    linarith only [this]
  -- the two values within a factor `e^L`
  have two : ∀ x z, |x| ≤ r → |z| ≤ r → W x ≤ W z * Real.exp L := by
    intro x z hx hz
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    rcases le_total x z with h | h
    · have h1 := up x z hx1 h hz2
      have e : W x = W x * Real.exp (l * x) * Real.exp (-(l * x)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [e]
      calc _ ≤ W z * Real.exp (l * z) * Real.exp (-(l * x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = W z * Real.exp (l * (z - x)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hWpos z hz).le
          have : l * (z - x) ≤ l * (2 * r) := mul_le_mul_of_nonneg_left (by linarith only [hx1, hz2]) hl0
          linarith only [this, hL]
    · have h1 := dn z x hz1 h hx2
      have e : W x = W x * Real.exp (-(l * x)) * Real.exp (l * x) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [e]
      calc _ ≤ W z * Real.exp (-(l * z)) * Real.exp (l * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = W z * Real.exp (l * (x - z)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hWpos z hz).le
          have : l * (x - z) ≤ l * (2 * r) := mul_le_mul_of_nonneg_left (by linarith only [hx2, hz1]) hl0
          linarith only [this, hL]
  have hr0 : 0 ≤ r := (abs_nonneg v).trans hv
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hE := exp_near hL0 (by linarith only [hL1])
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have h1 : W v ≤ W y * (1 + 2 * L) :=
    (two v y hv hy).trans (mul_le_mul_of_nonneg_left hE (hWpos y hy).le)
  have h2 : W y ≤ W v * (1 + 2 * L) :=
    (two y v hy hv).trans (mul_le_mul_of_nonneg_left hE (hWpos v hv).le)
  have hWy : W y ≤ 3 / 2 := by linarith only [b2, hb1]
  have hWv : W v ≤ 9 / 4 := by
    have := mul_le_mul hWy (by linarith only [hL1] : 1 + 2 * L ≤ 3 / 2) (by linarith only [hL0])
      (by norm_num)
    linarith only [this, h1]
  have p1 := mul_le_mul_of_nonneg_right hWv hL0
  have p2 := mul_le_mul_of_nonneg_right hWy hL0
  rw [abs_le]
  constructor
  · linarith only [h2, b1, p1, hL0]
  · linarith only [h1, b2, p2, hL0]

/-! ## Near zero -/

/-- **`p` against `erf⁻¹` near zero.** -/
theorem center_ode {p : List ℚ} {r w : ℝ} (hp0 : pv p 0 = 0) (hr : r ≤ 1 / 2) (hw : w ≤ 1 / 50)
    (hW : ∀ v, |v| ≤ r → |weight p 0 (2 / √Real.pi) 0 v - 1| ≤ w) {t : ℝ} (ht : |t| ≤ r) :
    |pv p t - erfInv t| ≤ 7 * w * |t| := by
  have hE : ∀ x, HasDerivAt (fun x => erf (pv p x) - x) (weight p 0 (2 / √Real.pi) 0 x - 1) x := by
    intro x
    have h := ((hasDerivAt_erf (pv p x)).comp x (hasDerivAt_pv x p)).sub (hasDerivAt_id x)
    refine h.congr_deriv ?_
    unfold weight
    rw [show ((0 : ℚ) : ℝ) * x + 0 - pv p x ^ 2 = -pv p x ^ 2 by push_cast; ring]
    ring
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hW t ht)
  have hb := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := w)
    (fun x _ => (hE x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hW x (abs_le.2 hx))
    (x := 0) (y := t) ⟨by linarith only [(abs_nonneg t).trans ht], (abs_nonneg t).trans ht⟩ (abs_le.1 ht)
  simp only [hp0, erf_zero, sub_zero, Real.norm_eq_abs] at hb
  have ht1 : |t| ≤ 1 / 2 := ht.trans hr
  have he : |erf (pv p t)| ≤ 51 / 100 := by
    have h1 := abs_sub_abs_le_abs_sub (erf (pv p t)) t
    have h2 : w * |t| ≤ 1 / 50 * (1 / 2) := mul_le_mul hw ht1 (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hb, ht1]
  have h := abs_erfInv_sub_erfInv_le (u := erf (pv p t)) (v := t) (by linarith only [he])
    (by linarith only [ht1])
  rw [erfInv_erf] at h
  have hM : max |erf (pv p t)| |t| ≤ 51 / 100 := max_le he (by linarith only [ht1])
  refine h.trans ?_
  have h3 : 3 / (1 - max |erf (pv p t)| |t|) ≤ 7 := by
    rw [div_le_iff₀ (by linarith only [hM])]; linarith only [hM]
  calc _ ≤ 7 * (w * |t|) := mul_le_mul h3 hb (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ## The tail -/

/-- Back through `erf⁻¹`: a `y` whose `erfc` is relatively close to `U`. -/
theorem erfcInv_near {y U η : ℝ} (hUv : 0 < U) (hU1 : U ≤ 7 / 10) (hη0 : 0 ≤ η) (haw : η ≤ 1 / 4)
    (hF : |erfc y - U| ≤ η * U) : |y - erfcInv U| ≤ 4 * η := by
  obtain ⟨f1, f2⟩ := abs_le.1 hF
  have hηU : η * U ≤ 1 / 4 * U := mul_le_mul_of_nonneg_right haw hUv.le
  have hec : erfc y = 1 - erf y := rfl
  have g1 : |erf y| ≤ 1 - (1 - η) * U := by
    rw [abs_le]; constructor <;> nlinarith only [f1, f2, hec, hηU, hU1, hUv]
  have g2 : |1 - U| ≤ 1 - (1 - η) * U := by
    rw [abs_le]; constructor <;> nlinarith only [hU1, hUv, mul_nonneg hη0 hUv.le]
  have hpos : 0 < (1 - η) * U := mul_pos (by linarith only [haw]) hUv
  have h := abs_erfInv_sub_erfInv_le (u := erf y) (v := 1 - U) (by linarith only [g1, hpos])
    (by linarith only [g2, hpos])
  rw [erfInv_erf] at h
  have hM := max_le g1 g2
  refine h.trans ?_
  have e3 : |erf y - (1 - U)| = |erfc y - U| := by
    rw [hec, ← abs_neg]; congr 1; ring
  rw [e3]
  have h3 : 3 / (1 - max |erf y| |1 - U|) ≤ 3 / ((1 - η) * U) :=
    div_le_div_of_nonneg_left (by norm_num) hpos (by linarith only [hM])
  calc _ ≤ 3 / ((1 - η) * U) * (η * U) :=
        mul_le_mul h3 hF (abs_nonneg _) (by positivity)
    _ = 3 * η / (1 - η) := by field_simp
    _ ≤ 4 * η := by
      rw [div_le_iff₀ (by linarith only [haw])]; nlinarith only [hη0, haw]

/-- **`q` against `erfc⁻¹ (c - v)`** on `|v| ≤ r`, `r` at most a third of `c`. -/
theorem lin_ode {q : List ℚ} {r c a w : ℝ} (hc : 0 < c - r) (hrc : 2 * r ≤ c - r)
    (h7 : c + r ≤ 7 / 10) (hW : ∀ v, |v| ≤ r → |weight q 0 (2 / √Real.pi) 0 v - 1| ≤ w)
    (ha : |erfc (pv q r) - (c - r)| ≤ a * (c - r)) (haw : a + w ≤ 1 / 4)
    {v : ℝ} (hv : |v| ≤ r) : |pv q v - erfcInv (c - v)| ≤ 4 * (a + w) := by
  have hr0 : 0 ≤ r := (abs_nonneg v).trans hv
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hW v hv)
  have ha0 : 0 ≤ a := by
    have := (abs_nonneg _).trans ha; by_contra h
    linarith only [this, mul_neg_of_neg_of_pos (not_le.1 h) hc]
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have dF : ∀ x, HasDerivAt (fun x => erfc (pv q x) - (c - x)) (1 - weight q 0 (2 / √Real.pi) 0 x) x := by
    intro x
    have h := (((hasDerivAt_erf (pv q x)).comp x (hasDerivAt_pv x q)).const_sub 1).sub
      ((hasDerivAt_id x).const_sub c)
    refine h.congr_deriv ?_
    unfold weight
    rw [show ((0 : ℚ) : ℝ) * x + 0 - pv q x ^ 2 = -pv q x ^ 2 by push_cast; ring]
    ring
  have hb := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := w)
    (fun x _ => (dF x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hW x (abs_le.2 hx))
    (x := r) (y := v) ⟨by linarith only [hr0], le_rfl⟩ (abs_le.1 hv)
  simp only [Real.norm_eq_abs] at hb
  have hU : c - r ≤ c - v := by linarith only [hv2]
  refine erfcInv_near (hc.trans_le hU) (by linarith only [hv1, h7]) (add_nonneg ha0 hw0) haw ?_
  have h1 : w * |v - r| ≤ w * (c - v) := by
    refine mul_le_mul_of_nonneg_left ?_ hw0
    rw [abs_of_nonpos (by linarith only [hv2])]; linarith only [hv1, hrc, hU]
  have h2 := mul_le_mul_of_nonneg_left hU ha0
  have h3 := abs_add_le (erfc (pv q v) - (c - v) - (erfc (pv q r) - (c - r))) (erfc (pv q r) - (c - r))
  rw [sub_add_cancel] at h3
  linarith only [hb, ha, h1, h2, h3]

/-- **`p` against `erfc⁻¹ (e^(-κ·(C + v)))`** on `|v| ≤ r`. -/
theorem tail_ode {p : List ℚ} {κ : ℚ} {C r a w : ℝ} (hκ : 0 < κ) (hC : 1 / 2 ≤ κ * (C - r))
    (hW : ∀ v, |v| ≤ r → |weight p κ (2 / √Real.pi / κ) (κ * C) v - 1| ≤ w)
    (ha : |erfc (pv p r) * Real.exp (κ * (C + r)) - 1| ≤ a) (haw : a + w ≤ 1 / 4)
    {v : ℝ} (hv : |v| ≤ r) :
    |pv p v - erfcInv (Real.exp (-(κ * (C + v))))| ≤ 4 * (a + w) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hr0 : 0 ≤ r := (abs_nonneg v).trans hv
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hW v hv)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  set U : ℝ → ℝ := fun v => Real.exp (-(κ * (C + v))) with hU
  have hUp : ∀ x, 0 < U x := fun x => Real.exp_pos _
  have dU : ∀ x, HasDerivAt U (-(κ * U x)) x := by
    intro x
    have h := ((((hasDerivAt_id x).const_add C).const_mul (κ : ℝ)).neg).exp
    refine h.congr_deriv ?_
    simp only [hU, id, Pi.neg_apply]; ring
  have dF : ∀ x, HasDerivAt (fun x => erfc (pv p x) - U x)
      (κ * U x * (1 - weight p κ (2 / √Real.pi / κ) (κ * C) x)) x := by
    intro x
    have h := (((hasDerivAt_erf (pv p x)).comp x (hasDerivAt_pv x p)).const_sub 1).sub (dU x)
    refine h.congr_deriv ?_
    have e : U x * Real.exp (κ * x + κ * C - pv p x ^ 2) = Real.exp (-pv p x ^ 2) := by
      simp only [hU]; rw [← Real.exp_add]; congr 1; ring
    unfold weight
    calc _ = κ * U x - 2 / √Real.pi * pv (pder p) x * Real.exp (-pv p x ^ 2) := by ring
      _ = _ := by
        rw [← e]
        have : (κ : ℝ) * (2 / √Real.pi / κ) = 2 / √Real.pi := by field_simp
        linear_combination (pv (pder p) x * U x * Real.exp (κ * x + κ * C - pv p x ^ 2)) * this
  have hIcc : ∀ x ∈ Set.Icc (-r) r, |x| ≤ r := fun x hx => abs_le.2 hx
  have m1 := mono_aux (f := fun x => (erfc (pv p x) - U x) - w * U x) (a := -r) (b := r)
    (fun x => (dF x).sub ((dU x).const_mul w)) (fun x hx => by
      have k := (abs_le.1 (hW x (hIcc x hx))).2
      have := mul_nonneg (mul_pos hκ' (hUp x)).le (by linarith only [k] :
        0 ≤ 1 - weight p κ (2 / √Real.pi / κ) (κ * C) x + w)
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring) hv1 hv2 le_rfl
  have m2 := mono_aux (f := fun x => -((erfc (pv p x) - U x) + w * U x)) (a := -r) (b := r)
    (fun x => ((dF x).add ((dU x).const_mul w)).neg) (fun x hx => by
      have k := (abs_le.1 (hW x (hIcc x hx))).1
      have := mul_nonneg (mul_pos hκ' (hUp x)).le (by linarith only [k] :
        0 ≤ weight p κ (2 / √Real.pi / κ) (κ * C) x - 1 + w)
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring) hv1 hv2 le_rfl
  -- the right end
  have hend : |erfc (pv p r) - U r| ≤ a * U r := by
    have e : erfc (pv p r) - U r = (erfc (pv p r) * Real.exp (κ * (C + r)) - 1) * U r := by
      have : Real.exp (κ * (C + r)) * U r = 1 := by
        simp only [hU]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (-erfc (pv p r)) * this
    rw [e, abs_mul, abs_of_pos (hUp r)]
    exact mul_le_mul_of_nonneg_right ha (hUp r).le
  have hUr : U r ≤ U v := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left hv2 hκ'.le; linarith only [this])
  obtain ⟨e1, e2⟩ := abs_le.1 hend
  have hF : |erfc (pv p v) - U v| ≤ (a + w) * U v := by
    have h1 := mul_le_mul_of_nonneg_left hUr ha0
    have h2 := mul_nonneg hw0 (hUp r).le
    rw [abs_le]; constructor <;> nlinarith only [m1, m2, e1, e2, h1, h2]
  have hU1 : U v ≤ 7 / 10 := by
    have h1 : U v ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_left hv1 hκ'.le; linarith only [this, hC])
    have h2 : Real.exp (-(1 / 2)) ≤ 7 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact h1.trans h2
  exact erfcInv_near (hUp v) hU1 (add_nonneg ha0 hw0) haw hF

end Mathri.Special.Erfinv
