/-
Polynomials against Lambert's `W`, as checks on rationals that a generated certificate decides.

For a polynomial `p > 0` and `S = log p + σ·p + A` (`σ = ±1`), whose zero is the branch sought,
`S' = D/(p·M)` with the polynomial `D = p'·(1 + σ·p)·M + N·p` where `A' = N/M`: `S` stays near its
value at `0`, which an enclosure of `exp` gives (`WCell`). On `|v| ≤ r`:

* `kind = 0`, `s = κ·(C + v)`: `A = -σ·(s + o)`: for `σ = 1`, `p ≈ W₀(e^(s + o))`; for `σ = -1`,
  `p ≈ -W₋₁(-e^(-s-o))`;
* `kind = 1`, `t = κ·(C + v)`, `σ = -1`: `A = 1 - log(1 - t²/2)`: `p ≈ -W(-(1 - t²/2)/e)`, on either
  branch;
* `QCell`: near zero, `q ≈ W₀(x)/x = e^(-W₀(x))`, from `S = log q + x·q`.
-/
module

public import Mathri.Special.Erfinv.Check
public import Mathri.Special.Lambertw0.Real

@[expose] public section

namespace Mathri.Special.Lambertw0

open Mathri.Real Mathri.Special.Erfinv FloatLib.Numerics

/-- A function with a small derivative on `[-r, r]`. -/
theorem near_zero {S S' : ℝ → ℝ} {r L v : ℝ} (hS : ∀ x, |x| ≤ r → HasDerivAt S (S' x) x)
    (hL : ∀ x, |x| ≤ r → |S' x| ≤ L) (hv : |v| ≤ r) : |S v - S 0| ≤ L * |v| := by
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) (f := S) (f' := S')
    (fun x hx => (hS x (abs_le.2 hx)).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hL x (abs_le.2 hx))
    (x := 0) (y := v) ⟨by linarith only [(abs_nonneg v).trans hv], (abs_nonneg v).trans hv⟩ (abs_le.1 hv)
  simpa only [Real.norm_eq_abs, sub_zero] using h

theorem abs_log_le {z b : ℝ} (hb : b ≤ 1 / 2) (h : |z - 1| ≤ b) : |Real.log z| ≤ 2 * b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hz : 0 < z := by linarith only [h1, hb]
  have a := Real.log_le_sub_one_of_pos hz
  have c := Real.log_le_sub_one_of_pos (inv_pos.2 hz)
  rw [Real.log_inv] at c
  have d : z⁻¹ ≤ 1 + 2 * b := by
    rw [inv_le_iff_one_le_mul₀ hz]; nlinarith only [h1, hb, (abs_nonneg _).trans h]
  rw [abs_le]; constructor <;> linarith only [a, c, d, h2, (abs_nonneg _).trans h]

/-- `D = p'·(1 + σ·p)·M + N·p`. -/
def dPoly (σ : ℚ) (p N M : List ℚ) : List ℚ :=
  padd (pmul (pmul (pder p) M) (padd [1] (psmul σ p))) (pmul N p)

/-- A cell. -/
structure WCell where
  kind : ℕ
  σ : ℚ
  κ : ℚ
  C : ℚ
  o : ℚ
  r : ℚ
  P : List ℚ
  n : ℕ
  k : ℕ
  b : ℚ
  L : ℚ

namespace WCell

def N (e : WCell) : List ℚ := if e.kind = 0 then [-e.σ * e.κ] else [e.κ ^ 2 * e.C, e.κ ^ 2]
def M (e : WCell) : List ℚ :=
  if e.kind = 0 then [1] else [1 - e.κ ^ 2 * e.C ^ 2 / 2, -(e.κ ^ 2 * e.C), -(e.κ ^ 2 / 2)]

/-- The exponent at the center, `σ·p + A` without the logarithm of `M`. -/
def z (e : WCell) : ℚ :=
  if e.kind = 0 then e.σ * (e.P.headD 0 - (e.κ * e.C + e.o)) else 1 - e.P.headD 0

def ez (e : WCell) : ℚ × ℚ := enclMidK e.k (Enclosure.expGrid e.z e.n)

/-- `A`. -/
noncomputable def A (e : WCell) (v : ℝ) : ℝ :=
  if e.kind = 0 then -e.σ * (e.κ * (e.C + v) + e.o) else 1 - Real.log (1 - (e.κ * (e.C + v)) ^ 2 / 2)

/-- The bound of `S`. -/
def E (e : WCell) : ℚ := 2 * e.b + e.L * e.r

def ok (e : WCell) : Bool :=
  let x := e.P.headD 0 / e.M.headD 0
  decide (e.kind = 0 ∨ e.σ = -1) && decide (0 ≤ e.r) && decide (0 < plow e.P e.r) &&
  decide (0 < plow e.M e.r) && decide (0 < e.M.headD 0) &&
  decide (pabs (dPoly e.σ e.P e.N e.M) e.r ≤ e.L * (plow e.P e.r * plow e.M e.r)) &&
  decide (e.b ≤ 1 / 2) && decide ((e.z = 0 ∧ x = 1 ∧ 0 ≤ e.b) ∨ |x * e.ez.1 - 1| + |x| * e.ez.2 ≤ e.b)

end WCell

private theorem pv_zero (p : List ℚ) : pv p 0 = p.headD 0 := by cases p <;> simp

/-- **A checked cell**: `S` is small. -/
theorem WCell.spec {e : WCell} (h : e.ok = true) {v : ℝ} (hv : |v| ≤ e.r) :
    (plow e.P e.r : ℝ) ≤ pv e.P v ∧ 0 < pv e.P v ∧
      |Real.log (pv e.P v) + e.σ * pv e.P v + e.A v| ≤ 2 * e.b + e.L * |v| := by
  simp only [WCell.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hr⟩, hp⟩, hM⟩, hM0⟩, hD⟩, hb⟩, ha⟩ := h
  have hp' : (0 : ℝ) < plow e.P e.r := by exact_mod_cast hp
  have hM' : (0 : ℝ) < plow e.M e.r := by exact_mod_cast hM
  have hr' : (0 : ℝ) ≤ e.r := by exact_mod_cast hr
  have hD' : (pabs (dPoly e.σ e.P e.N e.M) e.r : ℝ) ≤ e.L * (plow e.P e.r * plow e.M e.r) := by
    exact_mod_cast hD
  have hpv : ∀ x : ℝ, |x| ≤ e.r → 0 < pv e.P x := fun x hx => hp'.trans_le (plow_le hx _)
  have hMv : ∀ x : ℝ, |x| ≤ e.r → 0 < pv e.M x := fun x hx => hM'.trans_le (plow_le hx _)
  have hMe : e.kind ≠ 0 → ∀ x : ℝ, pv e.M x = 1 - (e.κ * (e.C + x)) ^ 2 / 2 := by
    intro k x; simp only [WCell.M, k, ite_false, pv_cons, pv_nil]; push_cast; ring
  have hA : ∀ x : ℝ, |x| ≤ e.r → HasDerivAt e.A (pv e.N x / pv e.M x) x := by
    intro x hx
    by_cases k : e.kind = 0
    · have h1 := (((hasDerivAt_id x).const_add (e.C : ℝ)).const_mul (e.κ : ℝ)).add_const (e.o : ℝ)
      have h2 := h1.const_mul (-(e.σ : ℝ))
      have hf : e.A = fun v => -(e.σ : ℝ) * (e.κ * (e.C + id v) + e.o) := by
        funext v; simp only [WCell.A, k, ite_true, id]
      rw [hf]
      refine h2.congr_deriv ?_
      simp only [WCell.N, WCell.M, k, ite_true, pv_cons, pv_nil]; push_cast; ring
    · have hpos := hMv x hx
      rw [hMe k] at hpos
      have h1 := ((((hasDerivAt_id x).const_add (e.C : ℝ)).const_mul (e.κ : ℝ)).pow 2).div_const 2
      have h2 := (((h1.const_sub 1).log (by simpa using hpos.ne')).const_sub 1)
      have hf : e.A = fun v => 1 - Real.log (1 - (e.κ * (e.C + id v)) ^ 2 / 2) := by
        funext v; simp only [WCell.A, k, ite_false, id]
      rw [hf]
      refine h2.congr_deriv ?_
      rw [hMe k]
      simp only [WCell.N, k, ite_false, pv_cons, pv_nil, id, Pi.pow_apply]
      have hne : (1 : ℝ) - (e.κ * (e.C + x)) ^ 2 / 2 ≠ 0 := hpos.ne'
      push_cast
      rw [← neg_div, neg_div, ← neg_div, div_left_inj₀ hne]
      ring
  set S : ℝ → ℝ := fun v => Real.log (pv e.P v) + e.σ * pv e.P v + e.A v with hS
  have hSd : ∀ x : ℝ, |x| ≤ e.r →
      HasDerivAt S (pv (dPoly e.σ e.P e.N e.M) x / (pv e.P x * pv e.M x)) x := by
    intro x hx
    have a := hpv x hx
    have b := hMv x hx
    have d := hasDerivAt_pv x e.P
    refine (((d.log a.ne').add (d.const_mul (e.σ : ℝ))).add (hA x hx)).congr_deriv ?_
    simp only [dPoly, pv_padd, pv_pmul, pv_psmul, pv_cons, pv_nil]
    push_cast
    field_simp
    ring
  have hL : ∀ x : ℝ, |x| ≤ e.r →
      |pv (dPoly e.σ e.P e.N e.M) x / (pv e.P x * pv e.M x)| ≤ e.L := by
    intro x hx
    have a := plow_le hx e.P
    have b := plow_le hx e.M
    have hq : (0 : ℝ) < plow e.P e.r * plow e.M e.r := mul_pos hp' hM'
    have c := mul_le_mul a b hM'.le (hpv x hx).le
    have hL0 : (0 : ℝ) ≤ e.L := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg hq
      have h0 : (0 : ℝ) ≤ pabs (dPoly e.σ e.P e.N e.M) e.r := by exact_mod_cast pabs_nonneg hr _
      linarith only [this, h0, hD']
    rw [abs_div, abs_of_pos (mul_pos (hpv x hx) (hMv x hx)), div_le_iff₀ (mul_pos (hpv x hx) (hMv x hx))]
    exact (abs_pv_le hx _).trans (hD'.trans (mul_le_mul_of_nonneg_left c hL0))
  have hn := near_zero hSd hL hv
  -- the anchor
  have hP0 : (0 : ℝ) < e.P.headD 0 := by
    have := hpv 0 (by rw [abs_zero]; exact hr'); rwa [pv_zero] at this
  have hM0' : (0 : ℝ) < e.M.headD 0 := by exact_mod_cast hM0
  have hE : |Real.exp (e.z : ℝ) - e.ez.1| ≤ e.ez.2 :=
    abs_sub_enclMidK e.k ((Enclosure.converges_expGrid e.z).contains e.n)
  have h0 : S 0 = Real.log ((e.P.headD 0 : ℝ) / e.M.headD 0 * Real.exp (e.z : ℝ)) := by
    rw [Real.log_mul (div_pos hP0 hM0').ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hP0.ne' hM0'.ne']
    simp only [hS, pv_zero]
    rcases hk with k | k
    · simp only [WCell.A, WCell.z, WCell.M, k, ite_true, List.headD_cons, Rat.cast_one, Real.log_one]
      push_cast; ring
    · by_cases k0 : e.kind = 0
      · simp only [WCell.A, WCell.z, WCell.M, k0, ite_true, List.headD_cons, Rat.cast_one, Real.log_one]
        push_cast; ring
      · simp only [WCell.A, WCell.z, WCell.M, k0, ite_false, List.headD_cons, k]
        push_cast
        rw [show (1 : ℝ) - (e.κ * (e.C + 0)) ^ 2 / 2 = 1 - e.κ ^ 2 * e.C ^ 2 / 2 by ring]
        ring
  have hanchor : |S 0| ≤ 2 * e.b := by
    rw [h0]
    rcases ha with ⟨z0, x1, b0⟩ | ha
    · have x1' : (e.P.headD 0 : ℝ) / e.M.headD 0 = 1 := by exact_mod_cast x1
      have b0' : (0 : ℝ) ≤ e.b := by exact_mod_cast b0
      rw [x1', z0, Rat.cast_zero, Real.exp_zero, mul_one, Real.log_one, abs_zero]
      linarith only [b0']
    refine abs_log_le (by have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this; exact this) ?_
    set x : ℝ := (e.P.headD 0 : ℝ) / e.M.headD 0
    have e1 : x * Real.exp (e.z : ℝ) - 1 = (x * e.ez.1 - 1) + x * (Real.exp (e.z : ℝ) - e.ez.1) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul x]
    have h2 := mul_le_mul_of_nonneg_left hE (abs_nonneg x)
    have h3 := (Rat.cast_le (K := ℝ)).2 ha
    push_cast at h3
    linarith only [h2, h3]
  refine ⟨plow_le hv _, hpv v hv, ?_⟩
  have h4 := abs_sub_abs_le_abs_sub (S v) (S 0)
  change |S v| ≤ _
  linarith only [h4, hn, hanchor]

/-! ## Near zero -/

/-- The checks of `q` on `|x| ≤ r`, with the bound `L` of the derivative of `log q + x·q`. -/
def qOK (q : List ℚ) (r L : ℚ) : Bool :=
  decide (0 ≤ r) && decide (q.headD 0 = 1) && decide (0 < plow q r) &&
  decide (pabs (padd (pmul (pder q) (padd [1] (0 :: q))) (pmul q q)) r ≤ L * plow q r)

theorem qOK_spec {q : List ℚ} {r L : ℚ} (h : qOK q r L = true) {x : ℝ} (hx : |x| ≤ r) :
    0 < pv q x ∧ |Real.log (pv q x) + x * pv q x| ≤ L * |x| := by
  simp only [qOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, h1⟩, hp⟩, hD⟩ := h
  have hp' : (0 : ℝ) < plow q r := by exact_mod_cast hp
  have hD' : (pabs (padd (pmul (pder q) (padd [1] (0 :: q))) (pmul q q)) r : ℝ) ≤ L * plow q r := by
    exact_mod_cast hD
  have hpv : ∀ x : ℝ, |x| ≤ r → 0 < pv q x := fun x hx => hp'.trans_le (plow_le hx _)
  have hL0 : (0 : ℝ) ≤ L := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hp'
    have h0 : (0 : ℝ) ≤ pabs (padd (pmul (pder q) (padd [1] (0 :: q))) (pmul q q)) r := by
      exact_mod_cast pabs_nonneg hr _
    linarith only [this, h0, hD']
  have hn := near_zero (S := fun x => Real.log (pv q x) + id x * pv q x)
    (S' := fun x => pv (padd (pmul (pder q) (padd [1] (0 :: q))) (pmul q q)) x / pv q x) (r := r) (L := L)
    (fun x hx => by
      have a := hpv x hx
      have d := hasDerivAt_pv x q
      refine ((d.log a.ne').add ((hasDerivAt_id x).mul d)).congr_deriv ?_
      simp only [pv_padd, pv_pmul, pv_cons, pv_nil, id]
      push_cast
      field_simp
      ring)
    (fun x hx => by
      rw [abs_div, abs_of_pos (hpv x hx), div_le_iff₀ (hpv x hx)]
      exact (abs_pv_le hx _).trans (hD'.trans (mul_le_mul_of_nonneg_left (plow_le hx _) hL0))) hx
  simp only [id, pv_zero, h1, Rat.cast_one, Real.log_one, zero_mul, add_zero, sub_zero] at hn
  exact ⟨hpv x hx, hn⟩

end Mathri.Special.Lambertw0
