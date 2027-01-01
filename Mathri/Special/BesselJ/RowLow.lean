/-
The rows of `Mathri.Special.BesselJ.Row` below `1/2`, for `x ≥ 1/M`: there Bessel's equation has the large coefficient `1/x`, and the
coefficients of a row grow like powers of `1/c`, so that the window is narrow, `|z| ≤ 2^-t`, and the rounding errors are in units of
`Σ |P_i|·2^(-t·i)` (`lw`). `near_low` is the estimate, `cellL` the check and `cellL_spec` what it proves.
-/
module

public import Mathri.Special.BesselJ.Row
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.BesselJ

open Mathri.Poly Mathri.Special.Ball Set

/-! ## The approximation -/

private theorem grow {f f' : ℝ → ℝ × ℝ} {b δ ε L : ℝ} (hL : 3 ≤ L) (hb : L * b ≤ 3) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t) (h0 : ‖f 0‖ ≤ δ) (h : ∀ t ∈ Icc 0 b, ‖f' t‖ ≤ L * ‖f t‖ + ε) :
    ∀ t ∈ Icc 0 b, ‖f t‖ ≤ 21 * δ + 7 * ε := by
  intro t ht
  have L0 : 0 < L := by linarith only [hL]
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := δ) (K := L) (ε := ε) (a := 0) (b := b)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0
    (fun t ht => h t ⟨ht.1, ht.2.le⟩) t ht
  rw [gronwallBound_of_K_ne_0 L0.ne'] at g
  refine g.trans ?_
  have hm := mul_le_mul_of_nonneg_left ht.2 L0.le
  have e : Real.exp (L * (t - 0)) ≤ 21 := by
    refine (Real.exp_le_exp.2 (by norm_num; linarith only [hm, hb] : L * (t - 0) ≤ ((3 : ℕ) : ℝ) * 1)).trans ?_
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have e0 : 0 ≤ Real.exp (L * (t - 0)) - 1 := by
    have := Real.one_le_exp (mul_nonneg L0.le (by rw [sub_zero]; exact ht.1) : 0 ≤ L * (t - 0)); linarith only [this]
  have e1 := mul_le_mul_of_nonneg_left e hδ
  have e3 : ε / L ≤ ε / 3 := div_le_div_of_nonneg_left hε (by norm_num) hL
  have e2 := mul_le_mul e3 (by linarith only [e] : Real.exp (L * (t - 0)) - 1 ≤ 20) e0 (by positivity)
  linarith only [e1, e2, hε]

/-- `Mathri.Special.BesselJ.near` for `c + z ≥ 1/M`, in a window the narrower the larger `M`. -/
theorem near_low {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {c z₀ z₁ : ℝ} {M : ℝ} (hM : 2 ≤ M) (h0 : (M + 1) * -z₀ ≤ 3) (h0' : z₀ ≤ 0)
    (h1 : (M + 1) * z₁ ≤ 3) (h1' : 0 ≤ z₁) (hc : 1 / M ≤ c + z₀) {p p' p'' : ℝ → ℝ} (hp : ∀ z, HasDerivAt p (p' z) z) (hp' : ∀ z, HasDerivAt p' (p'' z) z)
    {δ ε : ℝ} (hε : 0 ≤ ε) (hr : ∀ z ∈ Icc z₀ z₁, |(c + z) * p'' z + p' z + (c + z) * p z| ≤ ε)
    (d0 : |f₀ c - p 0| ≤ δ) (d1 : |f₁ c + p' 0| ≤ δ) : ∀ z ∈ Icc z₀ z₁,
      |f₀ (c + z) - f₀ c - (p z - p 0)| ≤ |z| * (21 * δ + 7 * (M * ε)) ∧
      |f₁ (c + z) - f₁ c + (p' z - p' 0)| ≤ |z| * ((M + 1) * (21 * δ + 7 * (M * ε)) + M * ε) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans d0
  have M0 : 0 < M := by linarith only [hM]
  have hMε : 0 ≤ M * ε := mul_nonneg M0.le hε
  -- the differences and their derivatives
  let e₀ : ℝ → ℝ := fun z => f₀ (c + z) - p z
  let e₁ : ℝ → ℝ := fun z => f₁ (c + z) + p' z
  let R : ℝ → ℝ := fun z => ((c + z) * p'' z + p' z + (c + z) * p z) / (c + z)
  have pos : ∀ z ∈ Icc z₀ z₁, 1 / M ≤ c + z := fun z hz => by linarith only [hc, hz.1]
  have D0 : ∀ z ∈ Icc z₀ z₁, HasDerivAt e₀ (-e₁ z) z := fun z hz => by
    have hx : 0 < c + z := lt_of_lt_of_le (by positivity) (pos z hz)
    refine (((hs.d0 (c + z) hx).comp_const_add c z).sub (hp z)).congr_deriv ?_
    simp only [e₁]; ring
  have D1 : ∀ z ∈ Icc z₀ z₁, HasDerivAt e₁ (e₀ z - e₁ z / (c + z) + R z) z := fun z hz => by
    have hx : 0 < c + z := lt_of_lt_of_le (by positivity) (pos z hz)
    refine (((hs.d1 (c + z) hx).comp_const_add c z).add (hp' z)).congr_deriv ?_
    simp only [e₀, e₁, R]; field_simp; ring
  have hR : ∀ z ∈ Icc z₀ z₁, |R z| ≤ M * ε := fun z hz => by
    have hx := pos z hz
    have hx0 : 0 < c + z := lt_of_lt_of_le (by positivity) hx
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have := mul_le_mul_of_nonneg_left hx hMε
    rw [show M * ε * (1 / M) = ε by field_simp] at this
    linarith only [this, hr z hz]
  have hE1 : ∀ z ∈ Icc z₀ z₁, |e₀ z - e₁ z / (c + z) + R z| ≤ (M + 1) * max |e₀ z| |e₁ z| + M * ε := fun z hz => by
    have hx := pos z hz
    have hx0 : 0 < c + z := lt_of_lt_of_le (by positivity) hx
    have k : |e₁ z / (c + z)| ≤ M * |e₁ z| := by
      rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
      have := mul_le_mul_of_nonneg_left hx (mul_nonneg M0.le (abs_nonneg (e₁ z)))
      rw [show M * |e₁ z| * (1 / M) = |e₁ z| by field_simp] at this
      exact this
    have k' := mul_le_mul_of_nonneg_left (le_max_right |e₀ z| |e₁ z|) M0.le
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (hR z hz)).trans ?_)
    linarith only [k, k', le_max_left |e₀ z| |e₁ z|]
  have nrm : ∀ a b : ℝ, ‖((a, b) : ℝ × ℝ)‖ = max |a| |b| := fun a b => by rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  have hE : ∀ z ∈ Icc z₀ z₁, ‖((-e₁ z, e₀ z - e₁ z / (c + z) + R z) : ℝ × ℝ)‖ ≤ (M + 1) * ‖((e₀ z, e₁ z) : ℝ × ℝ)‖ + M * ε := fun z hz => by
    rw [nrm, nrm, abs_neg]
    refine max_le ?_ (hE1 z hz)
    have := le_max_right |e₀ z| |e₁ z|
    have p := mul_nonneg M0.le ((abs_nonneg (e₁ z)).trans this)
    linarith only [this, hMε, p]
  have i0 : ‖((e₀ 0, e₁ 0) : ℝ × ℝ)‖ ≤ δ := by
    rw [nrm]; simp only [e₀, e₁, add_zero]; exact max_le d0 d1
  have B : ∀ z ∈ Icc z₀ z₁, ‖((e₀ z, e₁ z) : ℝ × ℝ)‖ ≤ 21 * δ + 7 * (M * ε) := by
    intro z hz
    rcases le_total 0 z with h | h
    · have := grow (f := fun z => (e₀ z, e₁ z)) (f' := fun z => (-e₁ z, e₀ z - e₁ z / (c + z) + R z)) (by linarith only [hM] : 3 ≤ M + 1) h1
        hMε hδ
        (fun t ht => (D0 t ⟨h0'.trans ht.1, ht.2⟩).prodMk (D1 t ⟨h0'.trans ht.1, ht.2⟩)) i0
        (fun t ht => hE t ⟨h0'.trans ht.1, ht.2⟩) z ⟨h, hz.2⟩
      linarith only [this]
    · have m : ∀ t ∈ Icc 0 (-z₀), -t ∈ Icc z₀ z₁ := fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1, h1']⟩
      have := grow (f := fun t => (e₀ (-t), e₁ (-t))) (f' := fun t => (e₁ (-t), -(e₀ (-t) - e₁ (-t) / (c + -t) + R (-t))))
        (by linarith only [hM] : 3 ≤ M + 1) h0 hMε hδ
        (fun t ht => by
          have k0 := (D0 _ (m t ht)).comp t (hasDerivAt_neg t)
          have k1 := (D1 _ (m t ht)).comp t (hasDerivAt_neg t)
          exact (k0.congr_deriv (by ring)).prodMk (k1.congr_deriv (by ring)))
        (by simpa using i0)
        (fun t ht => by
          have := hE _ (m t ht)
          rw [nrm, abs_neg] at this
          rw [nrm, abs_neg]; exact this) (-z) ⟨by linarith only [h], by linarith only [hz.1]⟩
      simp only [neg_neg] at this
      linarith only [this]
  have mv : ∀ (e e' : ℝ → ℝ) (C : ℝ), (∀ z ∈ Icc z₀ z₁, HasDerivAt e (e' z) z) → (∀ z ∈ Icc z₀ z₁, |e' z| ≤ C) →
      ∀ z ∈ Icc z₀ z₁, |e z - e 0| ≤ |z| * C := fun e e' C hd hb z hz => by
    have := (convex_Icc z₀ z₁).norm_image_sub_le_of_norm_hasDerivWithin_le (f := e) (f' := e') (C := C) (x := 0) (y := z)
      (fun z hz => (hd z hz).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) ⟨h0', h1'⟩ hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this; linarith only [this]
  intro z hz
  constructor
  · have := mv e₀ (fun z => -e₁ z) _ D0 (fun z hz => by
      have := B z hz; rw [nrm] at this; rw [abs_neg]; exact (le_max_right _ _).trans this) z hz
    simp only [e₀, add_zero] at this
    rwa [show f₀ (c + z) - f₀ c - (p z - p 0) = f₀ (c + z) - p z - (f₀ c - p 0) by ring]
  · have := mv e₁ (fun z => e₀ z - e₁ z / (c + z) + R z) ((M + 1) * (21 * δ + 7 * (M * ε)) + M * ε) D1 (fun z hz => by
      have h := B z hz; rw [nrm] at h
      have h' := mul_le_mul_of_nonneg_left h (by linarith only [M0] : 0 ≤ M + 1)
      linarith only [hE1 z hz, h']) z hz
    simp only [e₁, add_zero] at this
    rwa [show f₁ (c + z) - f₁ c + (p' z - p' 0) = f₁ (c + z) + p' z - (f₁ c + p' 0) by ring]

/-! ## The check -/

/-- The bound of `near_low` for both functions: `r` the radius of the values at the center, `T` the residual. -/
def bLow (M r T : ℕ) : ℕ := (M + 1) * (21 * r + 7 * (M * T)) + M * T

/-- `near_low`, for `polF`, with a bound of the residual on the window. -/
theorem near_pol_low {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {K : ℕ} (o : Bool) {F₀ F₁ : B} {a j n R s : ℕ} {b w : ℤ} {z₀ z₁ : ℝ}
    {M : ℕ} (hM : 2 ≤ M) (h0 : ((M : ℝ) + 1) * -z₀ ≤ 3) (h0' : z₀ ≤ 0) (h1 : ((M : ℝ) + 1) * z₁ ≤ 3) (h1' : 0 ≤ z₁)
    (hc : 1 / (M : ℝ) ≤ (a : ℝ) / 2 ^ j + z₀)
    (i0 : In K F₀ (f₀ (a / 2 ^ j))) (i1 : In K F₁ (f₁ (a / 2 ^ j)))
    (hR : ∀ t : ℝ, ((b : ℝ) - w) / 2 ^ s ≤ t → t ≤ ((b : ℝ) + w) / 2 ^ s → |ev (resP a j (tayL a j n F₀.m (-F₁.m))) t| ≤ R) (w0 : ((b : ℝ) - w) / 2 ^ s ≤ z₀) (w1 : z₁ ≤ ((b : ℝ) + w) / 2 ^ s)
    {z : ℝ} (hz : z ∈ Icc z₀ z₁) : let q := polF o (tayL a j n F₀.m (-F₁.m))
    |2 ^ K * fnR o f₀ f₁ (a / 2 ^ j + z) - 2 ^ K * fnR o f₀ f₁ (a / 2 ^ j) - z * ev q.tail z| ≤
        |z| * ((bLow M (max F₀.r F₁.r) (R / 2 ^ j + 1) : ℕ) : ℝ) ∧
      |2 ^ K * fnR o f₀ f₁ (a / 2 ^ j) - q.headD 0| ≤ ((max F₀.r F₁.r : ℕ) : ℝ) := by
  intro q
  set p := tayL a j n F₀.m (-F₁.m) with hp
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  set r := max F₀.r F₁.r with hr
  have r0 : (F₀.r : ℝ) ≤ r := by exact_mod_cast le_max_left _ _
  have r1 : (F₁.r : ℝ) ≤ r := by exact_mod_cast le_max_right _ _
  have p0 : ev p 0 = F₀.m := by simp [hp, tayL, ev]
  have p1 : ev (Poly.deriv p) 0 = -F₁.m := by simp [hp, tayL, Poly.deriv, derivFrom, ev]
  have hR' : ((R : ℝ) / 2 ^ j) ≤ ((R / 2 ^ j + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hj]
    have := Nat.lt_div_mul_add (a := R) (b := 2 ^ j) (by positivity)
    have h' : R ≤ (R / 2 ^ j + 1) * 2 ^ j := by rw [Nat.add_mul, one_mul]; exact this.le
    exact_mod_cast h'
  have sc : ∀ {u e : ℝ}, |2 ^ K * u| ≤ e → |u| ≤ e / 2 ^ K := fun {u e} h => by
    rw [abs_mul, abs_of_pos hK] at h; rw [le_div_iff₀ hK, mul_comm]; exact h
  obtain ⟨n0, n1⟩ := near_low hs (M := M) (by exact_mod_cast hM) h0 h0' h1 h1' hc (p := fun z => ev p z / 2 ^ K) (p' := fun z => ev (Poly.deriv p) z / 2 ^ K)
    (p'' := fun z => ev (Poly.deriv (Poly.deriv p)) z / 2 ^ K) (fun z => (hasDerivAt_ev p z).div_const _)
    (fun z => (hasDerivAt_ev _ z).div_const _) (δ := r / 2 ^ K) (ε := ((R / 2 ^ j + 1 : ℕ) : ℝ) / 2 ^ K) (by positivity)
    (fun t ht => sc (by
      have k := hR t (w0.trans ht.1) (ht.2.trans w1)
      rw [ev_resP, abs_mul, abs_of_pos hj, ← le_div_iff₀' hj] at k
      refine le_trans (le_of_eq ?_) (k.trans hR')
      congr 1; field_simp))
    (sc (by
      rw [p0, mul_sub, mul_div_cancel₀ _ hK.ne']; exact (show |2 ^ K * f₀ (a / 2 ^ j) - F₀.m| ≤ _ from i0).trans r0))
    (sc (by
      rw [p1, mul_add, mul_div_cancel₀ _ hK.ne', ← sub_eq_add_neg]
      exact (show |2 ^ K * f₁ (a / 2 ^ j) - F₁.m| ≤ _ from i1).trans r1)) z hz
  have z0 := abs_nonneg z
  have R0 : (0 : ℝ) ≤ ((R / 2 ^ j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have rr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have tl : ∀ q : List ℤ, ev q z - q.headD 0 = z * ev q.tail z := fun q => by cases q <;> simp [ev]
  have hd : ∀ q : List ℤ, ev q 0 = q.headD 0 := fun q => by cases q <;> simp [ev]
  have up : ∀ {u e : ℝ}, |u| ≤ |z| * e → |2 ^ K * u| ≤ |z| * (2 ^ K * e) := fun {u e} h => by
    rw [abs_mul, abs_of_pos hK, mul_left_comm]; exact mul_le_mul_of_nonneg_left h hK.le
  cases o with
  | false =>
    refine ⟨?_, ?_⟩
    · have k := up n0
      rw [show 2 ^ K * (f₀ (a / 2 ^ j + z) - f₀ (a / 2 ^ j) - (ev p z / 2 ^ K - ev p 0 / 2 ^ K)) =
        2 ^ K * f₀ (a / 2 ^ j + z) - 2 ^ K * f₀ (a / 2 ^ j) - (ev p z - ev p 0) by field_simp, hd, tl] at k
      refine (show |2 ^ K * f₀ (a / 2 ^ j + z) - 2 ^ K * f₀ (a / 2 ^ j) - z * ev p.tail z| ≤ _ from k).trans
        (mul_le_mul_of_nonneg_left ?_ z0)
      rw [show 2 ^ K * (21 * (r / 2 ^ K) + 7 * (M * (((R / 2 ^ j + 1 : ℕ) : ℝ) / 2 ^ K))) = 21 * (r : ℝ) + 7 * (M * ((R / 2 ^ j + 1 : ℕ) : ℝ)) by
        field_simp]
      generalize R / 2 ^ j + 1 = T at R0 ⊢
      have t1 : (0 : ℝ) ≤ M * (21 * r + 7 * (M * T)) := by positivity
      have t2 : (0 : ℝ) ≤ M * T := by positivity
      unfold bLow; push_cast; linarith only [t1, t2]
    · have : ((p.headD 0 : ℤ) : ℝ) = F₀.m := by rw [← hd, p0]
      show |2 ^ K * f₀ (a / 2 ^ j) - ((p.headD 0 : ℤ) : ℝ)| ≤ _
      rw [this]; exact (show |2 ^ K * f₀ (a / 2 ^ j) - F₀.m| ≤ _ from i0).trans r0
  | true =>
    have e : ∀ t, ev (smul (-1) (Poly.deriv p)) t = -ev (Poly.deriv p) t := fun t => by rw [ev_smul]; push_cast; ring
    refine ⟨?_, ?_⟩
    · have k := up n1
      rw [show 2 ^ K * (f₁ (a / 2 ^ j + z) - f₁ (a / 2 ^ j) + (ev (Poly.deriv p) z / 2 ^ K - ev (Poly.deriv p) 0 / 2 ^ K)) =
        2 ^ K * f₁ (a / 2 ^ j + z) - 2 ^ K * f₁ (a / 2 ^ j) - (-ev (Poly.deriv p) z - -ev (Poly.deriv p) 0) by field_simp; ring,
        ← e, ← e, hd, tl] at k
      refine (show |2 ^ K * f₁ (a / 2 ^ j + z) - 2 ^ K * f₁ (a / 2 ^ j) - z * ev (smul (-1) (Poly.deriv p)).tail z| ≤ _ from k).trans
        (mul_le_mul_of_nonneg_left (le_of_eq ?_) z0)
      unfold bLow; push_cast; field_simp
    · have : (((smul (-1) (Poly.deriv p)).headD 0 : ℤ) : ℝ) = F₁.m := by rw [← hd, e, p1, neg_neg]
      show |2 ^ K * f₁ (a / 2 ^ j) - (((smul (-1) (Poly.deriv p)).headD 0 : ℤ) : ℝ)| ≤ _
      rw [this]; exact (show |2 ^ K * f₁ (a / 2 ^ j) - F₁.m| ≤ _ from i1).trans r1

/-- No less than `Σ |P_i|·2^(-t·i)`. -/
def lw (t : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: p => c.natAbs + lw t p / 2 ^ t + 1

/-- The check of a row without a zero, as `cellOK`. -/
def cellL (K M t : ℕ) (o : Bool) (F₀ F₁ : B) (f : ℤ) (P : List ℤ) (C : Cell) : Bool :=
  force (tayL C.a C.j C.n F₀.m (-F₁.m)) fun p => force (polF o p) fun q =>
    forceN (max F₀.r F₁.r) fun r => forceN (bLow M r (C.R / 2 ^ C.j + 1)) fun B =>
    forceN ((f - q.headD 0).natAbs + r) fun d => forceN (d + f.natAbs / 2 ^ 51 + 3) fun e =>
    forceN (C.E + B + (lw t P + 2 ^ K) / 2 ^ 44 + 1) fun S =>
    decide (2 ≤ M) && decide (M + 1 ≤ 3 * 2 ^ t) &&
    decide (2 ^ C.g ≤ M * C.lo) && decide (C.lo * 2 ^ C.j ≤ C.a * 2 ^ C.g) && decide (C.a * 2 ^ C.g ≤ C.hi * 2 ^ C.j) &&
    decide (C.hi * 2 ^ C.j * 2 ^ t ≤ C.a * 2 ^ C.g * 2 ^ t + 2 ^ C.j * 2 ^ C.g) &&
    decide (C.a * 2 ^ C.g * 2 ^ t ≤ C.lo * 2 ^ C.j * 2 ^ t + 2 ^ C.j * 2 ^ C.g) &&
    decide ((C.b - C.w) * 2 ^ (C.j + C.g) < ((C.lo * 2 ^ C.j : ℕ) - (C.a * 2 ^ C.g : ℕ) : ℤ) * 2 ^ C.s) &&
    decide (((C.hi * 2 ^ C.j : ℕ) - (C.a * 2 ^ C.g : ℕ) : ℤ) * 2 ^ C.s ≤ (C.b + C.w) * 2 ^ (C.j + C.g)) &&
    supIv C.s C.b C.w (resP C.a C.j p) C.R && supIv C.s C.b C.w (add q.tail (smul (-1) P)) C.E &&
    (lowOK C.s q C.m (C.b + C.w) C.l (C.b - C.w) &&
      decide ((e * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * S) * 2 ^ 26 + (r + B) * 2 ^ C.s ≤ C.m * 2 ^ C.s))

/-- `|z| ≤ 2^-t`. -/
private theorem cellL_z {a j lo hi g t : ℕ} (h3 : lo * 2 ^ j ≤ a * 2 ^ g) (h4 : a * 2 ^ g ≤ hi * 2 ^ j)
    (h1 : hi * 2 ^ j * 2 ^ t ≤ a * 2 ^ g * 2 ^ t + 2 ^ j * 2 ^ g) (h2 : a * 2 ^ g * 2 ^ t ≤ lo * 2 ^ j * 2 ^ t + 2 ^ j * 2 ^ g) :
    -(1 / 2 ^ t) ≤ (lo : ℝ) / 2 ^ g - a / 2 ^ j ∧ (lo : ℝ) / 2 ^ g - a / 2 ^ j ≤ 0 ∧ (hi : ℝ) / 2 ^ g - a / 2 ^ j ≤ 1 / 2 ^ t ∧
      0 ≤ (hi : ℝ) / 2 ^ g - a / 2 ^ j := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have h1' : (hi : ℝ) * 2 ^ j * 2 ^ t ≤ a * 2 ^ g * 2 ^ t + 2 ^ j * 2 ^ g := by exact_mod_cast h1
  have h2' : (a : ℝ) * 2 ^ g * 2 ^ t ≤ lo * 2 ^ j * 2 ^ t + 2 ^ j * 2 ^ g := by exact_mod_cast h2
  have h3' : (lo : ℝ) * 2 ^ j ≤ a * 2 ^ g := by exact_mod_cast h3
  have h4' : (a : ℝ) * 2 ^ g ≤ hi * 2 ^ j := by exact_mod_cast h4
  have e : ∀ u : ℝ, u / 2 ^ g - a / 2 ^ j = (u * 2 ^ j - a * 2 ^ g) / (2 ^ j * 2 ^ g) := fun u => by field_simp
  have hp := mul_pos hj hg
  rw [e, e, ← neg_div, div_le_div_iff₀ ht hp, div_le_div_iff₀ hp ht, div_le_iff₀ hp, le_div_iff₀ hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1', h2', h3', h4']

/-- **A row below `1/2`**: a value `v` within the rounding errors of `f + z·P(z)`, against the function. -/
theorem cellL_spec {K : ℕ} (hK : K ≤ 190) {o : Bool} {F₀ F₁ : B} {f : ℤ} {P : List ℤ} {C : Cell} {M t : ℕ}
    (h : cellL K M t o F₀ F₁ f P C = true) {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F₀ (f₀ (C.a / 2 ^ C.j)))
    (i1 : In K F₁ (f₁ (C.a / 2 ^ C.j))) {x v : ℝ} (hx : (C.lo : ℝ) / 2 ^ C.g ≤ x) (hx' : x ≤ (C.hi : ℝ) / 2 ^ C.g) :
    |x - C.a / 2 ^ C.j| ≤ 1 / 2 ^ t ∧
      (|v - (f / 2 ^ K + (x - C.a / 2 ^ C.j) * (ev P (x - C.a / 2 ^ C.j) / 2 ^ K))| ≤
        |x - C.a / 2 ^ C.j| * ((lw t P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190 →
      |v - fnR o f₀ f₁ x| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ x|) := by
  simp only [cellL, force_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9, a10⟩ := h
  obtain ⟨z1, z2, z3, z4⟩ := cellL_z a1 a2 a3 a4
  have e1 := cell_w.1 a5
  have e2 := cell_w.2 a6
  push_cast at e1 e2
  set c := (C.a : ℝ) / 2 ^ C.j with hc
  set z := x - c with hz
  have hz0 : (C.lo : ℝ) / 2 ^ C.g - c ≤ z := by rw [hz]; linarith only [hx]
  have hz1 : z ≤ (C.hi : ℝ) / 2 ^ C.g - c := by rw [hz]; linarith only [hx']
  have hzt : |z| ≤ 1 / 2 ^ t := abs_le.2 ⟨z1.trans hz0, hz1.trans z3⟩
  have t1 : (1 : ℝ) / 2 ^ t ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hzz := hzt.trans t1
  refine ⟨hzt, ?_⟩
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlo : 1 / (M : ℝ) ≤ c + ((C.lo : ℝ) / 2 ^ C.g - c) := by
    have h0 : (2 : ℝ) ^ C.g ≤ M * C.lo := by exact_mod_cast a0
    rw [add_sub_cancel, div_le_div_iff₀ M0 (by positivity)]; linarith only [h0]
  have wd : ((M : ℝ) + 1) * (1 / 2 ^ t) ≤ 3 := by
    have h0 : ((M : ℝ) + 1) ≤ 3 * 2 ^ t := by exact_mod_cast b1
    rw [mul_one_div, div_le_iff₀ (by positivity)]; exact h0
  have M1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  obtain ⟨n1, n2⟩ := near_pol_low hs (K := K) o b0
    ((mul_le_mul_of_nonneg_left (by linarith only [z1]) M1).trans wd) z2 ((mul_le_mul_of_nonneg_left z3 M1).trans wd) z4 hlo i0 i1 (fun _ => supIv_spec a7) e1.le e2 (z := z) ⟨hz0, hz1⟩
  rw [show c + z = x by rw [hz]; ring] at n1
  set q := polF o (tayL C.a C.j C.n F₀.m (-F₁.m))
  have k8 := supIv_spec a8 (e1.le.trans hz0) (hz1.trans e2)
  rw [ev_add, ev_smul, show ev q.tail z + ((-1 : ℤ) : ℝ) * ev P z = ev q.tail z - ev P z by push_cast; ring] at k8
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  set G := 2 ^ K * fnR o f₀ f₁ x with hG
  set g := 2 ^ K * fnR o f₀ f₁ c
  set r := max F₀.r F₁.r
  set B := bLow M r (C.R / 2 ^ C.j + 1)
  set d := (f - q.headD 0).natAbs + r with hd
  -- the errors in units of `2^-K`
  have q1 : (|v - (f / 2 ^ K + z * (ev P z / 2 ^ K))| ≤
        |z| * ((lw t P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190) → |2 ^ K * v - (f + z * ev P z)| ≤ |z| * (((lw t P + 2 ^ K) / 2 ^ 44 + 1 : ℕ) : ℝ) + ((f.natAbs / 2 ^ 51 + 2 : ℕ) : ℝ) := by
    intro hv
    have u1 := mul_le_mul_of_nonneg_left hv hK0.le
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, show (2 : ℝ) ^ K * (v - (f / 2 ^ K + z * (ev P z / 2 ^ K))) =
      2 ^ K * v - (f + z * ev P z) by field_simp] at u1
    have u2 : (2 : ℝ) ^ K * (1 / 2 ^ 190) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hK
    have u3 : ∀ m n : ℕ, (m : ℝ) / 2 ^ n ≤ ((m / 2 ^ n + 1 : ℕ) : ℝ) := fun m n => by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ n) (by positivity)
      have h' : m ≤ (m / 2 ^ n + 1) * 2 ^ n := by rw [Nat.add_mul, one_mul]; exact this.le
      exact_mod_cast h'
    have u4 := mul_le_mul_of_nonneg_left (u3 (lw t P + 2 ^ K) 44) (abs_nonneg z)
    have u5 := u3 f.natAbs 51
    rw [Nat.cast_natAbs, Int.cast_abs] at u5
    refine u1.trans ?_
    rw [abs_div, abs_of_pos hK0]
    have u6 : (2 : ℝ) ^ K * (|z| * ((lw t P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ)| / 2 ^ K / 2 ^ 51 + 1 / 2 ^ 190) =
        |z| * (((lw t P + 2 ^ K : ℕ) : ℝ) / 2 ^ 44) + |(f : ℝ)| / 2 ^ 51 + 2 ^ K * (1 / 2 ^ 190) := by
      push_cast; field_simp
    rw [u6]
    rw [Nat.cast_add _ 1, Nat.cast_one] at u5
    rw [Nat.cast_add _ 2, Nat.cast_ofNat]
    linarith only [u2, u4, u5]
  have q2 : |(f : ℝ) - g| ≤ d := by
    rw [show (f : ℝ) - g = (f - (q.headD 0 : ℤ)) - (g - (q.headD 0 : ℤ)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [hd, Nat.cast_add, Nat.cast_natAbs]
    push_cast at n2 ⊢
    exact add_le_add le_rfl n2
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have done : |2 ^ K * v - G| ≤ 1 / 2 ^ 26 * |G| → |v - fnR o f₀ f₁ x| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ x| := fun h => by
    rw [hG, ← mul_sub, abs_mul, abs_mul, abs_of_pos hK0, mul_left_comm] at h
    exact le_of_mul_le_mul_left h hK0
  set S := C.E + B + (lw t P + 2 ^ K) / 2 ^ 44 + 1 with hS
  have q4 : (|v - (f / 2 ^ K + z * (ev P z / 2 ^ K))| ≤
      |z| * ((lw t P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190) →
      |2 ^ K * v - G| ≤ ((d + f.natAbs / 2 ^ 51 + 3 : ℕ) : ℝ) + |z| * (S : ℕ) := by
    intro hv
    refine (errs n1 (q1 hv) k8 q2).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg z)))
    · rw [← Nat.cast_add]; exact_mod_cast (by omega : d + (f.natAbs / 2 ^ 51 + 2) ≤ d + f.natAbs / 2 ^ 51 + 3)
    · rw [hS, ← Nat.cast_add, ← Nat.cast_add]; congr 1
  have S0 : (0 : ℝ) ≤ (S : ℕ) := Nat.cast_nonneg _
  set e := d + f.natAbs / 2 ^ 51 + 3
  have ht : z ≤ ((C.b + C.w : ℤ) : ℝ) / 2 ^ C.s := by push_cast; exact hz1.trans e2
  have ht' : ((C.b - C.w : ℤ) : ℝ) / 2 ^ C.s < z := by push_cast; exact e1.trans_le hz0
  clear_value S e B d
  obtain ⟨b1, b2⟩ := (⟨a9, a10⟩ : _ ∧ _)
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have b2' : ((((e * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * S) * 2 ^ 26 + (r + B) * 2 ^ C.s : ℕ)) : ℝ) ≤ (C.m * 2 ^ C.s : ℕ) := by
    exact_mod_cast b2
  set w := ((C.b.natAbs + C.w.natAbs : ℕ) : ℝ) / 2 ^ C.s with hw
  have g1 : |z| ≤ w := by
    rw [le_div_iff₀ hs0, ← abs_of_pos hs0, ← abs_mul, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs,
      Int.cast_abs]
    rw [le_div_iff₀ hs0] at ht
    rw [div_lt_iff₀ hs0] at ht'
    push_cast at ht ht'
    rw [abs_le]
    constructor <;> linarith only [ht, ht', neg_abs_le (C.b : ℝ), le_abs_self (C.b : ℝ), neg_abs_le (C.w : ℝ), le_abs_self (C.w : ℝ)]
  have g2 : (C.m : ℝ) ≤ |((q.headD 0 : ℤ) : ℝ) + z * ev q.tail z| := by
    have k := lowOK_spec ht _ _ b1 ht'
    have : ev q z = (q.headD 0 : ℤ) + z * ev q.tail z := by cases q <;> simp [ev]
    rwa [this] at k
  have g3 : (((e : ℕ) : ℝ) + w * (S : ℕ)) * 2 ^ 26 + r + B ≤ C.m := by
    refine le_of_mul_le_mul_right ?_ hs0
    rw [hw]
    push_cast at b2' ⊢
    refine le_trans (le_of_eq ?_) b2'
    field_simp; ring
  exact fun hv => done (rel_reg (q4 hv) n1 g1 hzz n2 g2 B0 S0 g3)

end Mathri.Special.BesselJ
