/-
The inverse of `f = log P(a, ·)` or `log Q(a, ·)` as a function of `t = log(x/x₀)`: its Taylor polynomial of degree 4 at `f 0` (`series`).

With `g = f'` and `h = a - x - g`: `g' = g h`, `h' = -x - g h`, and `P_k/g^k` is the k-th derivative of `t` by `f`. Along the way from `0` to the root,
`t + Σ P_k(t) (f(root) - f(t))^k / (k! g^k)` has the derivative `P_5 (f(root) - f(t))^4 / (4! g^4)`: what the polynomial misses is the integral of that.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.GammaIncInv

/-- `f` with its derivative `g`, the logarithmic derivative of `P` or `Q`, at `x e^t`. -/
structure LFlow (a x : ℝ) (f g : ℝ → ℝ) : Prop where
  x0 : 0 < x
  hf : ∀ t, HasDerivAt f (g t) t
  hg : ∀ t, HasDerivAt g (g t * (a - x * Real.exp t - g t)) t
  sg : (∀ t, 0 < g t) ∨ ∀ t, g t < 0

noncomputable def P3 (g h m : ℝ) : ℝ := m + g * h + 2 * h ^ 2
noncomputable def P4 (g h m : ℝ) : ℝ := m - 6 * g * h ^ 2 - g * m - g ^ 2 * h - 7 * h * m - 6 * h ^ 3
noncomputable def P5 (g h m : ℝ) : ℝ :=
  m + 36 * g * h ^ 3 + 22 * g * h * m + 14 * g ^ 2 * h ^ 2 - g * m + g ^ 2 * m + g ^ 3 * h + 7 * m ^ 2 - 11 * h * m + 46 * h ^ 2 * m + 24 * h ^ 4

/-- The polynomial. -/
noncomputable def invS (g h m u : ℝ) : ℝ := u - h * u ^ 2 / 2 + P3 g h m * u ^ 3 / 6 + P4 g h m * u ^ 4 / 24

variable {a x : ℝ} {f g : ℝ → ℝ}

theorem P5_le {g h m S : ℝ} (S1 : 1 ≤ S) (hg : |g| ≤ S) (hh : |h| ≤ S) (m0 : 0 ≤ m) (hm : m ≤ S ^ 2) : |P5 g h m| ≤ 164 * S ^ 4 := by
  have S0 : 0 ≤ S := by linarith only [S1]
  have hm' : |m| ≤ S ^ 2 := by rwa [abs_of_nonneg m0]
  have p : ∀ i j k : ℕ, 2 ≤ 4 → i + j + 2 * k ≤ 4 → |g ^ i * h ^ j * m ^ k| ≤ S ^ 4 := fun i j k _ hk => by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    calc |g| ^ i * |h| ^ j * |m| ^ k ≤ S ^ i * S ^ j * (S ^ 2) ^ k := by gcongr
      _ = S ^ (i + j + 2 * k) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ S ^ 4 := pow_le_pow_right₀ S1 hk
  have a1 := abs_le.1 (p 0 0 1 (by norm_num) (by norm_num))
  have a2 := abs_le.1 (p 1 3 0 (by norm_num) (by norm_num))
  have a3 := abs_le.1 (p 1 1 1 (by norm_num) (by norm_num))
  have a4 := abs_le.1 (p 2 2 0 (by norm_num) (by norm_num))
  have a5 := abs_le.1 (p 1 0 1 (by norm_num) (by norm_num))
  have a6 := abs_le.1 (p 2 0 1 (by norm_num) (by norm_num))
  have a7 := abs_le.1 (p 3 1 0 (by norm_num) (by norm_num))
  have a8 := abs_le.1 (p 0 0 2 (by norm_num) (by norm_num))
  have a9 := abs_le.1 (p 0 1 1 (by norm_num) (by norm_num))
  have b1 := abs_le.1 (p 0 2 1 (by norm_num) (by norm_num))
  have b2 := abs_le.1 (p 0 4 0 (by norm_num) (by norm_num))
  simp only [pow_zero, one_mul, mul_one, pow_one] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2
  unfold P5
  exact abs_le.2 ⟨by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2], by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2]⟩

/-- `|e^t - 1| ≤ 1.001 |t|` for small `t`. -/
theorem exp_near {t : ℝ} (h : |t| ≤ 1 / 2000) : |Real.exp t - 1| ≤ 1001 / 1000 * |t| := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith only [h])
  have h2 : Real.exp t - 1 = (Real.exp t - 1 - t) + t := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  have h3 : t ^ 2 ≤ 1 / 2000 * |t| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg t)
  linarith only [h1, h3, abs_nonneg t]

/-- What moves how much within `|t| ≤ D`, for `S` above `|g|`, `|h|` and `√(x+1)` at 0. -/
theorem LFlow.window (F : LFlow a x f g) {S D : ℝ} (S1 : x + 1 ≤ S ^ 2) (S0 : 0 < S) (hg0 : |g 0| ≤ S) (hh0 : |a - x - g 0| ≤ S) (D0 : 0 ≤ D) (hD : D * S ≤ 1 / 2000)
    {t : ℝ} (ht : |t| ≤ D) :
    |g t - g 0| ≤ 1 / 500 * |g 0| ∧ |a - x * Real.exp t - g t| ≤ 101 / 100 * S ∧ x * Real.exp t ≤ 101 / 100 * S ^ 2 := by
  have x0 := F.x0
  have S1' : 1 ≤ S := by
    by_contra k
    have : S ^ 2 ≤ 1 := pow_le_one₀ S0.le (not_le.1 k).le
    linarith only [S1, this, x0]
  have D1 : D ≤ 1 / 2000 := by have := mul_le_mul_of_nonneg_left S1' D0; linarith only [this, hD]
  have gn : ∀ r, g r ≠ 0 := fun r => by rcases F.sg with h | h; exacts [(h r).ne', (h r).ne]
  -- x e^t
  have ex : ∀ r, |r| ≤ D → |x * Real.exp r - x| ≤ 1001 / 1000 * D * S ^ 2 := fun r hr => by
    have h1 := exp_near (hr.trans D1)
    rw [show x * Real.exp r - x = x * (Real.exp r - 1) by ring, abs_mul, abs_of_pos x0]
    calc x * |Real.exp r - 1| ≤ S ^ 2 * (1001 / 1000 * D) := mul_le_mul (by linarith only [S1]) (h1.trans (by linarith only [hr])) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have DS2 : D * S ^ 2 ≤ 1 / 2000 * S := by rw [show D * S ^ 2 = D * S * S by ring]; exact mul_le_mul_of_nonneg_right hD S0.le
  have n1 : ∀ r, |r| ≤ D → |a - x * Real.exp r| ≤ 2001 / 1000 * S := fun r hr => by
    have h1 := ex r hr
    rw [show a - x * Real.exp r = (a - x - g 0) + g 0 - (x * Real.exp r - x) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hh0 hg0)) h1).trans ?_)
    linarith only [DS2, S0]
  -- 1/g
  have hd : ∀ r, HasDerivAt (fun r => (g r)⁻¹) (1 - (a - x * Real.exp r) * (g r)⁻¹) r := fun r => by
    convert (F.hg r).inv (gn r) using 1
    have := gn r; field_simp; ring
  have g0' := abs_pos.2 (gn 0)
  set Z := |(g 0)⁻¹| with hZ
  have Z0 : 0 < Z := abs_pos.2 (inv_ne_zero (gn 0))
  have DZ : D ≤ 1 / 2000 * Z := by
    have h1 : 1 / S ≤ Z := by rw [hZ, abs_inv, ← one_div]; exact one_div_le_one_div_of_le g0' hg0
    have h2 : D ≤ 1 / 2000 * (1 / S) := by rw [mul_one_div, le_div_iff₀ S0]; exact hD
    linarith only [h1, h2]
  obtain ⟨r, hr, hM⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (-D) D) ⟨0, by constructor <;> linarith only [D0]⟩
    (f := fun t => |(g t)⁻¹|) fun r _ => ((hd r).continuousAt.abs).continuousWithinAt
  have mv : ∀ {C : ℝ}, (∀ r, |r| ≤ D → |1 - (a - x * Real.exp r) * (g r)⁻¹| ≤ C) → ∀ r, |r| ≤ D → |(g r)⁻¹ - (g 0)⁻¹| ≤ C * D := fun {C} hC r hr => by
    have h0 : |(0 : ℝ)| ≤ D := by simpa using D0
    have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 h0)
    have := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => (g r)⁻¹) (C := C)
      (fun r _ => (hd r).hasDerivWithinAt) (fun r hr => by simpa using hC r (abs_le.2 hr)) (abs_le.1 h0) (abs_le.1 hr)
    simp only [Real.norm_eq_abs, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hr hc)
  set Y := |(g r)⁻¹| with hY
  have Y0 : 0 ≤ Y := abs_nonneg _
  have hC : ∀ r, |r| ≤ D → |1 - (a - x * Real.exp r) * (g r)⁻¹| ≤ 1 + 2001 / 1000 * S * Y := fun r hr => by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add_right (mul_le_mul (n1 r hr) (hM (abs_le.1 hr)) (abs_nonneg _) (by positivity)) 1
  have hSD : (1 + 2001 / 1000 * S * Y) * D ≤ 1 / 2000 * Z + 1001 / 1000000 * Y := by
    have := mul_le_mul_of_nonneg_right hD Y0
    linarith only [this, DZ, Y0]
  have hYZ : Y ≤ 1002 / 1000 * Z := by
    have h1 := (mv hC r (abs_le.2 hr)).trans hSD
    have h2 := abs_sub_abs_le_abs_sub (g r)⁻¹ (g 0)⁻¹
    rw [← hY, ← hZ] at h2
    linarith only [h1, h2, Z0]
  have hz : |(g t)⁻¹ - (g 0)⁻¹| ≤ 16 / 10000 * Z := ((mv hC t ht).trans hSD).trans (by linarith only [hYZ, Z0])
  have hz2 : 998 / 1000 * Z ≤ |(g t)⁻¹| := by
    have h2 := abs_sub_abs_le_abs_sub (g 0)⁻¹ (g t)⁻¹
    rw [abs_sub_comm (g 0)⁻¹, ← hZ] at h2
    linarith only [hz, h2, Z0]
  have gd : |g t - g 0| ≤ 1 / 500 * |g 0| := by
    have e : g t - g 0 = -((g t)⁻¹ - (g 0)⁻¹) * (g t * g 0) := by have := gn t; have := gn 0; field_simp; ring
    have e2 : |g t| * (998 / 1000 * Z) ≤ 1 := by
      calc _ ≤ |g t| * |(g t)⁻¹| := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
        _ = 1 := by rw [← abs_mul, mul_inv_cancel₀ (gn t), abs_one]
    rw [e, abs_mul, abs_neg, abs_mul]
    calc |(g t)⁻¹ - (g 0)⁻¹| * (|g t| * |g 0|) ≤ 16 / 10000 * Z * (|g t| * |g 0|) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 16 / 10000 * (|g t| * Z) * |g 0| := by ring
      _ ≤ 1 / 500 * |g 0| := mul_le_mul_of_nonneg_right (by linarith only [e2]) (abs_nonneg _)
  have h1 := ex t ht
  refine ⟨gd, ?_, ?_⟩
  · rw [show a - x * Real.exp t - g t = (a - x - g 0) - (x * Real.exp t - x) - (g t - g 0) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hh0 h1)) gd).trans ?_)
    linarith only [DS2, S0, hg0]
  · have := (abs_le.1 h1).2
    have h3 : 1 / 2000 * S ≤ 1 / 2000 * S ^ 2 := by rw [sq]; have := mul_le_mul_of_nonneg_right S1' S0.le; linarith only [this]
    linarith only [this, S1, DS2, h3, sq_nonneg S]

/-- The root is near. -/
theorem LFlow.root_near (F : LFlow a x f g) {S u r : ℝ} (S1 : x + 1 ≤ S ^ 2) (S0 : 0 < S) (hg0 : |g 0| ≤ S) (hh0 : |a - x - g 0| ≤ S)
    (hu : |u| * S ≤ 1 / 3000) (hr : f r = f 0 + u * g 0) : |r| ≤ 1003 / 1000 * |u| := by
  set D := 1003 / 1000 * |u| with hDd
  have D0 : 0 ≤ D := by positivity
  have hD : D * S ≤ 1 / 2000 := by rw [hDd]; linarith only [hu]
  have W : ∀ t, |t| ≤ D → |g t - g 0| ≤ 1 / 500 * |g 0| := fun t ht => (F.window S1 S0 hg0 hh0 D0 hD ht).1
  by_contra k
  rw [not_le] at k
  -- the values at ±D already pass the root's
  have mv : ∀ s, |s| ≤ D → |f s - f 0 - s * g 0| ≤ 1 / 500 * |g 0| * |s| := fun s hs => by
    have h0 : |(0 : ℝ)| ≤ D := by simpa using D0
    have := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => f r - r * g 0) (C := 1 / 500 * |g 0|)
      (fun r _ => ((F.hf r).sub ((hasDerivAt_id r).mul_const (g 0))).hasDerivWithinAt)
      (fun r hr => by simpa using W r (abs_le.2 hr)) (abs_le.1 h0) (abs_le.1 hs)
    simp only [Real.norm_eq_abs, sub_zero, zero_mul] at this
    rwa [show f s - s * g 0 - f 0 = f s - f 0 - s * g 0 by ring] at this
  have gn : g 0 ≠ 0 := by rcases F.sg with h | h; exacts [(h 0).ne', (h 0).ne]
  have u0 : 0 < |u| := by
    rcases eq_or_ne u 0 with h | h
    · exfalso
      have inj : Function.Injective f := by
        rcases F.sg with h | h
        · exact (strictMono_of_hasDerivAt_pos F.hf h).injective
        · exact (strictAnti_of_hasDerivAt_neg F.hf h).injective
      have : r = 0 := inj (by rw [hr, h]; ring)
      rw [this, abs_zero] at k; exact absurd k (not_lt.2 D0)
    · exact abs_pos.2 h
  have m1 := abs_le.1 (mv D (by rw [abs_of_nonneg D0]))
  have m2 := abs_le.1 (mv (-D) (by rw [abs_neg, abs_of_nonneg D0]))
  rw [abs_neg] at m2
  rw [abs_of_nonneg D0] at m1 m2
  have u1 := abs_le.1 (le_refl |u|)
  rcases F.sg with h | h
  · have mo := strictMono_of_hasDerivAt_pos F.hf h
    have g0 := h 0
    rw [abs_of_pos g0] at m1 m2
    have p1 := mul_pos g0 u0
    have p2 := mul_le_mul_of_nonneg_right u1.1 g0.le
    have p3 := mul_le_mul_of_nonneg_right u1.2 g0.le
    rcases lt_abs.1 k with j | j
    · have := mo j; rw [hr] at this
      rw [hDd] at m1 this
      linarith only [m1.1, this, p1, p3]
    · have := mo (show r < -D by linarith only [j]); rw [hr] at this
      rw [hDd] at m2 this
      linarith only [m2.2, this, p1, p2]
  · have mo := strictAnti_of_hasDerivAt_neg F.hf h
    have g0 := h 0
    rw [abs_of_neg g0] at m1 m2
    have g0' : 0 < -g 0 := by linarith only [g0]
    have p1 := mul_pos g0' u0
    have p2 := mul_le_mul_of_nonneg_right u1.1 g0'.le
    have p3 := mul_le_mul_of_nonneg_right u1.2 g0'.le
    rcases lt_abs.1 k with j | j
    · have := mo j; rw [hr] at this
      rw [hDd] at m1 this
      linarith only [m1.2, this, p1, p3]
    · have := mo (show r < -D by linarith only [j]); rw [hr] at this
      rw [hDd] at m2 this
      linarith only [m2.1, this, p1, p2]

/-- **The polynomial against the root.** -/
theorem LFlow.series (F : LFlow a x f g) {S u r : ℝ} (S1 : x + 1 ≤ S ^ 2) (S0 : 0 < S) (hg0 : |g 0| ≤ S) (hh0 : |a - x - g 0| ≤ S)
    (hu : |u| * S ≤ 1 / 3000) (hr : f r = f 0 + u * g 0) :
    |r| ≤ 1003 / 1000 * |u| ∧ |r - invS (g 0) (a - x - g 0) x u| ≤ 8 * S ^ 4 * |u| ^ 5 := by
  have hD := F.root_near S1 S0 hg0 hh0 hu hr
  refine ⟨hD, ?_⟩
  have gn : ∀ r, g r ≠ 0 := fun r => by rcases F.sg with h | h; exacts [(h r).ne', (h r).ne]
  have hDS : |r| * S ≤ 1 / 2000 := by have := mul_le_mul_of_nonneg_right hD S0.le; linarith only [this, hu, abs_nonneg u]
  have W := fun t ht => F.window S1 S0 hg0 hh0 (abs_nonneg r) hDS (t := t) ht
  have S1' : 1 ≤ S := by
    by_contra k
    have : S ^ 2 ≤ 1 := pow_le_one₀ S0.le (not_le.1 k).le
    linarith only [S1, this, F.x0]
  -- the function that stays near the root
  let Φ : ℝ → ℝ := fun t => t + (f r - f t) / g t - (a - x * Real.exp t - g t) * ((f r - f t) / g t) ^ 2 / 2 +
    P3 (g t) (a - x * Real.exp t - g t) (x * Real.exp t) * ((f r - f t) / g t) ^ 3 / 6 + P4 (g t) (a - x * Real.exp t - g t) (x * Real.exp t) * ((f r - f t) / g t) ^ 4 / 24
  have hΦ : ∀ t, HasDerivAt Φ (P5 (g t) (a - x * Real.exp t - g t) (x * Real.exp t) * ((f r - f t) / g t) ^ 4 / 24) t := fun t => by
    have hm : HasDerivAt (fun t => x * Real.exp t) (x * Real.exp t) t := (Real.hasDerivAt_exp t).const_mul x
    have hh : HasDerivAt (fun t => a - x * Real.exp t - g t) (-(x * Real.exp t) - g t * (a - x * Real.exp t - g t)) t := by
      convert (hm.const_sub a).sub (F.hg t) using 1
    have hw : HasDerivAt (fun t => (f r - f t) / g t) (-1 - (a - x * Real.exp t - g t) * ((f r - f t) / g t)) t := by
      convert ((F.hf t).const_sub (f r)).div (F.hg t) (gn t) using 1
      have := gn t; field_simp
    have hG := F.hg t
    have h3 : HasDerivAt (fun t => P3 (g t) (a - x * Real.exp t - g t) (x * Real.exp t)) _ t := (hm.add (hG.mul hh)).add ((hh.pow 2).const_mul 2)
    have h4 : HasDerivAt (fun t => P4 (g t) (a - x * Real.exp t - g t) (x * Real.exp t)) _ t :=
      ((((hm.sub ((hG.const_mul 6).mul (hh.pow 2))).sub (hG.mul hm)).sub ((hG.pow 2).mul hh)).sub ((hh.const_mul 7).mul hm)).sub ((hh.pow 3).const_mul 6)
    refine ((((((hasDerivAt_id t).add hw).sub ((hh.mul (hw.pow 2)).div_const 2)).add ((h3.mul (hw.pow 3)).div_const 6)).add ((h4.mul (hw.pow 4)).div_const 24))).congr_deriv ?_
    simp only [P3, P4, P5, Pi.pow_apply]
    generalize (f r - f t) / g t = w
    generalize a - x * Real.exp t - g t = h
    generalize x * Real.exp t = m
    push_cast
    ring
  have seg : ∀ t ∈ Set.uIcc 0 r, |t| ≤ |r| ∧ |r - t| ≤ |r| := fun t ht => by
    have h1 := Set.abs_sub_left_of_mem_uIcc ht
    have h2 := Set.abs_sub_right_of_mem_uIcc ht
    simp only [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hW : ∀ t ∈ Set.uIcc 0 r, |(f r - f t) / g t| ≤ 1008 / 1000 * |u| := fun t ht => by
    obtain ⟨t1, t2⟩ := seg t ht
    have k1 : ∀ s, |s| ≤ |r| → |g s| ≤ 501 / 500 * |g 0| := fun s hs => by
      have := (W s hs).1; have h2 := abs_sub_abs_le_abs_sub (g s) (g 0); linarith only [this, h2]
    have k2 : 499 / 500 * |g 0| ≤ |g t| := by
      have := (W t t1).1; have h2 := abs_sub_abs_le_abs_sub (g 0) (g t); rw [abs_sub_comm] at h2; linarith only [this, h2]
    have := (convex_Icc (-|r|) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := 501 / 500 * |g 0|)
      (fun s _ => (F.hf s).hasDerivWithinAt) (fun s hs => by simpa using k1 s (abs_le.2 hs)) (abs_le.1 t1) (abs_le.1 (le_refl |r|))
    simp only [Real.norm_eq_abs] at this
    have g0 := abs_pos.2 (gn 0)
    rw [abs_div, div_le_iff₀ (abs_pos.2 (gn t))]
    calc |f r - f t| ≤ 501 / 500 * |g 0| * (1003 / 1000 * |u|) := this.trans (mul_le_mul_of_nonneg_left (t2.trans hD) (by positivity))
      _ ≤ 1008 / 1000 * |u| * (499 / 500 * |g 0|) := by have := mul_nonneg g0.le (abs_nonneg u); linarith only [this]
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)
  have hB : ∀ t ∈ Set.uIcc 0 r, ‖P5 (g t) (a - x * Real.exp t - g t) (x * Real.exp t) * ((f r - f t) / g t) ^ 4 / 24‖ ≤ 79 / 10 * S ^ 4 * |u| ^ 4 := fun t ht => by
    obtain ⟨w1, w2, w3⟩ := W t (seg t ht).1
    have h2 := abs_sub_abs_le_abs_sub (g t) (g 0)
    have h5 := P5_le (g := g t) (S := 101 / 100 * S) (by linarith only [S1']) (by linarith only [w1, h2, hg0, S0]) w2 (mul_pos F.x0 (Real.exp_pos t)).le
      (w3.trans (by have := sq_nonneg S; linarith only [this]))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, show |(24 : ℝ)| = 24 by norm_num, div_le_iff₀ (by norm_num)]
    calc _ ≤ 164 * (101 / 100 * S) ^ 4 * (1008 / 1000 * |u|) ^ 4 := mul_le_mul h5 (pow_le_pow_left₀ (abs_nonneg _) (hW t ht) 4) (by positivity) (by positivity)
      _ = 164 * (101 / 100) ^ 4 * (1008 / 1000) ^ 4 * (S ^ 4 * |u| ^ 4) := by ring
      _ ≤ 79 / 10 * 24 * (S ^ 4 * |u| ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have := (convex_uIcc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hΦ t).hasDerivWithinAt) hB Set.left_mem_uIcc Set.right_mem_uIcc
  have e1 : Φ r = r := by simp [Φ]
  have e0 : Φ 0 = invS (g 0) (a - x - g 0) x u := by
    have : (f r - f 0) / g 0 = u := by rw [hr]; have := gn 0; field_simp; ring
    simp only [Φ, this, Real.exp_zero, mul_one]; unfold invS; ring
  rw [e1, e0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans ?_
  calc _ ≤ 79 / 10 * S ^ 4 * |u| ^ 4 * (1003 / 1000 * |u|) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = 79 / 10 * (1003 / 1000) * (S ^ 4 * |u| ^ 5) := by ring
    _ ≤ 8 * (S ^ 4 * |u| ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Mathri.Special.GammaIncInv
