/-
The real mathematics of the binary64 complex `n`-th root for `n ≠ 0, 1`.

* `root_mag`: the magnitudes of the parts are `R·cos α` and `R·sin α`, one or the other way round
  (`Swp`), for an angle `α = arg(B + iA)/|n|` of at most `π/3` with `A ≥ 0`: for `n = -1` the
  coordinates are exchanged where that makes the angle smaller, and for `n = ±2` the left half-plane
  is reflected into the right one.
* `rootR_split`: the modulus of a scaled argument.
* `sin_tiny`, `cos_tiny`: the parts at a tiny quotient `A/B`, where `α` itself may underflow.
-/
module

public import Mathri.Complex.Rootn.Real
import Mathri.Complex.Log.Real
import Mathri.Real.Atan
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace Mathri.Complex.Rootn

open Mathri.Real (atan2R)

/-! ## The angle -/

/-- `n = -1`, with the larger coordinate the imaginary one. -/
def Tall (x y : ℝ) (n : ℤ) : Prop := n = -1 ∧ |x| < |y|

/-- Whether the angle belongs to the exchanged parts. -/
def Swp (x y : ℝ) (n : ℤ) : Prop := Tall x y n ∨ ((n = 2 ∨ n = -2) ∧ x < 0)

open Classical in
/-- The ordinate of the angle. -/
noncomputable def angA (x y : ℝ) (n : ℤ) : ℝ := if Tall x y n then |x| else |y|

open Classical in
/-- The abscissa of the angle. -/
noncomputable def angB (x y : ℝ) (n : ℤ) : ℝ :=
  if Tall x y n then |y| else if n = -1 ∨ n = 2 ∨ n = -2 then |x| else x

/-- The angle. -/
noncomputable def ang (x y : ℝ) (n : ℤ) : ℝ :=
  Complex.arg ⟨angB x y n, angA x y n⟩ / |(n : ℝ)|

theorem angA_nonneg (x y : ℝ) (n : ℤ) : 0 ≤ angA x y n := by
  unfold angA; split_ifs <;> exact abs_nonneg _

private theorem cos_sin_arg {a b : ℝ} (h : 0 < Hypot.norm b a) :
    Real.cos (Complex.arg ⟨b, a⟩) = b / Hypot.norm b a ∧
      Real.sin (Complex.arg ⟨b, a⟩) = a / Hypot.norm b a := by
  have h0 : (⟨b, a⟩ : ℂ) ≠ 0 := by
    intro h'; rw [← norm_eq, h', norm_zero] at h; exact lt_irrefl _ h
  exact ⟨by rw [Complex.cos_arg h0, norm_eq], by rw [Complex.sin_arg, norm_eq]⟩

theorem norm_pos {x y : ℝ} (hz : ¬ (x = 0 ∧ y = 0)) : 0 < Hypot.norm x y := by
  refine lt_of_le_of_ne (norm_nonneg' x y) fun h => hz ?_
  have a := abs_le_norm x y
  have b := abs_le_norm' x y
  rw [← h] at a b
  exact ⟨abs_nonpos_iff.1 a, abs_nonpos_iff.1 b⟩

private theorem norm_abs2 (x y : ℝ) : Hypot.norm |x| |y| = Hypot.norm x y := by
  unfold Hypot.norm; rw [sq_abs, sq_abs]

private theorem norm_comm' (x y : ℝ) : Hypot.norm x y = Hypot.norm y x := by
  unfold Hypot.norm; rw [add_comm]

/-- Below the diagonal the angle is at most `π/3` (indeed `π/4`). -/
private theorem arg_le {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (h : 0 < Hypot.norm b a) :
    Complex.arg ⟨b, a⟩ ≤ Real.pi / 3 := by
  have hc := (cos_sin_arg h).1
  have h0 : 0 ≤ Complex.arg ⟨b, a⟩ := Complex.arg_nonneg_iff.2 ha
  have hb0 := ha.trans hb
  have hn : Hypot.norm b a ≤ 2 * b :=
    Real.sqrt_le_iff.2 ⟨by linarith only [hb0], by nlinarith only [mul_self_le_mul_self ha hb, mul_self_nonneg b]⟩
  have : Real.cos (Real.pi / 3) ≤ Real.cos (Complex.arg ⟨b, a⟩) := by
    rw [hc, Real.cos_pi_div_three, div_le_div_iff₀ (by norm_num) h]; linarith only [hn]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith only [Real.pi_pos]⟩
    ⟨h0, Complex.arg_le_pi _⟩).1 this

private theorem one_mag {x y : ℝ} (hz : ¬ (x = 0 ∧ y = 0)) :
    rootR x y (-1) = (Hypot.norm x y)⁻¹ := by
  unfold rootR
  rw [show Real.log (Hypot.norm x y) / ((-1 : ℤ) : ℝ) = -Real.log (Hypot.norm x y) by
    push_cast; ring, Real.exp_neg, Real.exp_log (norm_pos hz)]

/-- The reflection: `arg(x + iv) = π - arg(-x + iv)` for `x < 0 ≤ v`. -/
private theorem arg_reflect {x v : ℝ} (hx : x < 0) (hv : 0 ≤ v) :
    Complex.arg ⟨x, v⟩ = Real.pi - Complex.arg ⟨|x|, v⟩ := by
  have h1 : 0 < Hypot.norm x v := norm_pos fun h => hx.ne h.1
  have e : Hypot.norm |x| v = Hypot.norm x v := by unfold Hypot.norm; rw [sq_abs]
  have c1 := (cos_sin_arg h1).1
  have c2 := (cos_sin_arg (e ▸ h1 : 0 < Hypot.norm |x| v)).1
  have a1 : 0 ≤ Complex.arg ⟨x, v⟩ := Complex.arg_nonneg_iff.2 hv
  have a2 : 0 ≤ Complex.arg ⟨|x|, v⟩ := Complex.arg_nonneg_iff.2 hv
  refine Real.injOn_cos ⟨a1, Complex.arg_le_pi _⟩
    ⟨by linarith only [Complex.arg_le_pi ⟨|x|, v⟩], by linarith only [a2]⟩ ?_
  rw [Real.cos_pi_sub, c1, c2, e, abs_of_neg hx]; ring

/-- **The magnitudes of the parts.** -/
theorem root_mag {x y : ℝ} (hz : ¬ (x = 0 ∧ y = 0)) {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    (0 ≤ ang x y n ∧ ang x y n ≤ Real.pi / 3) ∧
    (Swp x y n → |(crootC ⟨x, y⟩ n).re| = rootR x y n * Real.sin (ang x y n) ∧
      |(crootC ⟨x, y⟩ n).im| = rootR x y n * Real.cos (ang x y n)) ∧
    (¬ Swp x y n → |(crootC ⟨x, y⟩ n).re| = rootR x y n * Real.cos (ang x y n) ∧
      |(crootC ⟨x, y⟩ n).im| = rootR x y n * Real.sin (ang x y n)) ∧
    (n ≠ -1 → 0 ≤ (crootC ⟨x, y⟩ n).re) := by
  have hpi := Real.pi_pos
  have hN := norm_pos hz
  have hB : 0 ≤ ang x y n := div_nonneg (Complex.arg_nonneg_iff.2 (angA_nonneg x y n)) (abs_nonneg _)
  by_cases hn : n = -1
  · subst hn
    obtain ⟨r1, r2⟩ := root_neg_one x y
    have hs : x * x + y * y = Hypot.norm x y * Hypot.norm x y := by
      rw [← sq (Hypot.norm x y), norm_sq]; ring
    have r1' : |(crootC ⟨x, y⟩ (-1)).re| = |x| / (Hypot.norm x y * Hypot.norm x y) := by
      rw [r1, hs, abs_div, abs_of_pos (mul_pos hN hN)]
    rw [hs] at r2
    rw [r1', r2, one_mag hz]
    have e1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
    have hne : ¬ (((-1 : ℤ) = 2 ∨ (-1 : ℤ) = -2) ∧ x < 0) := fun h => by
      rcases h.1 with h | h <;> exact absurd h (by decide)
    refine ⟨⟨hB, ?_⟩, fun h => ?_, fun h => ?_, fun h => absurd rfl h⟩
    · unfold ang angA angB
      rw [e1, div_one]
      by_cases t : Tall x y (-1)
      · rw [ite_eq_left t, ite_eq_left t]
        exact arg_le (abs_nonneg _) t.2.le (by rwa [norm_abs2, norm_comm'])
      · rw [ite_eq_right t, ite_eq_right t, ite_eq_left (.inl rfl)]
        exact arg_le (abs_nonneg _) (not_lt.1 fun h => t ⟨rfl, h⟩) (by rwa [norm_abs2])
    · have t : Tall x y (-1) := h.resolve_right hne
      unfold ang angA angB
      rw [ite_eq_left t, ite_eq_left t, e1, div_one]
      obtain ⟨c, s⟩ := cos_sin_arg (a := |x|) (b := |y|) (by rwa [norm_abs2, norm_comm'])
      rw [c, s, norm_abs2, norm_comm' y x]
      constructor <;> field_simp
    · have t : ¬ Tall x y (-1) := fun h' => h (.inl h')
      unfold ang angA angB
      rw [ite_eq_right t, ite_eq_right t, ite_eq_left (.inl rfl), e1, div_one]
      obtain ⟨c, s⟩ := cos_sin_arg (a := |y|) (b := |x|) (by rwa [norm_abs2])
      rw [c, s, norm_abs2]
      constructor <;> field_simp
  -- `|n| ≥ 2`
  have t : ¬ Tall x y n := fun h => hn h.1
  obtain ⟨p1, p2, -, -⟩ := root_polar hz h0
  have hR : 0 < rootR x y n := Real.exp_pos _
  have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    have : 2 ≤ |n| := by rcases abs_cases n with h | h <;> omega
    exact_mod_cast this
  have a0 := (rootA_bounds x y h0).1
  have a1 : rootA x y n ≤ Real.pi / 2 := by
    unfold rootA
    exact div_le_div₀ hpi.le (Complex.arg_le_pi _) (by norm_num) h2
  have hre : 0 ≤ (crootC ⟨x, y⟩ n).re := by
    rw [p1]; exact mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [a0, hpi]) a1)
  have p1' := p1
  rw [← abs_of_nonneg hre] at p1'
  by_cases h3 : n = 2 ∨ n = -2
  · have e2 : |(n : ℝ)| = 2 := by rcases h3 with rfl | rfl <;> norm_num
    have eA : ang x y n = Complex.arg ⟨|x|, |y|⟩ / 2 := by
      unfold ang angA angB
      rw [ite_eq_right t, ite_eq_right t, ite_eq_left (.inr h3), e2]
    have hq : ang x y n ≤ Real.pi / 3 := by
      have : Complex.arg ⟨|x|, |y|⟩ ≤ Real.pi / 2 :=
        Complex.arg_le_pi_div_two_iff.2 (.inl (abs_nonneg x))
      rw [eA]; linarith only [this, hpi]
    refine ⟨⟨hB, hq⟩, fun h => ?_, fun h => ?_, fun _ => hre⟩
    · have hx : x < 0 := (h.resolve_left t).2
      have : rootA x y n = Real.pi / 2 - ang x y n := by
        unfold rootA; rw [arg_reflect hx (abs_nonneg y), eA, e2]; ring
      rw [p1', p2, this, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; exact ⟨rfl, rfl⟩
    · have hx : 0 ≤ x := not_lt.1 fun h' => h (.inr ⟨h3, h'⟩)
      have : rootA x y n = ang x y n := by unfold rootA; rw [eA, e2, abs_of_nonneg hx]
      rw [p1', p2, this]; exact ⟨rfl, rfl⟩
  · have h4 : (3 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      have : 3 ≤ |n| := by rcases abs_cases n with h | h <;> omega
      exact_mod_cast this
    have eA : ang x y n = rootA x y n := by
      unfold ang angA angB rootA
      rw [ite_eq_right t, ite_eq_right t, ite_eq_right (not_or.2 ⟨hn, h3⟩)]
    have hs : ¬ Swp x y n := by rintro (h | h); exacts [t h, h3 h.1]
    rw [eA, p1', p2]
    exact ⟨⟨a0, div_le_div₀ hpi.le (Complex.arg_le_pi _) (by norm_num) h4⟩, fun h => absurd h hs,
      fun _ => ⟨rfl, rfl⟩, fun _ => hre⟩

/-! ## The modulus -/

/-- The modulus, from a scaled argument. -/
theorem rootR_split {x y c d : ℝ} (hz : ¬ (x = 0 ∧ y = 0)) (n : ℤ) (hc : 0 < c) (hd : 0 < d)
    (hcd : c * d = 1) :
    rootR x y n = (Hypot.norm x y * c) ^ ((1 : ℝ) / n) * d ^ ((1 : ℝ) / n) := by
  have hN := norm_pos hz
  rw [← Real.mul_rpow (mul_pos hN hc).le hd.le, mul_assoc, hcd, mul_one, Real.rpow_def_of_pos hN]
  unfold rootR
  rw [mul_one_div]

theorem inv_int_range {n : ℤ} (h0 : n ≠ 0) : |(1 : ℝ) / n| ≤ 1 := by
  rw [abs_div, abs_one, div_le_one (abs_int_pos h0), ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h0

/-- A power with an exponent in `[-1, 1]` stays between `v` and `1/v`. -/
theorem rpow_range {v s M : ℝ} (hs : |s| ≤ 1) (hM : 1 ≤ M) (h1 : 1 / M ≤ v) (h2 : v ≤ M) :
    1 / M ≤ v ^ s ∧ v ^ s ≤ M := by
  have hM0 : 0 < M := by linarith only [hM]
  have hv : 0 < v := lt_of_lt_of_le (one_div_pos.2 hM0) h1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hi : v⁻¹ ≤ M := by rw [one_div] at h1; exact inv_le_of_inv_le₀ hM0 h1
  have hl : 1 / M ≤ v⁻¹ := by rw [one_div]; exact inv_anti₀ hv h2
  have hM1 : 1 / M ≤ 1 := by rw [div_le_one hM0]; exact hM
  rcases le_total 1 v with h | h
  · constructor
    · refine hl.trans ?_
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le h s1
    · refine le_trans ?_ h2
      conv_rhs => rw [← Real.rpow_one v]
      exact Real.rpow_le_rpow_of_exponent_le h s2
  · constructor
    · refine h1.trans ?_
      conv_lhs => rw [← Real.rpow_one v]
      exact Real.rpow_le_rpow_of_exponent_ge hv h s2
    · refine le_trans ?_ hi
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hv h s1

/-- A relative error through such a power. -/
theorem rpow_pert {a v s k : ℝ} (hs : |s| ≤ 1) (hv : 0 < v) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 4)
    (h : |a - v| ≤ k * |v|) : 0 < a ∧ |a ^ s - v ^ s| ≤ (k + 2 * k * k) * |v ^ s| := by
  rw [abs_of_pos hv] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hkv := mul_le_mul_of_nonneg_right hk hv.le
  have ha : 0 < a := by linarith only [h1, hkv, hv]
  refine ⟨ha, ?_⟩
  have hp := Real.rpow_pos_of_pos hv s
  have hkk := mul_nonneg hk0 hk0
  have hkk' := mul_le_mul_of_nonneg_left hk hk0
  have hkkk := mul_le_mul_of_nonneg_left hk hkk
  have hM0 : 0 < 1 + (k + 2 * k * k) := by linarith only [hk0, hkk]
  have r1 : 1 / (1 + (k + 2 * k * k)) ≤ a / v := by
    rw [div_le_div_iff₀ hM0 hv]
    have : 0 ≤ (a - (1 - k) * v) * (1 + (k + 2 * k * k)) :=
      mul_nonneg (by linarith only [h1]) hM0.le
    have h5 : 0 ≤ (k * k - 2 * (k * k * k)) * v :=
      mul_nonneg (by linarith only [hkkk, hkk]) hv.le
    nlinarith only [this, h5]
  have r2 : a / v ≤ 1 + (k + 2 * k * k) := by
    rw [div_le_iff₀ hv]
    have := mul_nonneg hkk hv.le
    linarith only [h2, this]
  obtain ⟨q1, q2⟩ := rpow_range hs (by linarith only [hk0, hkk]) r1 r2
  have e : a ^ s = (a / v) ^ s * v ^ s := by
    rw [← Real.mul_rpow (div_pos ha hv).le hv.le, div_mul_cancel₀ _ hv.ne']
  rw [e, abs_of_pos hp, ← sub_one_mul, abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have q3 : 1 - (k + 2 * k * k) ≤ 1 / (1 + (k + 2 * k * k)) := by
    rw [le_div_iff₀ hM0]; nlinarith only [mul_self_nonneg (k + 2 * k * k)]
  rw [abs_le]; constructor <;> linarith only [q1, q2, q3]

/-! ## Perturbations -/

/-- As `cos_pert`, sharper. -/
theorem cos_pert' {a p k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1 / 1000) (h0 : 0 ≤ p) (h1 : p ≤ Real.pi / 3)
    (h : |a - p| ≤ k * p) : |Real.cos a - Real.cos p| ≤ 91 / 50 * k * |Real.cos p| ∧
      1 / 2 ≤ Real.cos p := by
  obtain ⟨-, hc⟩ := cos_pert hk h0 h1 h
  refine ⟨?_, hc⟩
  rw [show |Real.cos p| = Real.cos p from abs_of_pos (by linarith only [hc])]
  have hp : p ≤ 1.0472 := by linarith only [h1, Real.pi_lt_d4]
  have hs : Real.sin p ≤ 0.8661 := by
    have := Real.sin_sq_add_cos_sq p
    by_contra h'
    have := mul_self_le_mul_self (by norm_num) (not_le.1 h').le
    have := mul_self_le_mul_self (by norm_num) hc
    nlinarith only [Real.sin_sq_add_cos_sq p, this, mul_self_le_mul_self (by norm_num) (not_le.1 h').le]
  have hs0 : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, Real.pi_pos])
  have hkp := mul_nonneg hk h0
  -- `cos a - cos p = -2 sin((a+p)/2) sin((a-p)/2)`
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have e1 : |Real.sin ((a - p) / 2)| ≤ k * p / 2 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div, abs_two]; linarith only [h]
  have e2 : |Real.sin ((a + p) / 2)| ≤ 0.8669 := by
    have := Real.abs_sin_sub_sin_le ((a + p) / 2) p
    rw [show (a + p) / 2 - p = (a - p) / 2 by ring, abs_div, abs_two] at this
    have h3 := abs_sub_abs_le_abs_sub (Real.sin ((a + p) / 2)) (Real.sin p)
    rw [abs_of_nonneg hs0] at h3
    have h4 := mul_le_mul hk1 hp h0 (by norm_num)
    linarith only [this, h3, h4, h, hs]
  rw [show |(-2 : ℝ)| = 2 by norm_num]
  have h5 := mul_le_mul e2 e1 (abs_nonneg _) (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left hp hk
  have h7 := mul_le_mul_of_nonneg_left hc hk
  linarith only [h5, h6, h7, hk]

/-- The parts at a tiny quotient. -/
theorem tiny_parts {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hν : 1 ≤ ν) (h : a / b ≤ 1 / 2 ^ 40) :
    |a / b / ν - Real.sin (Complex.arg ⟨b, a⟩ / ν)| ≤
      1 / 2 ^ 70 * |Real.sin (Complex.arg ⟨b, a⟩ / ν)| ∧
    |1 - Real.cos (Complex.arg ⟨b, a⟩ / ν)| ≤ 1 / 2 ^ 70 * |Real.cos (Complex.arg ⟨b, a⟩ / ν)| := by
  have hν0 : 0 < ν := by linarith only [hν]
  have hq : 0 ≤ a / b := div_nonneg ha hb.le
  have e : Complex.arg ⟨b, a⟩ = Real.arctan (a / b) := by
    rw [Log.arg_eq_atan2R hb.ne']; unfold atan2R; rw [ite_eq_left hb]
  have h1 := Mathri.Real.div_one_add_sq_le_arctan hq
  have h2 := Real.arctan_le_self hq
  have h3 : 0 ≤ Real.arctan (a / b) := Real.arctan_nonneg.2 hq
  rw [e]
  generalize a / b = t at *
  have t2 : t ^ 2 ≤ 1 / 2 ^ 80 := by
    calc t ^ 2 ≤ (1 / 2 ^ 40) ^ 2 := pow_le_pow_left₀ hq h 2
      _ = _ := by norm_num
  have h1' : t - t * (1 / 2 ^ 80) ≤ Real.arctan t := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left t2 hq
    have h5 : 0 ≤ t * t ^ 2 * (1 / 2 ^ 80) := by positivity
    nlinarith only [this, h5]
  generalize Real.arctan t = β at *
  have b1 : 0 ≤ β / ν := div_nonneg h3 hν0.le
  have b2 : β / ν ≤ t / ν := div_le_div_of_nonneg_right h2 hν0.le
  have b3 : t / ν ≤ t := div_le_self hq hν
  have b4 : t / ν - t / ν * (1 / 2 ^ 80) ≤ β / ν := by
    have := div_le_div_of_nonneg_right h1' hν0.le
    rwa [sub_div, mul_div_right_comm] at this
  generalize β / ν = α at *
  generalize t / ν = s at *
  have a2 : α ^ 2 ≤ 1 / 2 ^ 80 := le_trans (pow_le_pow_left₀ b1 (b2.trans b3) 2) t2
  have s1 : α - α * (1 / 2 ^ 80) ≤ Real.sin α := by
    rcases b1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := Real.sin_gt_sub_cube h0
      have h6 := mul_le_mul_of_nonneg_left a2 b1
      have h7 : α ^ 3 = α * α ^ 2 := by ring
      rw [h7] at this
      have h8 : 0 ≤ α * α ^ 2 := by positivity
      linarith only [this, h6, h8]
  have s2 := Real.sin_le b1
  have c1 := Real.one_sub_sq_div_two_le_cos (x := α)
  have c2 := Real.cos_le_one α
  constructor
  · rw [abs_of_nonneg (by linarith only [b2, s2] : 0 ≤ s - Real.sin α),
      abs_of_nonneg (by linarith only [s1, b1] : 0 ≤ Real.sin α)]
    linarith only [s1, b4, b1, b2]
  · rw [abs_of_nonneg (by linarith only [c2]), abs_of_nonneg (by linarith only [c1, a2])]
    linarith only [c1, a2]

end Mathri.Complex.Rootn
