/-
The cell around zero of `erff`'s Estrin program (`Mathri.Erf.estFn`): its row is odd but for signs,

    c₀ = c₄ = -0,   c₂ = c₆ = -2^-1000,   c₁, c₃, c₅, c₇ ≈ the coefficients of `erf x/x` in `x²`,

so every partial sum with an odd factor stays within a few `u·|x|` of its value, and the result has
the relative accuracy of the other cells down to the least binary32 (`row0_spec`). The even
coefficients only make `erff (-0) = -0`.
-/
module

public import Mathri.Erf.Estrin
public import Mathri.Real.Erf
import Mathri.F64.Err
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

set_option exponentiation.threshold 2000

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- `v` is `x·r` within `e·|x|`. -/
private def Od (x : ℝ) (v : Binary64) (r e : ℝ) : Prop := Fin64 v ∧ |val v - x * r| ≤ e * |x|

private theorem glue {v z r w E z₀ X n t e : ℝ} (h3 : |v - r| ≤ |v - z| + |z - r|)
    (hv : |v - z| ≤ w * |z| + n) (hu : w * |z| ≤ w * ((z₀ + E) * X)) (hn : n ≤ t * X)
    (h0 : |z - r| ≤ E * X) (h4 : (E + w * (z₀ + E) + t) * X ≤ e * X) : |v - r| ≤ e * X := by
  linarith only [h3, hv, hu, hn, h0, h4]

private theorem od_core {x A B C a₀ b₀ z₀ ea eb ec e a b c v : ℝ} (hx0 : 1 / 2 ^ 149 ≤ |x|)
    (hv : |v - (a * b + c)| ≤ u * |a * b + c| + η) (ha : |a - A| ≤ ea) (hb : |b - x * B| ≤ eb * |x|)
    (hc : |c - x * C| ≤ ec * |x|) (hA : |A| ≤ a₀) (hB : |B| ≤ b₀) (hZ : |A * B + C| ≤ z₀)
    (he : a₀ * eb + b₀ * ea + ea * eb + ec + u * (z₀ + (a₀ * eb + b₀ * ea + ea * eb + ec)) +
      1 / 2 ^ 90 ≤ e) : |v - x * (A * B + C)| ≤ e * |x| := by
  have x0 : 0 ≤ |x| := abs_nonneg x
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  set E := a₀ * eb + b₀ * ea + ea * eb + ec with hE
  have h0 : |a * b + c - x * (A * B + C)| ≤ E * |x| := by
    have e : a * b + c - x * (A * B + C) =
        A * (b - x * B) + (a - A) * (x * B) + (a - A) * (b - x * B) + (c - x * C) := by ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have t1 := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
    have t2 := mul_le_mul ha (mul_le_mul_of_nonneg_left hB x0) (by positivity) ea0
    have t3 := mul_le_mul ha hb (abs_nonneg _) ea0
    rw [hE]; linarith only [t1, t2, t3, hc]
  have hz : |a * b + c| ≤ (z₀ + E) * |x| := by
    have h1 := abs_sub_abs_le_abs_sub (a * b + c) (x * (A * B + C))
    rw [abs_mul x] at h1
    have h2 := mul_le_mul_of_nonneg_left hZ x0
    linarith only [h1, h2, h0]
  have hη : η ≤ 1 / 2 ^ 90 * |x| := by
    have h1 : (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) ≤ 1 / 2 ^ 90 * |x| :=
      mul_le_mul_of_nonneg_left hx0 (by norm_num)
    refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) = (2 ^ 239)⁻¹ by norm_num]
    unfold η
    rw [show (2 : ℝ) ^ (-1075 : ℤ) = (2 ^ 1075)⁻¹ by rw [zpow_neg]; norm_cast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hu := mul_le_mul_of_nonneg_left hz (show 0 ≤ u by norm_num)
  have h3 := abs_sub_le v (a * b + c) (x * (A * B + C))
  have h4 := mul_le_mul_of_nonneg_right he x0
  exact glue h3 hv hu hη h0 h4

private theorem Od.le {x r e : ℝ} {v : Binary64} (h : Od x v r e) (hx : |x| ≤ 1) (he : 0 ≤ e)
    (hr : |r| + e ≤ 8) : |val v| ≤ 8 := by
  have h1 := abs_sub_abs_le_abs_sub (val v) (x * r)
  rw [abs_mul] at h1
  have h2 : |x| * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 : e * |x| ≤ e * 1 := mul_le_mul_of_nonneg_left hx he
  linarith only [h1, h2, h3, h.2, hr]

/-- `x`-free factor times an odd one, plus an odd one. -/
private theorem od_fma {x A B C a₀ b₀ z₀ ea eb ec e : ℝ} {a b c : Binary64}
    (hx0 : 1 / 2 ^ 149 ≤ |x|) (fa : Fin64 a) (ha : |val a - A| ≤ ea) (va : |val a| ≤ 8)
    (hb : Od x b B eb) (vb : |val b| ≤ 8) (hc : Od x c C ec) (vc : |val c| ≤ 8)
    (hA : |A| ≤ a₀) (hB : |B| ≤ b₀) (hZ : |A * B + C| ≤ z₀)
    (he : a₀ * eb + b₀ * ea + ea * eb + ec + u * (z₀ + (a₀ * eb + b₀ * ea + ea * eb + ec)) +
      1 / 2 ^ 90 ≤ e) : Od x (ExecFloat.Binary.fma a b c) (A * B + C) e := by
  obtain ⟨hf, hr, -⟩ := rn_fma fa hb.1 hc.1 va vb vc (by norm_num)
  exact ⟨hf, od_core hx0 hr ha hb.2 hc.2 hA hB hZ he⟩

/-- `x` times a coefficient, plus an odd term. -/
private theorem od_cf {x : ℝ} {c a₀ e ec : ℝ} {h k z : Binary64} (hh : Fin64 h) (hv : val h = x)
    (hx : |x| ≤ 1) (hx0 : 1 / 2 ^ 149 ≤ |x|) (fk : Fin64 k) (vk : val k = c) (hA : |c| ≤ a₀)
    (ha8 : a₀ ≤ 8) (hz : Od x z 0 ec) (vz : |val z| ≤ 8)
    (he : ec + u * (a₀ + ec) + 1 / 2 ^ 90 ≤ e) : Od x (ExecFloat.Binary.fma h k z) c e := by
  obtain ⟨hf, hr, -⟩ := rn_fma (A := 1) (B := 8) (C := 8) hh fk hz.1 (by rw [hv]; exact hx)
    (by rw [vk]; exact hA.trans ha8) vz (by norm_num)
  refine ⟨hf, ?_⟩
  rw [mul_comm (val h)] at hr
  have := od_core (x := x) (A := c) (B := 1) (C := 0) (a₀ := a₀) (b₀ := 1) (z₀ := a₀) (ea := 0)
    (eb := 0) (ec := ec) (e := e) hx0 hr (by rw [vk]; simp) (by rw [hv]; simp) hz.2 hA (by simp)
    (by simpa using hA) (by linarith only [he])
  simpa using this

/-- The words of `-0` and `-2^-1000`. -/
def wNZ : ℕ := 0x8000000000000000
def wNT : ℕ := 0x8170000000000000

/-- The check of the row at zero: its odd coefficients, against `erf x/x` in `x²`. -/
def row0OK (w1 w3 w5 w7 N n m : ℕ) : Bool :=
  isFinW w1 && isFinW w3 && isFinW w5 && isFinW w7 && decide (0 < m) &&
    decide (1 ≤ dq w1 ∧ |dq w1| ≤ 5 / 4) && decide (|dq w3| ≤ 1 / 2) && decide (|dq w5| ≤ 1 / 2) &&
    decide (|dq w7| ≤ 1 / 2) &&
    decide (erfSmallErr [dq w1, dq w3, dq w5, dq w7] (1 / 1024) N n m ≤ 1 / 2 ^ 52)

private theorem abs_lin {a p q a₀ p₀ q₀ : ℝ} (ha : |a| ≤ a₀) (hp : |p| ≤ p₀) (hq : |q| ≤ q₀) :
    |a * p + q| ≤ a₀ * p₀ + q₀ := by
  refine (abs_add_le _ _).trans (add_le_add ?_ hq)
  rw [abs_mul]; exact mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `erf` near zero, of both signs. -/
private theorem erf_quot {qs : List ℚ} {W : ℚ} {N n m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ≠ 0)
    (hW : x ^ 2 ≤ W) : |x * pv qs (x ^ 2) - erf x| ≤ erfSmallErr qs W N n m * |x| := by
  have h := abs_sub_erf_div_le (qs := qs) (N := N) (n := n) hm (abs_pos.2 hx) (by rwa [sq_abs])
  rw [sq_abs] at h
  have e : erf |x| / |x| = erf x / x := by
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    rw [erf_neg, neg_div_neg_eq]
  rw [e] at h
  have : x * pv qs (x ^ 2) - erf x = (pv qs (x ^ 2) - erf x / x) * x := by field_simp
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

set_option maxHeartbeats 400000 in
/-- **The row at zero**: relative accuracy `2^-50`. -/
theorem row0_spec {w1 w3 w5 w7 N n m : ℕ} (hok : row0OK w1 w3 w5 w7 N n m = true) {h : Binary64}
    (hf : Fin64 h) (h0 : 1 / 2 ^ 149 ≤ |val h|) (h1 : |val h| ≤ 1 / 32) :
    Fin64 (Tr.est8.flt h [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7]) ∧
      |val (Tr.est8.flt h [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7]) - erf (val h)| ≤
        erfB * |erf (val h)| := by
  simp only [row0OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d3⟩, d5⟩, d7⟩, hm⟩, b1, b1'⟩, b3⟩, b5⟩, b7⟩, hE⟩ := hok
  obtain ⟨f1, v1⟩ := of_decodes (decodes_dq d1)
  obtain ⟨f3, v3⟩ := of_decodes (decodes_dq d3)
  obtain ⟨f5, v5⟩ := of_decodes (decodes_dq d5)
  obtain ⟨f7, v7⟩ := of_decodes (decodes_dq d7)
  obtain ⟨fz, vz⟩ := of_decodes (w := wNZ) (q := 0) (by decide +kernel)
  obtain ⟨ft, vt⟩ := of_decodes (w := wNT) (q := -(1 / 2 ^ 1000)) (by decide +kernel)
  have cb : ∀ {q r : ℚ}, |q| ≤ r → |(q : ℝ)| ≤ (r : ℝ) := fun h => by exact_mod_cast h
  have b1r : (1 : ℝ) ≤ dq w1 := by exact_mod_cast b1
  replace b1' := cb b1'; replace b3 := cb b3; replace b5 := cb b5; replace b7 := cb b7
  push_cast at b1' b3 b5 b7
  set x := val h with hxd
  have hx1 : |x| ≤ 1 := h1.trans (by norm_num)
  have hxn : x ≠ 0 := by
    intro e; rw [e, abs_zero] at h0; norm_num at h0
  have hu := u_val
  -- the powers
  have ha2 : |x * x| ≤ 1 / 1024 := by
    rw [abs_mul]; calc |x| * |x| ≤ 1 / 32 * (1 / 32) := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 1024 := by norm_num
  obtain ⟨p2f, p2e, -⟩ := rn_mul hf hf h1 h1 (by norm_num)
  have p2 : |val (h * h) - x * x| ≤ 1 / 2 ^ 62 := by
    refine p2e.trans ?_
    have := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ u by norm_num)
    have hη := η_le
    rw [hu] at this ⊢; linarith only [this, hη]
  have p2a : |val (h * h)| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val (h * h)) (x * x)
    linarith only [this, p2, ha2]
  obtain ⟨p4f, p4e, -⟩ := rn_mul p2f p2f p2a p2a (by norm_num)
  have ha4 : |x * x * (x * x)| ≤ 1 / 2 ^ 20 := by
    rw [abs_mul]
    calc |x * x| * |x * x| ≤ 1 / 1024 * (1 / 1024) := mul_le_mul ha2 ha2 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 20 := by norm_num
  have p4 : |val (h * h * (h * h)) - x * x * (x * x)| ≤ 1 / 2 ^ 69 := by
    have q1 : |val (h * h) * val (h * h) - x * x * (x * x)| ≤ 1 / 2 ^ 71 + 1 / 2 ^ 72 := by
      have e : val (h * h) * val (h * h) - x * x * (x * x) =
          (val (h * h) - x * x) * (val (h * h) + x * x) := by ring
      rw [e, abs_mul]
      have q2 : |val (h * h) + x * x| ≤ 1 / 500 + 1 / 5000 := by
        refine (abs_add_le _ _).trans ?_; linarith only [p2a, ha2]
      refine (mul_le_mul p2 q2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q3 : u * |val (h * h) * val (h * h)| ≤ u * (1 / 1000000) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [abs_mul]
      exact (mul_le_mul p2a p2a (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hη := η_le
    have := abs_sub_le (val (h * h * (h * h))) (val (h * h) * val (h * h)) (x * x * (x * x))
    rw [hu] at q3 p4e
    linarith only [this, p4e, q1, q3, hη]
  have p4a : |val (h * h * (h * h))| ≤ 8 := by
    have := abs_sub_abs_le_abs_sub (val (h * h * (h * h))) (x * x * (x * x))
    linarith only [this, p4, ha4]
  -- the leaves
  have oz : Od x (f64w wNZ) 0 0 := ⟨fz, by unfold f64w; rw [vz]; simp⟩
  have ot : Od x (f64w wNT) 0 (1 / 2 ^ 90) := by
    refine ⟨ft, ?_⟩
    unfold f64w; rw [vt]; push_cast
    rw [mul_zero, sub_zero, abs_neg, abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) ≤ 1 / 2 ^ 90 * |x| :=
      mul_le_mul_of_nonneg_left h0 (by norm_num)
    refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) = 1 / 2 ^ 239 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have z8 : |val (f64w wNZ)| ≤ 8 := oz.le hx1 le_rfl (by simp)
  have t8 : |val (f64w wNT)| ≤ 8 := ot.le hx1 (by positivity) (by norm_num)
  -- the partial sums
  have o1 := od_cf (e := 13 / 10 / 2 ^ 53) hf rfl hx1 h0 f1 v1 b1' (by norm_num) oz z8
    (by rw [hu]; norm_num)
  have o3 := od_cf (e := 6 / 10 / 2 ^ 53) hf rfl hx1 h0 f3 v3 b3 (by norm_num) ot t8
    (by rw [hu]; norm_num)
  have o5 := od_cf (e := 6 / 10 / 2 ^ 53) hf rfl hx1 h0 f5 v5 b5 (by norm_num) oz z8
    (by rw [hu]; norm_num)
  have o7 := od_cf (e := 6 / 10 / 2 ^ 53) hf rfl hx1 h0 f7 v7 b7 (by norm_num) ot t8
    (by rw [hu]; norm_num)
  have le1 : ∀ {r e r₀ : ℝ} {v : Binary64}, Od x v r e → |r| ≤ r₀ → r₀ ≤ 4 → 0 ≤ e → e ≤ 1 →
      |val v| ≤ 8 := fun o hr hr0 h0 h1 => o.le hx1 h0 (by linarith only [hr, hr0, h1])
  have lo := od_fma (e := 27 / 10 / 2 ^ 53) h0 p2f p2 (p2a.trans (by norm_num)) o3
    (le1 o3 b3 (by norm_num) (by positivity) (by norm_num)) o1
    (le1 o1 b1' (by norm_num) (by positivity) (by norm_num)) ha2 b3 (abs_lin ha2 b3 b1')
    (by rw [hu]; norm_num)
  have hi := od_fma (e := 2 / 2 ^ 53) h0 p2f p2 (p2a.trans (by norm_num)) o7
    (le1 o7 b7 (by norm_num) (by positivity) (by norm_num)) o5
    (le1 o5 b5 (by norm_num) (by positivity) (by norm_num)) ha2 b7 (abs_lin ha2 b7 b5)
    (by rw [hu]; norm_num)
  have hlo := abs_lin ha2 b3 b1'
  have hhi := abs_lin ha2 b7 b5
  have y := od_fma (e := 4 / 2 ^ 53) h0 p4f p4 p4a hi
    (le1 hi hhi (by norm_num) (by positivity) (by norm_num)) lo
    (le1 lo hlo (by norm_num) (by positivity) (by norm_num)) ha4 hhi (abs_lin ha4 hhi hlo)
    (by rw [hu]; norm_num)
  obtain ⟨yf, ye⟩ := y
  have key := erf_quot (N := N) (n := n) (qs := [dq w1, dq w3, dq w5, dq w7]) (W := 1 / 1024) hm hxn
    (by push_cast; rw [sq]; exact (le_abs_self _).trans ha2)
  have hEr : ((erfSmallErr [dq w1, dq w3, dq w5, dq w7] (1 / 1024) N n m : ℚ) : ℝ) ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this ⊢; exact this
  have key' := key.trans (mul_le_mul_of_nonneg_right hEr (abs_nonneg x))
  set Q := x * x * (x * x) * (x * x * (dq w7 : ℝ) + dq w5) + (x * x * (dq w3 : ℝ) + dq w1) with hQ
  have hpv : pv [dq w1, dq w3, dq w5, dq w7] (x ^ 2) = Q := by
    simp only [pv_cons, pv_nil, hQ]; ring
  rw [hpv] at key'
  refine ⟨yf, ?_⟩
  -- `|erf x| ≥ 0.99·|x|`
  have hQ1 : 995 / 1000 ≤ Q := by
    have q1 := (abs_le.1 (abs_lin ha4 hhi (le_refl |(0 : ℝ)|))).1
    have q2 := (abs_le.1 (abs_lin ha2 b3 (le_refl |(0 : ℝ)|))).1
    rw [abs_zero, add_zero] at q1 q2
    rw [hQ]; linarith only [q1, q2, b1r]
  have x0 : 0 ≤ |x| := abs_nonneg x
  have hlow : 99 / 100 * |x| ≤ |erf x| := by
    have q1 := abs_sub_abs_le_abs_sub (x * Q) (erf x)
    rw [abs_mul, abs_of_pos (by linarith only [hQ1] : 0 < Q)] at q1
    have q2 := mul_le_mul_of_nonneg_left hQ1 x0
    linarith only [q1, q2, key', x0]
  have hB : (erfB : ℝ) = 8 / 2 ^ 53 := by unfold erfB; push_cast; norm_num
  have h3 := abs_sub_le (val (Tr.est8.flt h [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7])) (x * Q) (erf x)
  have ye' : |val (Tr.est8.flt h [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7]) - x * Q| ≤ 4 / 2 ^ 53 * |x| := ye
  rw [hB]
  linarith only [h3, ye', key', hlow, x0]

end Mathri.Erf
