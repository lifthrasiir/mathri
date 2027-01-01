/-
The cell around zero of `mathri_erff_cr` outside round-to-nearest (`Mathri.Erf.dirFn`): its row is odd,

    c₀ = c₂ = c₄ = c₆ = 0,   c₁, c₃, c₅, c₇ ≈ the coefficients of `erf x/x` in `x²`,

so every partial sum with an odd factor stays within a few `2^-52·|x|` of its value, and the result has the
relative accuracy of the other cells down to the least binary32 (`row0M_spec`), as in
`Mathri.Erf.F32.CR.Estrin.Row0`, with one rounding of twice the size for each FMA. The program does not
take `x = ±0` here.
-/
module

public import Mathri.Erf.F32.CR.Estrin.DirSame
public import Mathri.Erf.F32.CR.Estrin.Row0
import Mathri.F64.Err
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

set_option exponentiation.threshold 2000

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)

/-- `v` is `x·r` within `e·|x|`. -/
private def Od (x : ℝ) (v : Binary64) (r e : ℝ) : Prop := Fin64 v ∧ |val v - x * r| ≤ e * |x|

private theorem η_tiny {x : ℝ} (hx0 : 1 / 2 ^ 149 ≤ |x|) : 2 * η ≤ 1 / 2 ^ 90 * |x| := by
  have h1 : (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) ≤ 1 / 2 ^ 90 * |x| :=
    mul_le_mul_of_nonneg_left hx0 (by norm_num)
  refine le_trans ?_ h1
  rw [show (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) = 2 * (2 ^ 240)⁻¹ by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold η
  rw [show (2 : ℝ) ^ (-1075 : ℤ) = (2 ^ 1075)⁻¹ by rw [zpow_neg]; norm_cast]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem glue {v z r w E z₀ X n t e : ℝ} (h3 : |v - r| ≤ |v - z| + |z - r|)
    (hv : |v - z| ≤ w * |z| + n) (hu : w * |z| ≤ w * ((z₀ + E) * X)) (hn : n ≤ t * X)
    (h0 : |z - r| ≤ E * X) (h4 : (E + w * (z₀ + E) + t) * X ≤ e * X) : |v - r| ≤ e * X := by
  linarith only [h3, hv, hu, hn, h0, h4]

/-- One FMA in any mode: an `x`-free factor times an odd one, plus an odd one. -/
private theorem od_fma (m : Mode) {x A B C a₀ b₀ z₀ ea eb ec E e : ℝ} {a b c v : Binary64}
    (hx0 : 1 / 2 ^ 149 ≤ |x|) (hv : Fin64 v ∧ |val v - (val a * val b + val c)| ≤
      2 * u * |val a * val b + val c| + 2 * η) (_ : m = m) (ha : |val a - A| ≤ ea)
    (hb : |val b - x * B| ≤ eb * |x|) (hc : |val c - x * C| ≤ ec * |x|)
    (hA : |A| ≤ a₀) (hB : |B| ≤ b₀) (hZ : |A * B + C| ≤ z₀)
    (hE : E = a₀ * eb + b₀ * ea + ea * eb + ec)
    (he : E + 2 * u * (z₀ + E) + 1 / 2 ^ 90 ≤ e) : Od x v (A * B + C) e := by
  refine ⟨hv.1, ?_⟩
  have x0 : 0 ≤ |x| := abs_nonneg x
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  have h0 : |val a * val b + val c - x * (A * B + C)| ≤ E * |x| := by
    have e : val a * val b + val c - x * (A * B + C) =
        A * (val b - x * B) + (val a - A) * (x * B) + (val a - A) * (val b - x * B) + (val c - x * C) := by
      ring
    rw [e, hE]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) hc).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have t1 := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
    have t2 := mul_le_mul ha (mul_le_mul_of_nonneg_left hB x0) (by positivity) ea0
    have t3 := mul_le_mul ha hb (abs_nonneg _) ea0
    linarith only [t1, t2, t3]
  have hz : |val a * val b + val c| ≤ (z₀ + E) * |x| := by
    have h1 := abs_sub_abs_le_abs_sub (val a * val b + val c) (x * (A * B + C))
    rw [abs_mul x] at h1
    have h2 := mul_le_mul_of_nonneg_left hZ x0
    linarith only [h1, h2, h0]
  exact glue (abs_sub_le _ _ _) hv.2 (mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * u by norm_num))
    (η_tiny hx0) h0 (mul_le_mul_of_nonneg_right he x0)

private theorem Od.le {x r e : ℝ} {v : Binary64} (h : Od x v r e) (hx : |x| ≤ 1) (he : 0 ≤ e)
    (hr : |r| + e ≤ 8) : |val v| ≤ 8 := by
  have h1 := abs_sub_abs_le_abs_sub (val v) (x * r)
  rw [abs_mul] at h1
  have h2 : |x| * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 : e * |x| ≤ e * 1 := mul_le_mul_of_nonneg_left hx he
  linarith only [h1, h2, h3, h.2, hr]

/-- `x` times a coefficient, plus the word `0`. -/
private theorem od_cf (m : Mode) {x : ℝ} {c a₀ e : ℝ} {h k z : Binary64} (hh : Fin64 h) (hv : val h = x)
    (hx : |x| ≤ 1) (hx0 : 1 / 2 ^ 149 ≤ |x|) (fk : Fin64 k) (vk : val k = c) (hA : |c| ≤ a₀)
    (ha8 : a₀ ≤ 8) (fz : Fin64 z) (vz : val z = 0) (he : 2 * u * a₀ + 1 / 2 ^ 90 ≤ e) :
    Od x (ExecFloat.Binary.fma h k z m) c e := by
  obtain ⟨hf, hr, -⟩ := rm_fma m (A := 1) (B := 8) (C := 0) hh fk fz (by rw [hv]; exact hx)
    (by rw [vk]; exact hA.trans ha8) (by rw [vz, abs_zero]) (by norm_num)
  refine ⟨hf, ?_⟩
  rw [vz, add_zero, hv, vk] at hr
  refine hr.trans ?_
  have h1 := η_tiny hx0
  have h2 : 2 * u * |x * c| ≤ 2 * u * (a₀ * |x|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  rw [← mul_assoc] at h2
  rw [add_mul] at h3
  exact (add_le_add h2 h1).trans h3

/-- The row at zero. -/
abbrev row0W (w1 w3 w5 w7 : ℕ) : List ℕ := [0, w1, 0, w3, 0, w5, 0, w7]

/-- The check of the row at zero: its odd coefficients, against `erf x/x` in `x²`. -/
def row0MOK (w1 w3 w5 w7 N n k : ℕ) : Bool :=
  isFinW w1 && isFinW w3 && isFinW w5 && isFinW w7 && decide (0 < k) &&
    decide (1128 / 1000 ≤ dq w1 ∧ |dq w1| ≤ 1129 / 1000) && decide (|dq w3| ≤ 1 / 2) &&
    decide (|dq w5| ≤ 1 / 2) && decide (|dq w7| ≤ 1 / 2) &&
    decide (erfSmallErr [dq w1, dq w3, dq w5, dq w7] (17 ^ 2 / 2 ^ 20) N n k ≤ 1 / 2 ^ 53)

private theorem abs_lin {a p q a₀ p₀ q₀ : ℝ} (ha : |a| ≤ a₀) (hp : |p| ≤ p₀) (hq : |q| ≤ q₀) :
    |a * p + q| ≤ a₀ * p₀ + q₀ := by
  refine (abs_add_le _ _).trans (add_le_add ?_ hq)
  rw [abs_mul]; exact mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha)

set_option maxHeartbeats 400000 in
/-- **The row at zero**, in any mode: relative accuracy `2^-50`. -/
theorem row0M_spec (m : Mode) {w1 w3 w5 w7 N n k : ℕ} (hok : row0MOK w1 w3 w5 w7 N n k = true)
    {h : Binary64} (hf : Fin64 h) (h0 : 1 / 2 ^ 149 ≤ |val h|) (h1 : |val h| ≤ 17 / 1024) :
    Fin64 (Tr.est8.fltFM m h (row0W w1 w3 w5 w7)) ∧
      |val (Tr.est8.fltFM m h (row0W w1 w3 w5 w7)) - erf (val h)| ≤ erfB * |erf (val h)| := by
  simp only [row0MOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d3⟩, d5⟩, d7⟩, hm⟩, b1, b1'⟩, b3⟩, b5⟩, b7⟩, hE⟩ := hok
  obtain ⟨f1, v1⟩ := of_decodes (decodes_dq d1)
  obtain ⟨f3, v3⟩ := of_decodes (decodes_dq d3)
  obtain ⟨f5, v5⟩ := of_decodes (decodes_dq d5)
  obtain ⟨f7, v7⟩ := of_decodes (decodes_dq d7)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at vz
  have cb : ∀ {q r : ℚ}, |q| ≤ r → |(q : ℝ)| ≤ (r : ℝ) := fun h => by exact_mod_cast h
  have b1r : (1128 / 1000 : ℝ) ≤ dq w1 := by
    have := (Rat.cast_le (K := ℝ)).2 b1; push_cast at this; exact this
  replace b1' := cb b1'; replace b3 := cb b3; replace b5 := cb b5; replace b7 := cb b7
  push_cast at b1' b3 b5 b7
  set x := val h with hxd
  have hx1 : |x| ≤ 1 := h1.trans (by norm_num)
  have hxn : x ≠ 0 := by
    intro e; rw [e, abs_zero] at h0; norm_num at h0
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
  -- the powers
  have ha2 : |x * x| ≤ 1 / 3000 := by
    rw [abs_mul]; calc |x| * |x| ≤ 17 / 1024 * (17 / 1024) := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 3000 := by norm_num
  obtain ⟨p2f, p2e, -⟩ := rm_mul m hf hf h1 h1 (by norm_num)
  set H2 := ExecFloat.Binary.mul h h m with hH2
  have p2 : |val H2 - x * x| ≤ 1 / 2 ^ 63 := by
    refine p2e.trans ?_
    have := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2 * u by norm_num)
    rw [hu] at this ⊢; linarith only [this, hη]
  have p2a : |val H2| ≤ 1 / 2000 := by
    have := abs_sub_abs_le_abs_sub (val H2) (x * x)
    linarith only [this, p2, ha2]
  obtain ⟨p4f, p4e, -⟩ := rm_mul m p2f p2f p2a p2a (by norm_num)
  set H4 := ExecFloat.Binary.mul H2 H2 m with hH4
  have ha4 : |x * x * (x * x)| ≤ 1 / 9000000 := by
    rw [abs_mul]
    calc |x * x| * |x * x| ≤ 1 / 3000 * (1 / 3000) := mul_le_mul ha2 ha2 (abs_nonneg _) (by norm_num)
      _ = 1 / 9000000 := by norm_num
  have p4 : |val H4 - x * x * (x * x)| ≤ 1 / 2 ^ 70 := by
    have q1 : |val H2 * val H2 - x * x * (x * x)| ≤ 1 / 2 ^ 72 := by
      have e : val H2 * val H2 - x * x * (x * x) = (val H2 - x * x) * (val H2 + x * x) := by ring
      rw [e, abs_mul]
      have q2 : |val H2 + x * x| ≤ 1 / 1000 := by
        refine (abs_add_le _ _).trans ?_; linarith only [p2a, ha2]
      refine (mul_le_mul p2 q2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q3 : 2 * u * |val H2 * val H2| ≤ 2 * u * (1 / 4000000) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [abs_mul]
      exact (mul_le_mul p2a p2a (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have := abs_sub_le (val H4) (val H2 * val H2) (x * x * (x * x))
    rw [hu] at q3 p4e
    linarith only [this, p4e, q1, q3, hη]
  have p4a : |val H4| ≤ 8 := by
    have := abs_sub_abs_le_abs_sub (val H4) (x * x * (x * x))
    linarith only [this, p4, ha4]
  -- the partial sums
  have o1 := od_cf m (e := 113 / 100 / 2 ^ 52) hf rfl hx1 h0 f1 v1 b1' (by norm_num) fz vz
    (by rw [hu]; norm_num)
  have o3 := od_cf m (e := 51 / 100 / 2 ^ 52) hf rfl hx1 h0 f3 v3 b3 (by norm_num) fz vz
    (by rw [hu]; norm_num)
  have o5 := od_cf m (e := 51 / 100 / 2 ^ 52) hf rfl hx1 h0 f5 v5 b5 (by norm_num) fz vz
    (by rw [hu]; norm_num)
  have o7 := od_cf m (e := 51 / 100 / 2 ^ 52) hf rfl hx1 h0 f7 v7 b7 (by norm_num) fz vz
    (by rw [hu]; norm_num)
  have le1 : ∀ {r e r₀ : ℝ} {v : Binary64}, Od x v r e → |r| ≤ r₀ → r₀ ≤ 4 → 0 ≤ e → e ≤ 1 →
      |val v| ≤ 8 := fun o hr hr0 h0 h1 => o.le hx1 h0 (by linarith only [hr, hr0, h1])
  have l1 := le1 o1 b1' (by norm_num) (by positivity) (by norm_num)
  have l3 := le1 o3 b3 (by norm_num) (by positivity) (by norm_num)
  have l5 := le1 o5 b5 (by norm_num) (by positivity) (by norm_num)
  have l7 := le1 o7 b7 (by norm_num) (by positivity) (by norm_num)
  have hlo := abs_lin ha2 b3 b1'
  have hhi := abs_lin ha2 b7 b5
  obtain ⟨r1, r2, -⟩ := rm_fma m p2f o3.1 o1.1 (p2a.trans (by norm_num : (1 : ℝ) / 2000 ≤ 8)) l3 l1 (by norm_num)
  have lo := od_fma m (e := 228 / 100 / 2 ^ 52) h0 ⟨r1, r2⟩ rfl p2 o3.2 o1.2 ha2 b3 hlo rfl
    (by rw [hu]; norm_num)
  obtain ⟨r1, r2, -⟩ := rm_fma m p2f o7.1 o5.1 (p2a.trans (by norm_num : (1 : ℝ) / 2000 ≤ 8)) l7 l5 (by norm_num)
  have hi := od_fma m (e := 110 / 100 / 2 ^ 52) h0 ⟨r1, r2⟩ rfl p2 o7.2 o5.2 ha2 b7 hhi rfl
    (by rw [hu]; norm_num)
  obtain ⟨r1, r2, -⟩ := rm_fma m p4f hi.1 lo.1 p4a
    (le1 hi hhi (by norm_num) (by positivity) (by norm_num))
    (le1 lo hlo (by norm_num) (by positivity) (by norm_num)) (by norm_num)
  have y := od_fma m (e := 343 / 100 / 2 ^ 52) h0 ⟨r1, r2⟩ rfl p4 hi.2 lo.2 ha4 hhi
    (abs_lin ha4 hhi hlo) rfl (by rw [hu]; norm_num)
  obtain ⟨yf, ye⟩ := y
  have key := erf_quot (N := N) (n := n) (qs := [dq w1, dq w3, dq w5, dq w7]) (W := 17 ^ 2 / 2 ^ 20) hm hxn
    (by push_cast; rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) h1 2).trans (by norm_num))
  have hEr : ((erfSmallErr [dq w1, dq w3, dq w5, dq w7] (17 ^ 2 / 2 ^ 20) N n k : ℚ) : ℝ) ≤ 1 / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this ⊢; exact this
  have key' := key.trans (mul_le_mul_of_nonneg_right hEr (abs_nonneg x))
  set Q := x * x * (x * x) * (x * x * (dq w7 : ℝ) + dq w5) + (x * x * (dq w3 : ℝ) + dq w1) with hQ
  have hpv : pv [dq w1, dq w3, dq w5, dq w7] (x ^ 2) = Q := by
    simp only [pv_cons, pv_nil, hQ]; ring
  rw [hpv] at key'
  refine ⟨yf, ?_⟩
  -- `|erf x| ≥ 1.12·|x|`
  have hQ1 : 1125 / 1000 ≤ Q := by
    have q1 := (abs_le.1 (abs_lin ha4 hhi (le_refl |(0 : ℝ)|))).1
    have q2 := (abs_le.1 (abs_lin ha2 b3 (le_refl |(0 : ℝ)|))).1
    rw [abs_zero, add_zero] at q1 q2
    rw [hQ]; linarith only [q1, q2, b1r]
  have x0 : 0 ≤ |x| := abs_nonneg x
  have hlow : 112 / 100 * |x| ≤ |erf x| := by
    have q1 := abs_sub_abs_le_abs_sub (x * Q) (erf x)
    rw [abs_mul, abs_of_pos (by linarith only [hQ1] : 0 < Q)] at q1
    have q2 := mul_le_mul_of_nonneg_left hQ1 x0
    linarith only [q1, q2, key', x0]
  have hB : (erfB : ℝ) = 4 / 2 ^ 52 := by unfold erfB; push_cast; norm_num
  have h3 := abs_sub_le (val (Tr.est8.fltFM m h (row0W w1 w3 w5 w7))) (x * Q) (erf x)
  have ye' : |val (Tr.est8.fltFM m h (row0W w1 w3 w5 w7)) - x * Q| ≤ 343 / 100 / 2 ^ 52 * |x| := ye
  rw [hB]
  linarith only [h3, ye', key', hlow, x0]

end Mathri.Erf
