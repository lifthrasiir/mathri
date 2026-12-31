/-
The last step over the reals: a computed quotient near the true one gives the root (`root_exp`), and the final rounding stays within 4 ulp (`round_close`).
-/
module

public import Mathri.Special.GammaIncInv.Series
public import Mathri.F64.Result
public import Mathri.Special.F64.NearU
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The size of the local scale of `log x`. -/
noncomputable def scS (a x G : ℝ) : ℝ := max (max |G| |a - x - G|) √(x + 1)

theorem scS_spec {a x G : ℝ} (x0 : 0 < x) : 1 ≤ scS a x G ∧ |G| ≤ scS a x G ∧ |a - x - G| ≤ scS a x G ∧ x + 1 ≤ scS a x G ^ 2 := by
  have h4 : √(x + 1) ≤ scS a x G := le_max_right _ _
  have h1 : 1 ≤ √(x + 1) := Real.one_le_sqrt.2 (by linarith only [x0])
  refine ⟨h1.trans h4, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  rw [← Real.sq_sqrt (show 0 ≤ x + 1 by linarith only [x0])]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2

/-- The polynomial hardly stretches. -/
theorem invS_lip {G H X S u w : ℝ} (S1 : 1 ≤ S) (hG : |G| ≤ S) (hH : |H| ≤ S) (x0 : 0 ≤ X) (hX : X ≤ S ^ 2) (hu : |u| * S ≤ 1 / 3984) (hw : |w| * S ≤ 1 / 3984) :
    |invS G H X u - invS G H X w| ≤ 1001 / 1000 * |u - w| := by
  have S0 : 0 < S := by linarith only [S1]
  have hX' : |X| ≤ S ^ 2 := by rwa [abs_of_nonneg x0]
  have p : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have P3b : |P3 G H X| ≤ 4 * S ^ 2 := by
    have a1 := abs_le.1 (p hG hH); have a2 := abs_le.1 (p hH hH); have a3 := abs_le.1 hX'
    unfold P3; exact abs_le.2 ⟨by linarith only [a1.1, a2.1, a3.1], by linarith only [a1.2, a2.2, a3.2]⟩
  have S23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ S1 (by norm_num)
  have P4b : |P4 G H X| ≤ 22 * S ^ 3 := by
    have a1 := abs_le.1 (p hG (p hH hH)); have a2 := abs_le.1 (p hG hX'); have a3 := abs_le.1 (p hG (p hG hH)); have a4 := abs_le.1 (p hH hX')
    have a5 := abs_le.1 (p hH (p hH hH)); have a6 := abs_le.1 hX'
    unfold P4; exact abs_le.2 ⟨by linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, S23], by linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.2, S23]⟩
  have e : invS G H X u - invS G H X w = (u - w) * (1 - H * (u + w) / 2 + P3 G H X * (u * u + u * w + w * w) / 6 + P4 G H X * (u * (u * u) + u * (u * w) + u * (w * w) + w * (w * w)) / 24) := by
    unfold invS; ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hu' : |u| ≤ 1 / 3984 / S := by rwa [le_div_iff₀ S0]
  have hw' : |w| ≤ 1 / 3984 / S := by rwa [le_div_iff₀ S0]
  set d := 1 / 3984 / S with hd
  have dS : d * S = 1 / 3984 := by rw [hd]; field_simp
  have t1 := p hH ((abs_add_le _ _).trans (add_le_add hu' hw'))
  have t2 := p P3b ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p hu' hu') (p hu' hw'))) (p hw' hw')))
  have t3 := p P4b ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p hu' (p hu' hu')) (p hu' (p hu' hw')))) (p hu' (p hw' hw')))) (p hw' (p hw' hw'))))
  have e1 : S * (d + d) = 2 * (d * S) := by ring
  have e2 : 4 * S ^ 2 * (d * d + d * d + d * d) = 12 * (d * S) ^ 2 := by ring
  have e3 : 22 * S ^ 3 * (d * (d * d) + d * (d * d) + d * (d * d) + d * (d * d)) = 88 * (d * S) ^ 3 := by ring
  rw [e1, dS] at t1; rw [e2, dS] at t2; rw [e3, dS] at t3
  have t1 := abs_le.1 t1; have t2 := abs_le.1 t2; have t3 := abs_le.1 t3
  norm_num at t1 t2 t3
  exact abs_le.2 ⟨by linarith only [t1.2, t2.1, t3.1], by linarith only [t1.1, t2.2, t3.2]⟩

/-- **The root from an approximate quotient** `U` for `w = L/G`: `x e^t`, `t` the polynomial at `U`, against `x e^r`. -/
theorem LFlow.root_exp {a x : ℝ} {f g : ℝ → ℝ} (F : LFlow a x f g) {U w r e : ℝ} (hU : |U| * scS a x (g 0) ≤ 1 / 4000) (hUw : |U - w| ≤ e) (he : e * scS a x (g 0) ≤ 1 / 2 ^ 20)
    (e1 : e ≤ 3 / 2 ^ 53) (hr : f r = f 0 + w * g 0) :
    |invS (g 0) (a - x - g 0) x U| ≤ 1 / 3900 ∧ |r| ≤ 1 / 3900 ∧
      |Real.exp (invS (g 0) (a - x - g 0) x U) - Real.exp r| ≤ (10013 / 10000 * e + 73 / 1000 / 2 ^ 53) * Real.exp r := by
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := a) (G := g 0) F.x0
  set S := scS a x (g 0) with hS
  have S0 : 0 < S := by linarith only [S1]
  have hw : |w| * S ≤ 1 / 3984 := by
    have h1 := abs_sub_abs_le_abs_sub w U
    rw [abs_sub_comm] at h1
    have := mul_le_mul_of_nonneg_right (show |w| ≤ |U| + e by linarith only [h1, hUw]) S0.le
    refine this.trans ?_
    rw [add_mul]; refine (add_le_add hU he).trans (by norm_num)
  have w1 : |w| ≤ 1 / 3984 := by have := mul_le_mul_of_nonneg_left S1 (abs_nonneg w); linarith only [this, hw]
  obtain ⟨r1, r2⟩ := F.series s3 S0 s1 s2 (hw.trans (by norm_num)) hr
  have lip := invS_lip S1 s1 s2 F.x0.le (by linarith only [s3]) (hU.trans (by norm_num)) hw
  have small : 8 * S ^ 4 * |w| ^ 5 ≤ 72 / 1000 / 2 ^ 53 := by
    calc 8 * S ^ 4 * |w| ^ 5 = 8 * (|w| * S) ^ 4 * |w| := by ring
      _ ≤ 8 * (1 / 3984) ^ 4 * (1 / 3984) := by
        have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg w) S0.le) hw 4
        exact mul_le_mul (by linarith only [this]) w1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  set T := invS (g 0) (a - x - g 0) x U with hT
  have hTr : |T - r| ≤ 1001 / 1000 * e + 72 / 1000 / 2 ^ 53 := by
    have := abs_add_le (T - invS (g 0) (a - x - g 0) x w) (invS (g 0) (a - x - g 0) x w - r)
    rw [sub_add_sub_cancel] at this
    rw [abs_sub_comm r] at r2
    linarith only [this, lip, r2, small, hUw]
  have e0 : 0 ≤ e := (abs_nonneg _).trans hUw
  have hr' : |r| ≤ 1 / 3960 := by linarith only [r1, w1]
  refine ⟨?_, hr'.trans (by norm_num), ?_⟩
  · have := abs_sub_abs_le_abs_sub T r
    linarith only [this, hTr, hr', e1]
  · have k : Real.exp T - Real.exp r = (Real.exp (T - r) - 1) * Real.exp r := by rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
    rw [k, abs_mul, abs_of_pos (Real.exp_pos r)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos r).le
    have q : |T - r| ≤ 4 / 2 ^ 53 := by linarith only [hTr, e1]
    have b := Real.abs_exp_sub_one_sub_id_le (x := T - r) (q.trans (by norm_num))
    have c : (T - r) ^ 2 ≤ 1 / 10 ^ 5 * |T - r| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (q.trans (by norm_num)) (abs_nonneg _)
    have d := abs_add_le (Real.exp (T - r) - 1 - (T - r)) (T - r)
    rw [sub_add_cancel] at d
    linarith only [b, c, d, hTr, e0]

/-- The rounding at the end. -/
theorem round_close {Y z : ℝ} (Y0 : 0 < Y) (h : |z - Y| ≤ 3 / 2 ^ 53 * Y) : |Model.roundAt fmt z - Y| ≤ 4 * ulp Y := by
  have h1 : |z - Y| ≤ 3 * ulp Y := by
    have := ulp_ge Y
    rw [abs_of_pos Y0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
    linarith only [this, h]
  have h2 : |Model.roundAt fmt z - z| ≤ ulp z / 2 := by
    have := Model.abs_roundAt_sub_le fmt z
    exact this
  have h3 : ulp z ≤ 2 * ulp Y := ulp_le_two (by
    have := abs_sub_abs_le_abs_sub z Y; rw [abs_of_pos Y0] at *; linarith only [this, h, Y0])
  have := abs_add_le (Model.roundAt fmt z - z) (z - Y)
  rw [sub_add_sub_cancel] at this
  linarith only [this, h1, h2, h3]

end Mathri.Special.GammaIncInv
