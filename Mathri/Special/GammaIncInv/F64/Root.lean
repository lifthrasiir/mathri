/-
Where the roots lie, for the assembly of the binary64 inverses: the bound of the slope (`slp_le`), of the root (`root_le`), and that the
root is next to a large `a` (`root_near`).
-/
module

public import Mathri.Special.GammaIncInv.SlopeR
import Mathri.Special.GammaIncInv.Exist
import Mathri.Special.GammaIncInv.Over
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.TinyA
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.TemBud
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open FloatLib.Numerics Mathri.Special.GammaInc

set_option exponentiation.threshold 2000

/-- The slope is at most `a + x + 1`. -/
theorem slp_le (c : Bool) {a x : ℝ} (a0 : 0 < a) (x0 : 0 < x) : |slp c a x| ≤ a + x + 1 := by
  have P := pqR_pos c a0 x0
  rw [abs_slp c a0 x0, div_le_iff₀ P]
  cases c
  · have h := xdens_le_P a0 x0
    rw [div_le_iff₀ a0] at h
    have := mul_nonneg (by linarith only [x0] : 0 ≤ x + 1) (igamma_pos a0 x0).le
    change x * dens a x ≤ (a + x + 1) * igamma a x
    linarith only [h, this]
  · have Q := igammac_pos a0 x0.le
    change x * dens a x ≤ (a + x + 1) * igammac a x
    rcases le_total a 1 with h | h
    · have := xdens_le_Q a0 h x0
      have := mul_nonneg a0.le Q.le
      linarith only [this, ‹x * dens a x ≤ _›]
    · have := mul_le_mul_of_nonneg_left (dens_le_Q h x0) x0.le
      have := mul_nonneg (by linarith only [a0] : 0 ≤ a + 1) Q.le
      linarith only [this, ‹x * dens a x ≤ _›]

private theorem log_v {v : ℝ} (hv : 1 / 2 ^ 1074 ≤ v) : -745 ≤ Real.log v := by
  have h := Real.log_le_log (by positivity) hv
  rw [one_div, Real.log_inv, Real.log_pow] at h
  push_cast at h; linarith only [h, Real.log_two_lt_d9]

/-- The root is not far above `a`. -/
theorem root_le {a X : ℝ} (a0 : 0 < a) (X0 : 0 < X) (h : 1 / 2 ^ 1074 ≤ igammac a X) : X ≤ 1490 + 2 * a := by
  have Q := igammac_pos a0 X0.le
  have c := Real.log_le_log Q (chernoff a0 X0 (s := 1 / 2) (by norm_num) (by norm_num))
  rw [Real.log_exp, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv] at c
  have l := log_v h
  have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le a0.le
  linarith only [this, c, l, a0]

private theorem phi_up {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 100) : 48 / 100 * δ ^ 2 ≤ phi (1 + δ) := by
  refine le_trans ?_ (phi_ge (by linarith only [d0]))
  rw [show 1 + δ - 1 = δ by ring, le_div_iff₀ (by linarith only [d0])]
  have := mul_le_mul_of_nonneg_left d1 (sq_nonneg δ)
  linarith only [this, sq_nonneg δ]

private theorem phi_dn {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 100) : 48 / 100 * δ ^ 2 ≤ phi (1 - δ) := by
  have h := (abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := δ) (by rw [abs_of_nonneg d0]; linarith only [d1]) 2)).2
  rw [abs_of_nonneg d0] at h
  norm_num [Finset.sum_range_succ] at h
  have k : δ ^ 3 / (1 - δ) ≤ 2 / 100 * δ ^ 2 := by
    rw [div_le_iff₀ (by linarith only [d1])]
    have := mul_le_mul_of_nonneg_left d1 (sq_nonneg δ)
    linarith only [this, sq_nonneg δ]
  unfold phi; linarith only [h, k]

/-- **For large `a` the root is next to `a`.** -/
theorem root_near {a X δ : ℝ} (a1 : 1 ≤ a) (X0 : 0 < X) (d0 : 0 < δ) (d1 : δ ≤ 1 / 100) (h : 1560 ≤ a * δ ^ 2) (hP : 1 / 2 ^ 1074 ≤ igamma a X) (hQ : 1 / 2 ^ 1074 ≤ igammac a X) :
    a * (1 - δ) ≤ X ∧ X ≤ a * (1 + δ) := by
  have a0 : 0 < a := by linarith only [a1]
  constructor
  · by_contra k
    have k := not_le.1 k
    have r : a * (1 - δ) / a = 1 - δ := by field_simp
    have w := mul_le_mul_of_nonneg_left (phi_dn d0.le d1) a0.le
    have x0 : 0 < a * (1 - δ) := X0.trans k
    have p := P_le_exp a1 x0 (by linarith only [mul_pos a0 d0]) (by rw [r]; linarith only [w, h])
    rw [r] at p
    have m := (igamma_strict a0 X0 k).le.trans p
    have l := Real.log_le_log (igamma_pos a0 X0) m
    rw [Real.log_exp] at l
    linarith only [l, log_v hP, w, h]
  · by_contra k
    have k := not_le.1 k
    have r : a * (1 + δ) / a = 1 + δ := by field_simp
    have w := mul_le_mul_of_nonneg_left (phi_up d0.le d1) a0.le
    have x0 : a < a * (1 + δ) := by linarith only [mul_pos a0 d0]
    have p := Q_le_exp a1 x0 (by rw [r]; linarith only [w, h])
    rw [r] at p
    have m : igammac a X ≤ Real.exp (-(a * phi (1 + δ))) := by
      have := igamma_strict a0 (a0.trans x0) k
      refine le_trans ?_ p
      unfold igammac; linarith only [this]
    have l := Real.log_le_log (igammac_pos a0 X0.le) m
    rw [Real.log_exp] at l
    linarith only [l, log_v hQ, w, h]

private theorem log_near {t : ℝ} (t0 : 0 < t) (h1 : t ≤ 1 + 1 / 2 ^ 130) (h2 : 1 ≤ (1 + 1 / 2 ^ 130) * t) : |Real.log t| ≤ 1 / 2 ^ 66 := by
  have a := Real.log_le_sub_one_of_pos t0
  have b := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 130)
  have c := Real.log_le_log one_pos h2
  rw [Real.log_one, Real.log_mul (by positivity) t0.ne'] at c
  have n : (1 : ℝ) / 2 ^ 130 ≤ 1 / 2 ^ 66 := by norm_num
  exact abs_le.2 ⟨by linarith only [b, c, n], by linarith only [a, h1, n]⟩

/-- **The scaled problem**: `w = Q(a, X)·b/a` for tiny `a`, `b` (or 1/2 where that is above) is `Q(b, ·)` at `X`, or both roots are below `2^-1074`. -/
theorem tiny_root {a b w X : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2 ^ 150) (b0 : 0 < b) (b1 : b ≤ 1 / 2 ^ 150) (X0 : 0 < X) (hq : 1 / 2 ^ 1074 ≤ igammac a X) (w0 : 0 < w)
    (w1 : w ≤ 1 / 2) (hw : igammac a X * b = w * a ∨ (w = 1 / 2 ∧ 746 * a < igammac a X)) :
    ∃ Y, 0 < Y ∧ Y ≤ 2 ^ 122 ∧ |Real.log (w / igammac b Y)| ≤ 1 / 2 ^ 66 ∧ (Y = X ∨ X < 1 / 2 ^ 1074 ∧ Y < 1 / 2 ^ 1074) := by
  have a2 : a ≤ 1 := a1.trans (by norm_num)
  have b2 : b ≤ 1 := b1.trans (by norm_num)
  have X2 := root_le a0 X0 hq
  have u : (3 : ℝ) / 4 / 2 ^ 1074 < 1 / 2 ^ 1074 := by norm_num
  obtain ⟨Z, Z0, hZ, -⟩ := exists_pqR true b0 w0 (by linarith only [w1])
  change igammac b Z = w at hZ
  have Zd : |Real.log (w / igammac b Z)| ≤ 1 / 2 ^ 66 := by rw [hZ, div_self w0.ne', Real.log_one, abs_zero]; positivity
  have mono : ∀ {c x y : ℝ}, 0 < c → 0 < x → x ≤ y → igammac c y ≤ igammac c x := fun c0 x0 h => by
    rcases h.lt_or_eq with h | h
    · have := igamma_strict c0 x0 h; unfold igammac; linarith only [this]
    · rw [h]
  have small : (1 : ℝ) / 2 ^ 1074 ≤ 2 ^ 122 := by norm_num
  rcases hw with hw | ⟨rfl, hw⟩
  · rcases le_or_gt (3 / 4 / 2 ^ 1074) X with h | h
    · refine ⟨X, X0, X2.trans (by norm_num at a2 ⊢; linarith only [a2]), ?_, .inl rfl⟩
      have r1 := Q_ratio a0 a1 b0 b1 h (by linarith only [X2, a2])
      have r2 := Q_ratio b0 b1 a0 a1 h (by linarith only [X2, a2])
      have Q := igammac_pos b0 X0.le
      rw [hw] at r1
      rw [mul_comm b, hw] at r2
      refine log_near (div_pos w0 Q) ?_ ?_
      · rw [div_le_iff₀ Q]; exact le_of_mul_le_mul_right (by linarith only [r1]) a0
      · rw [mul_div_assoc', le_div_iff₀ Q]; exact le_of_mul_le_mul_right (by linarith only [r2]) a0
    · rcases lt_or_ge Z (1 / 2 ^ 1074) with k | k
      · exact ⟨Z, Z0, k.le.trans small, Zd, .inr ⟨h.trans u, k⟩⟩
      · refine ⟨3 / 4 / 2 ^ 1074, by positivity, u.le.trans small, ?_, .inr ⟨h.trans u, u⟩⟩
        have r2 := Q_ratio b0 b1 a0 a1 (x := 3 / 4 / 2 ^ 1074) le_rfl (by norm_num)
        have m1 := mono b0 (by positivity) (u.le.trans k)
        have m2 := mono a0 X0 h.le
        have Q := igammac_pos b0 (by positivity : (0 : ℝ) ≤ 3 / 4 / 2 ^ 1074)
        rw [hZ] at m1
        generalize igammac b (3 / 4 / 2 ^ 1074) = q at *
        generalize igammac a (3 / 4 / 2 ^ 1074) = q' at *
        have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 b0.le) (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 130)
        rw [mul_comm b (igammac a X), hw] at m3
        refine log_near (div_pos w0 Q) ?_ ?_
        · rw [div_le_iff₀ Q]; have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 130) Q.le; linarith only [m1, this]
        · rw [mul_div_assoc', le_div_iff₀ Q]; exact le_of_mul_le_mul_right (by linarith only [r2, m3]) a0
  · have hX : X < 1 / 2 ^ 1074 := by
      by_contra k
      exact absurd hw (not_lt.2 (Q_tiny a0 a2 (u.le.trans (not_lt.1 k))))
    have k : Z < 1 / 2 ^ 1074 := by
      by_contra k
      have := Q_tiny b0 b2 (u.le.trans (not_lt.1 k))
      rw [hZ] at this
      norm_num at this b1; linarith only [this, b1]
    exact ⟨Z, Z0, k.le.trans small, Zd, .inr ⟨hX, k⟩⟩

end Mathri.Special.GammaIncInv
