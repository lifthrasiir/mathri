/-
The last three operations of `Mathri.Pow.F64.Dd.ddOps`: a Fast2Sum and the product by `y`,

    H = t + l5,  Lo = l5 - (H - t),  P = y·H,  Pd = fma(y, H, -P),  Pe = fma(y, Lo, Pd)

on `|l5| ≤ |t|/2^16`, `2^-61 ≤ |t| ≤ 1101` and `2^-70 ≤ |y| ≤ 2^64`: `P + Pe` is within `2^-100·|P|` of
`y·(t + l5)`, and `|Pe| ≤ 2^-51·|P|` (`ddMul_spec`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **Fast2Sum**: `b - (RN(a + b) - a)` is the error of the sum, for `|b| ≤ |a|`. -/
theorem f2sum {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val b| ≤ |val a|)
    (ha : 1 / 2 ^ 1000 ≤ |val a|) (hA : |val a| ≤ 2 ^ 20) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧ Fin64 (b - ((a + b) - a)) ∧
      val (b - ((a + b) - a)) = val a + val b - val (a + b) := by
  have hbig : (2 : ℝ) ^ 24 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hs := abs_add_le (val a) (val b)
  have fs := add_fin fa fb (by linarith only [hs, h, hA, hbig])
  have vs := add_val fs
  have err := weaken_η (roundAt_err (val a + val b))
  rw [← vs] at err
  have bs := abs_le_of_sub err
  have g1 : OnGrid (val (a + b) - val a) := by
    have := onGrid_neg (f2s_first_onGrid .nearest (onGrid_val fa) (onGrid_val fb) h (by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by
        rw [zpow_neg, one_div]; norm_cast]
      exact ha))
    rw [neg_sub] at this
    rw [vs]; exact this
  have hd := abs_sub (val (a + b)) (val a)
  have fd := sub_fin fs fa (by linarith only [hd, bs, hs, h, hA, hbig])
  have vd := sub_exact fd g1
  have g2 : OnGrid (val b - val ((a + b) - a)) := by
    rw [vd, vs, show val b - (Model.roundAt fmt (val a + val b) - val a) =
      val a + val b - Model.roundAt fmt (val a + val b) by ring]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  have fe := sub_fin fb fd (by
    rw [vd]
    have := abs_sub (val b) (val (a + b) - val a)
    linarith only [this, hd, bs, hs, h, hA, hbig])
  exact ⟨fs, vs, fe, by rw [sub_exact fe g2, vd]; ring⟩

/-- `x ≤ b` gives `x ≤ 2^1023` for `b ≤ 2^90`. -/
theorem big90 {x : ℝ} (h : x ≤ 2 ^ 90) : x ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ 90 = 2 ^ (90 : ℤ) by norm_num]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- The absolute error of a rounding. -/
theorem η_tiny : η ≤ 1 / 2 ^ 400 * (1 / 2 ^ 110) := by
  rw [show (1 : ℝ) / 2 ^ 400 * (1 / 2 ^ 110) = 2 ^ (-510 : ℤ) by
    rw [zpow_neg, one_div, one_div, ← mul_inv, ← pow_add]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- An absolute error of `2^-1075` is nothing against `2^-400`. -/
theorem err_rel {x z : ℝ} (h : |x - z| ≤ u * |z| + η) (hz : 1 / 2 ^ 400 ≤ |z|) :
    |x - z| ≤ |z| * (1 / 2 ^ 53 + 1 / 2 ^ 110) := by
  have h1 : u * |z| = |z| / 2 ^ 53 := by rw [u_val]; ring
  have h2 := η_tiny
  have h3 := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 110)
  have h4 := h2.trans h3
  clear h2 h3 hz
  rw [mul_add, ← h1.trans (by ring : |z| / 2 ^ 53 = |z| * (1 / 2 ^ 53))]
  exact h.trans (add_le_add_right h4 _)

/-- **The product.** -/
theorem ddMul_spec {t l y H Lo P Pd Pe : Binary64} (ft : Fin64 t) (fl : Fin64 l) (fy : Fin64 y)
    (hl : |val l| ≤ |val t| / 2 ^ 16) (t1 : |val t| ≤ 1101) (t2 : 1 / 2 ^ 61 ≤ |val t|)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (dH : t + l = H) (dL : l - (H - t) = Lo)
    (dP : y * H = P) (dd : ExecFloat.Binary.fma y H (-P) = Pd) (de : ExecFloat.Binary.fma y Lo Pd = Pe) :
    Fin64 P ∧ Fin64 Pe ∧ |val P + val Pe - val y * (val t + val l)| ≤ |val P| / 2 ^ 100 ∧
      |val Pe| ≤ |val P| / 2 ^ 51 ∧ 1 / 2 ^ 135 ≤ |val P| := by
  subst dH
  obtain ⟨fH, vH, fL, vL⟩ := f2sum ft fl (hl.trans (by linarith only [abs_nonneg (val t)]))
    (le_trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)) t2) (by linarith only [t1])
  rw [dL] at fL vL
  generalize t + l = H at *
  set A := val t + val l with hA
  have a1 : |val t| * (1 - 1 / 2 ^ 16) ≤ |A| := by
    have := abs_sub_abs_le_abs_sub (val t) (-val l)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hl]
  have a2 : |A| ≤ |val t| * (1 + 1 / 2 ^ 16) := by
    have := abs_add_le (val t) (val l); linarith only [this, hl]
  have eH := err_rel (roundAt_err A) (le_trans (by norm_num) (by linarith only [a1, t2] : 1 / 2 ^ 62 ≤ |A|))
  rw [← vH] at eH
  have hA0 := abs_nonneg A
  have h1 : |A| * (1 - 1 / 2 ^ 52) ≤ |val H| := by
    have := abs_sub_abs_le_abs_sub A (val H); rw [abs_sub_comm A] at this
    linarith only [this, eH, hA0]
  have h2 : |val H| ≤ |A| * (1 + 1 / 2 ^ 52) := by
    have := abs_le_of_sub eH; linarith only [this, hA0]
  have bL : |val Lo| ≤ |A| * (1 / 2 ^ 53 + 1 / 2 ^ 110) := by
    rw [vL, abs_sub_comm]; exact eH
  -- `P`
  have hy0 := abs_nonneg (val y)
  have m1 : |val y * val H| = |val y| * |val H| := abs_mul _ _
  have hH2 : |val H| ≤ 1200 := by linarith only [h2, a2, t1]
  have hH1 : 1 / 2 ^ 62 ≤ |val H| := by linarith only [h1, a1, t2]
  have p1 : |val y * val H| ≤ 2 ^ 64 * 1200 := by
    rw [m1]; exact mul_le_mul y2 hH2 (abs_nonneg _) (by norm_num)
  have p2 : 1 / 2 ^ 70 * (1 / 2 ^ 62) ≤ |val y * val H| := by
    rw [m1]; exact mul_le_mul y1 hH1 (by positivity) hy0
  have fP : Fin64 (y * H) := mul_fin fy fH (big90 (p1.trans (by norm_num)))
  have vP := mul_val fP
  have eP := err_rel (roundAt_err (val y * val H)) (le_trans (by norm_num) p2)
  rw [← vP] at eP
  have gP : OnGrid (val y * val H + val (-(y * H))) := by
    rw [val_neg fP, vP, ← sub_eq_add_neg, ← neg_sub]
    refine onGrid_neg (mul_err_onGrid (onGrid_val fy) (onGrid_val fH) (Ea := -70) (Eb := -62) ?_ ?_
      (by norm_num))
    · rw [show (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 by norm_num]; exact y1
    · rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; exact hH1
  rw [dP] at fP eP gP
  have hq := abs_nonneg (val y * val H)
  have q1 : |val y * val H| * (1 - 1 / 2 ^ 52) ≤ |val P| := by
    have := abs_sub_abs_le_abs_sub (val y * val H) (val P); rw [abs_sub_comm] at this
    linarith only [this, eP, hq]
  have eD : val y * val H + val (-P) = val y * val H - val P := by rw [val_neg fP]; ring
  have bD : |val y * val H + val (-P)| ≤ |val y * val H| * (1 / 2 ^ 53 + 1 / 2 ^ 110) := by
    rw [eD, abs_sub_comm]; exact eP
  have fD := fma_fin fy fH (neg_fin fP) (big90 (by linarith only [bD, p1]))
  have vD := fma_exact fD gP
  rw [dd] at fD vD
  rw [← vD] at bD
  rw [eD] at vD
  -- `Pe`
  have hyL : |val y * val Lo| ≤ |val y * val H| * (1 / 2 ^ 53 + 1 / 2 ^ 104) := by
    rw [abs_mul, m1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hy0
    linarith only [bL, h1, hA0]
  have bS := abs_add_le (val y * val Lo) (val Pd)
  have fE := fma_fin fy fL fD (big90 (by linarith only [bS, hyL, bD, p1]))
  have vE := fma_val fE
  have eE := roundAt_err (val y * val Lo + val Pd)
  have hη : η ≤ 1 / 2 ^ 400 := η_tiny.trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  rw [← vE, u_val] at eE
  rw [de] at fE eE
  refine ⟨fP, fE, ?_, ?_, by linarith only [q1, p2]⟩
  · rw [show val P + val Pe - val y * A = val Pe - (val y * val Lo + val Pd) by
      rw [vD, vL]; ring]
    linarith only [eE, bS, hyL, bD, q1, p2, hη]
  · have := abs_le_of_sub eE
    linarith only [this, bS, hyL, bD, q1, p2, hη]

end Mathri.Pow.F64.Dd
