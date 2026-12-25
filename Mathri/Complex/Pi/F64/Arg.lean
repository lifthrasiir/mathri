/-
The argument `πu` in binary64 as `p + l`, and `sinh`, `cosh` and `exp` at it from their correctly
rounded values at `p`:

    p = RN(πh·u),   l = (πh·u - p) + πl·u   (`F64.dkP`),   |πu - p - l| ≤ 2^-90,
    sinh(πu) = sinh p + l·cosh p,   cosh(πu) = cosh p + l·sinh p,   e^(πu) = e^p + l·e^p

to a relative `2^-74`, and so within `3·2^-53` after rounding. Without `l` the error of `p` alone
would cost up to `|πu|` ulp, some 700 at the end of the range. For `|u| < 1/16` `sinh p` alone will do.
-/
module

public import Mathri.Complex.Pi.Trig
public import Mathri.F64.TwoProd
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Complex.Pi

open FloatLib.Floats Mathri.Complex
open Mathri.F64 (Fin64 val)

def piL : Binary64 := ExecFloat.Binary.ofNatBits 0x3ca1a62633145c07

theorem piL_spec : Fin64 piL ∧ val piL = 4967757600021511 / 2 ^ 105 := by
  have := F64.of_decodes (w := 0x3ca1a62633145c07) (q := 4967757600021511 / 2 ^ 105)
    (by decide +kernel)
  exact ⟨this.1, by rw [piL, this.2]; norm_num⟩

theorem piHL : |Real.pi - (val piH + val piL)| ≤ 1 / 2 ^ 107 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1
  unfold Mathri.Real.piHi at h2
  rw [piH_spec.2, piL_spec.2, abs_le]
  push_cast at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- `l`, for `p = RN(πh·a)`. -/
def lowF (a : Binary64) : Binary64 := F64.dkP piH a (piH * a) + piL * a

theorem rnd_abs {z M : ℝ} (hz : |z| ≤ M) :
    |Formats.BinaryInterchange.Model.roundAt F64.fmt z - z| ≤ uu * M + 2 ^ (-1075 : ℤ) := by
  have h := F64.roundAt_err z
  change _ ≤ uu * |z| + 2 ^ (-1075 : ℤ) at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl)

private theorem eta_le : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1023 : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `p` and `l`. -/
theorem arg_spec {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ 480) :
    (Fin64 (piH * a) ∧ |Real.pi * val a| ≤ 1508 ∧
      |val (piH * a) - Real.pi * val a| ≤ 2 * uu * |Real.pi * val a| + 2 ^ (-1075 : ℤ)) ∧
    Fin64 (lowF a) ∧ |val (lowF a) - (Real.pi * val a - val (piH * a))| ≤ 2 ^ (-90 : ℤ) := by
  have hT : |Real.pi * val a| ≤ 1508 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_lt_d4.le h (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hpv : |val piH| ≤ 4 := by rw [piH_spec.2]; norm_num
  have hpa : |val piH * val a| ≤ 1920 := by
    rw [abs_mul]
    have := mul_le_mul hpv h (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨f1, f2, e2⟩ := F64.dkP_near piH_spec.1 ha (hpv.trans (by norm_num)) (h.trans (by norm_num))
    (hpa.trans (by norm_num))
  replace e2 := e2.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 200 ≤ 300)) : _ ≤ (1 : ℝ) / 2 ^ 200)
  have hη := eta_le
  refine ⟨⟨f1, hT, ?_⟩, ?_⟩
  · have h1 := F64.roundAt_err (val piH * val a)
    rw [← F64.mul_val f1] at h1
    change _ ≤ uu * _ + 2 ^ (-1075 : ℤ) at h1
    have h2 : |val piH - Real.pi| ≤ 1 / 2 ^ 54 * Real.pi := by
      have h3 := Real.pi_gt_d20
      have h4 := Real.pi_lt_d20
      rw [piH_spec.2, abs_le]
      norm_num at h3 h4 ⊢
      constructor <;> linarith only [h3, h4]
    have h5 : |val piH * val a - Real.pi * val a| ≤ 1 / 2 ^ 54 * |Real.pi * val a| := by
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have h6 := abs_sub_le (val (piH * a)) (val piH * val a) (Real.pi * val a)
    have h7 := abs_sub_abs_le_abs_sub (val piH * val a) (Real.pi * val a)
    have h8 := abs_nonneg (Real.pi * val a)
    generalize (2 : ℝ) ^ (-1075 : ℤ) = q at h1 ⊢
    rw [uu_eq] at h1 ⊢
    generalize |val piH * val a| = m at h1 h7
    generalize |Real.pi * val a| = n at h5 h7 h8 ⊢
    linarith only [h1, h5, h6, h7, h8]
  -- `l`
  have hpl : |val piL| ≤ 1 / 2 ^ 52 := by rw [piL_spec.2]; norm_num
  have hla : |val piL * val a| ≤ 480 / 2 ^ 52 := by
    rw [abs_mul]
    have := mul_le_mul hpl h (abs_nonneg _) (by norm_num)
    linarith only [this]
  have f3 := F64.mul_fin piL_spec.1 ha (hla.trans (le_trans (by norm_num) big1023))
  have e3 := rnd_abs hla
  rw [← F64.mul_val f3] at e3
  have e1 := rnd_abs hpa
  rw [← F64.mul_val f1] at e1
  set D := val (F64.dkP piH a (piH * a))
  set P := val (piL * a)
  have hD : |D| ≤ 1 / 2 ^ 41 := by
    have h1 := abs_sub_abs_le_abs_sub D (val piH * val a - val (piH * a))
    rw [abs_sub_comm (val (piH * a))] at e1
    have h2 := e1.trans (add_le_add le_rfl hη)
    have h3 : uu * 1920 + 1 / 2 ^ 200 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 41 := by norm_num [uu]
    exact (sub_le_iff_le_add.1 (h1.trans e2)).trans (le_trans (by linarith only [h2]) h3)
  have hP : |P| ≤ 1 / 2 ^ 42 := by
    have h1 := abs_sub_abs_le_abs_sub P (val piL * val a)
    have h2 := e3.trans (add_le_add le_rfl hη)
    have h3 : uu * (480 / 2 ^ 52) + 1 / 2 ^ 200 + 480 / 2 ^ 52 ≤ 1 / 2 ^ 42 := by norm_num [uu]
    exact (sub_le_iff_le_add.1 (h1.trans h2)).trans (le_trans (by linarith only [hla]) h3)
  have hs : |D + P| ≤ 1 / 2 ^ 40 := (abs_add_le _ _).trans
    ((add_le_add hD hP).trans (by norm_num))
  have f4 : Fin64 (lowF a) := F64.add_fin f2 f3 (hs.trans (le_trans (by norm_num) big1023))
  refine ⟨f4, ?_⟩
  have e4 := rnd_abs hs
  rw [← F64.add_val f4] at e4
  change |val (lowF a) - (D + P)| ≤ _ at e4
  have h9 : |(val piH + val piL - Real.pi) * val a| ≤ 480 / 2 ^ 107 := by
    rw [abs_mul, abs_sub_comm]
    have := mul_le_mul piHL h (abs_nonneg _) (by norm_num)
    linarith only [this]
  have e : val (lowF a) - (Real.pi * val a - val (piH * a)) =
      (val (lowF a) - (D + P)) + (D - (val piH * val a - val (piH * a))) + (P - val piL * val a) +
        (val piH + val piL - Real.pi) * val a := by ring
  rw [e]
  have a1 := abs_add_le ((val (lowF a) - (D + P)) + (D - (val piH * val a - val (piH * a))) +
    (P - val piL * val a)) ((val piH + val piL - Real.pi) * val a)
  have a2 := abs_add_le ((val (lowF a) - (D + P)) + (D - (val piH * val a - val (piH * a))))
    (P - val piL * val a)
  have a3 := abs_add_le (val (lowF a) - (D + P)) (D - (val piH * val a - val (piH * a)))
  have h3 := e3.trans (add_le_add le_rfl hη)
  have h4 := e4.trans (add_le_add le_rfl hη)
  have h5 : uu * (1 / 2 ^ 40) + 1 / 2 ^ 200 + 1 / 2 ^ 200 + (uu * (480 / 2 ^ 52) + 1 / 2 ^ 200) +
      480 / 2 ^ 107 ≤ 2 ^ (-90 : ℤ) := by norm_num [uu]
  refine le_trans ?_ h5
  exact a1.trans (add_le_add (a2.trans (add_le_add (a3.trans (add_le_add h4 e2)) h3)) h9)

/-- **The correction**: `X₀ + Y₀·l` for `t = x + y·L` to the second order in `L`. -/
theorem corr {X0 Y0 l : Binary64} {x y t L W : ℝ} (hX : Rel X0 x uu) (hY : Rel Y0 y uu)
    (hx : |x| ≤ W) (hy : |y| ≤ W) (fl : Fin64 l) (hl : |val l - L| ≤ 2 ^ (-90 : ℤ))
    (hL : |L| ≤ 1 / 2 ^ 40) (ht : |t - (x + y * L)| ≤ 2 * L ^ 2 * W) (hWt : W ≤ 7 * |t|)
    (W0 : (2 : ℝ) ^ (-200 : ℤ) ≤ W) (W1 : W ≤ 2 ^ 1022) : Rel (X0 + Y0 * l) t (3 * uu) := by
  have hW : 0 < W := lt_of_lt_of_le (by positivity) W0
  have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 100 * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left W0 (by positivity))
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : 2 * (2 : ℝ) ^ 1022 = 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast, ← zpow_one_add₀ (by norm_num)]; norm_num
  obtain ⟨fX, eX⟩ := hX
  obtain ⟨fY, eY⟩ := hY
  rw [uu_eq] at eX eY
  replace hl : |val l - L| ≤ 1 / 2 ^ 90 := hl.trans (by norm_num)
  have hl' : |val l| ≤ 1 / 2 ^ 39 := by
    have := abs_sub_abs_le_abs_sub (val l) L
    linarith only [this, hl, hL]
  -- the product
  have b1 : |val Y0 * val l - y * L| ≤ 1 / 2 ^ 88 * W := by
    have c1 := mul_le_mul (eY.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hl'
      (abs_nonneg _) (by positivity)
    have c2 := mul_le_mul hy hl (abs_nonneg _) hW.le
    rw [← abs_mul] at c1 c2
    have c3 := abs_add_le ((val Y0 - y) * val l) (y * (val l - L))
    rw [show (val Y0 - y) * val l + y * (val l - L) = val Y0 * val l - y * L by ring] at c3
    linarith only [c1, c2, c3, hW]
  have b2 : |y * L| ≤ 1 / 2 ^ 40 * W := by
    rw [abs_mul]
    have := mul_le_mul hy hL (abs_nonneg _) hW.le
    linarith only [this]
  have b3 : |val Y0 * val l| ≤ 1 / 2 ^ 39 * W := by
    have := abs_sub_abs_le_abs_sub (val Y0 * val l) (y * L)
    linarith only [this, b1, b2, hW]
  have fz : Fin64 (Y0 * l) := F64.mul_fin fY fl (b3.trans (by
    rw [← h2]
    generalize (2 : ℝ) ^ 1022 = q at W1 ⊢
    linarith only [W1, hW]))
  have b4 := rnd_abs b3
  rw [← F64.mul_val fz, uu_eq] at b4
  have b5 : |val (Y0 * l) - y * L| ≤ 1 / 2 ^ 86 * W := by
    have := abs_sub_le (val (Y0 * l)) (val Y0 * val l) (y * L)
    generalize (2 : ℝ) ^ (-1075 : ℤ) = q at b4 hη
    linarith only [this, b1, b4, hη, hW]
  -- the sum
  have b6 : L ^ 2 * W ≤ 1 / 2 ^ 80 * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW.le
    have := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have b7 : |x| ≤ |t| + 1 / 2 ^ 39 * W := by
    have c1 := abs_add_le (y * L) (t - (x + y * L))
    have c2 := abs_sub_abs_le_abs_sub x t
    rw [abs_sub_comm x t] at c2
    rw [show y * L + (t - (x + y * L)) = t - x by ring] at c1
    linarith only [c1, c2, b2, b6, ht, hW]
  have b8 : |val X0 + val (Y0 * l) - t| ≤ (uu + 1 / 2 ^ 70) * |t| := by
    have c1 := abs_add_le (val X0 - x) (val (Y0 * l) - y * L)
    have c2 := abs_sub_le (val X0 + val (Y0 * l)) (x + y * L) t
    rw [abs_sub_comm (x + y * L) t] at c2
    rw [show val X0 - x + (val (Y0 * l) - y * L) = val X0 + val (Y0 * l) - (x + y * L) by ring] at c1
    rw [uu_eq]
    linarith only [c1, c2, b5, b6, b7, eX, ht, hWt, ht0]
  have b9 : |val X0 + val (Y0 * l)| ≤ 3 / 2 * W := by
    have c1 := abs_add_le (val X0) (val (Y0 * l))
    have c2 := abs_sub_abs_le_abs_sub (val X0) x
    have c3 := abs_sub_abs_le_abs_sub (val (Y0 * l)) (y * L)
    linarith only [c1, c2, c3, b5, b2, eX, hx, hW]
  have fs : Fin64 (X0 + Y0 * l) := F64.add_fin fX fz (b9.trans (by
    rw [← h2]
    generalize (2 : ℝ) ^ 1022 = q at W1 ⊢
    linarith only [W1, hW]))
  refine ⟨fs, ?_⟩
  rw [F64.add_val fs]
  refine (rel_round b8 (.inr ?_)).trans (mul_le_mul_of_nonneg_right (by norm_num [uu]) ht0)
  have c1 := abs_sub_abs_le_abs_sub t (val X0 + val (Y0 * l))
  rw [abs_sub_comm t] at c1
  have c2 : (uu + 1 / 2 ^ 70) * |t| ≤ 1 / 2 * |t| :=
    mul_le_mul_of_nonneg_right (by norm_num [uu]) ht0
  have c3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 14 * 2 ^ (-200 : ℤ) := by
    rw [show (-1022 : ℤ) = -822 + -200 by norm_num, zpow_add₀ (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-822 : ℤ) ≤ 2 ^ (-4 : ℤ)).trans
      (by norm_num)
  have c4 := b8.trans c2
  generalize (2 : ℝ) ^ (-200 : ℤ) = q at W0 c3
  linarith only [c1, c3, c4, W0, hWt]

end Mathri.Complex.Pi
