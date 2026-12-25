/-
The binary64 values of the binary32 `log1pmx` and `log1mexp`, within `2^-26` relatively for a
binary32 `x`, from any `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) within one ulp:

* `lpQ L y = L(y) - y`, and `y²(y/3 - 1/2)` for `|y| < 2^-16`;
* `lmQ E L G y = L(-E(y))`, and `G(-y) + y/2` for `-2^-16 ≤ y < 0`.
-/
module

public import Mathri.Special.Exprel.F32.P0.Err
public import Mathri.Log1p.Spec
public import Mathri.Log.Spec
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The error of a value within an ulp: `2^-52` relatively, and `2^-1052` below `2^-1000`. -/
theorem ulp_abs {z : ℝ} (hz : z ≠ 0) : ulp z ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 500 := by
  by_cases h : 1 / 2 ^ 1000 ≤ |z|
  · have := ulp_rel h
    have : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
    linarith
  · push Not at h
    have h0 := abs_nonneg z
    have h2 : |z| < 2 ^ (-1000 : ℤ) := by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]; exact h
    have h3 := ulp_le_of_lt hz (by norm_num) h2
    have h4 : (2 : ℝ) ^ (-1000 - 53 : ℤ) ≤ 1 / 2 ^ 500 := by
      rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ 1 / 2 ^ 52 * |z| := by positivity
    exact (h3.trans h4).trans (le_add_of_nonneg_left this)

/-! ## `log1pmx` -/

/-- `L(y) - y`, and `y²(y/3 - 1/2)` for `|y| < 2^-16`. -/
def lpQ (L : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if (if decide (f64w wM16 < y) then decide (y < f64w w16) else false) then
    (y * y) * (y * f64w wThird - f64w 0x3fe0000000000000)
  else L y - y

theorem lpNear {y : Binary64} (hy : Fin64 y) (h : |val y| ≤ 1 / 2 ^ 16)
    (h0 : 1 / 2 ^ 149 ≤ |val y|) :
    Fin64 ((y * y) * (y * f64w wThird - f64w 0x3fe0000000000000)) ∧
      |val ((y * y) * (y * f64w wThird - f64w 0x3fe0000000000000)) - log1pmx (val y)| ≤
        1 / 2 ^ 26 * |log1pmx (val y)| := by
  obtain ⟨h1, h2⟩ := half_spec
  obtain ⟨c1, c2⟩ := third_spec
  have n1 := log1pmx_near h
  have x1 : -1 < val y := by
    have := (abs_le.1 h).1; norm_num at this; linarith only [this]
  have n2 := log1pmx_ge x1
  set x := val y
  set c := val (f64w wThird)
  have hx : |x| ≤ 1 := h.trans (by norm_num)
  have xx : x * x = x ^ 2 := by ring
  have x2 : 0 < x ^ 2 := by
    have : 0 < |x| := lt_of_lt_of_le (by positivity) h0
    rw [← sq_abs]; positivity
  have x2lo : 1 / 2 ^ 298 ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h0 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have x2hi : x ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at this; linarith only [this]
  -- `|F| ≥ x²/8`
  have hF : 1 / 8 * x ^ 2 ≤ -log1pmx x := by
    refine le_trans ?_ n2
    rw [le_div_iff₀ (by linarith only [abs_nonneg x])]
    have : x ^ 2 * |x| ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx x2.le
    linarith only [this]
  obtain ⟨pf, pv⟩ := mul_rel hy hy
    (by change _ ≤ |x * x|; rw [xx, abs_of_pos x2]; exact (inv_pow_le (by norm_num)).trans x2lo)
    (by change |x * x| ≤ _; rw [xx, abs_of_pos x2]; exact x2hi.trans (by norm_num))
  change |val (y * y) - x * x| ≤ 101 / 100 / 2 ^ 53 * |x * x| at pv
  rw [xx, abs_of_pos x2] at pv
  set p := val (y * y)
  obtain ⟨p1, p2⟩ := abs_le.1 pv
  -- the second factor
  have cb : |x * c - x * (1 / 3)| ≤ 1 / 2 ^ 50 := by
    rw [← mul_sub, abs_mul]
    calc |x| * |c - 1 / 3| ≤ 1 * (1 / 2 ^ 50) := mul_le_mul hx c2 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hx' := abs_le.1 h
  have cb' := abs_le.1 cb
  norm_num at hx' cb' p1 p2
  obtain ⟨mf, mv⟩ := mul_abs' hy c1 (by
    change |x * c| ≤ 4; rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, cb'.1, cb'.2])
  change |val (y * f64w wThird) - x * c| ≤ _ at mv
  set m := val (y * f64w wThird)
  have mv' := abs_le.1 mv
  norm_num at mv'
  obtain ⟨af, av⟩ := sub_abs mf h1 (by
    rw [h2, abs_le]
    constructor <;> linarith only [hx'.1, hx'.2, cb'.1, cb'.2, mv'.1, mv'.2])
  rw [h2] at av
  set a := val (y * f64w wThird - f64w 0x3fe0000000000000)
  set A := x * (1 / 3) - 1 / 2 with hA
  have av' := abs_le.1 av
  norm_num at av'
  have da : |a - A| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; norm_num
    constructor <;> linarith only [cb'.1, cb'.2, mv'.1, mv'.2, av'.1, av'.2, hA]
  have Ab : |A| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, hA]
  have da' := abs_le.1 da
  norm_num at da'
  have alo : 1 / 4 ≤ |a| := by
    rw [abs_of_neg (by linarith only [hx'.2, da'.2, hA])]; linarith only [hx'.2, da'.2, hA]
  have ahi : |a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, da'.1, da'.2, hA]
  have pp : 0 < p := by linarith only [p1, x2]
  have pa : |p * a| ≤ 2 * x ^ 2 := by
    rw [abs_mul, abs_of_pos pp]
    calc p * |a| ≤ p * 1 := mul_le_mul_of_nonneg_left ahi pp.le
      _ ≤ 2 * x ^ 2 := by linarith only [p2, x2]
  obtain ⟨rf, rv⟩ := mul_rel pf af
    (by change _ ≤ |p * a|; rw [abs_mul, abs_of_pos pp]
        have := mul_le_mul_of_nonneg_left alo pp.le
        refine le_trans (inv_pow_le (by norm_num : 301 ≤ 1000)) ?_
        norm_num at x2lo ⊢; linarith only [this, p1, x2lo, x2])
    (by change |p * a| ≤ _
        exact pa.trans ((by linarith only [x2hi] : 2 * x ^ 2 ≤ 2).trans (by norm_num)))
  change |_ - p * a| ≤ 101 / 100 / 2 ^ 53 * |p * a| at rv
  refine ⟨rf, ?_⟩
  -- the pieces, all against `x²`
  have t1 : |p * a - x ^ 2 * A| ≤ 1 / 2 ^ 46 * x ^ 2 := by
    rw [show p * a - x ^ 2 * A = (p - x ^ 2) * a + x ^ 2 * (a - A) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos x2]
    have b1 : |p - x ^ 2| * |a| ≤ 101 / 100 / 2 ^ 53 * x ^ 2 * 1 :=
      mul_le_mul pv ahi (abs_nonneg _) (by positivity)
    have b2 : x ^ 2 * |a - A| ≤ x ^ 2 * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left da x2.le
    norm_num at b1 b2 ⊢; linarith only [b1, b2, x2]
  have t2 : 101 / 100 / 2 ^ 53 * |p * a| ≤ 1 / 2 ^ 46 * x ^ 2 := by
    have := mul_le_mul_of_nonneg_left pa (by positivity : (0 : ℝ) ≤ 101 / 100 / 2 ^ 53)
    norm_num at this ⊢; linarith only [this, x2]
  rw [abs_of_neg (by linarith only [hF, x2] : log1pmx x < 0)]
  rw [abs_sub_comm] at n1
  set r := val (y * y * (y * f64w wThird - f64w 0x3fe0000000000000))
  have s1 := abs_sub_le r (p * a) (x ^ 2 * A)
  have s2 := abs_sub_le r (x ^ 2 * A) (log1pmx x)
  norm_num at t1 t2 n1 rv ⊢
  linarith only [s1, s2, t1, t2, n1, rv, hF, x2]

theorem lpQ_spec {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64}
    (hy : Fin64 y) (hg : 1 / 2 ^ 24 ≤ 1 + val y) (h0 : 1 / 2 ^ 149 ≤ |val y|)
    (h2 : |val y| ≤ 2 ^ 128) :
    Fin64 (lpQ L y) ∧ |val (lpQ L y) - log1pmx (val y)| ≤ 1 / 2 ^ 26 * |log1pmx (val y)| := by
  have c2 := w_lt hy dM16
  have c3 := lt_w hy d16
  push_cast at c2 c3
  unfold lpQ
  simp only [c2, c3, decide_eq_true_eq]
  by_cases k2 : -(1 / 2 ^ 16) < val y ∧ val y < 1 / 2 ^ 16
  · simp only [k2.1, k2.2, ite_true, decide_true]
    exact lpNear hy (abs_le.2 ⟨k2.1.le, k2.2.le⟩) h0
  have k3 : ¬ (if -(1 / 2 ^ 16) < val y then decide (val y < 1 / 2 ^ 16) else false) = true := by
    intro hc
    by_cases h : -(1 / 2 ^ 16) < val y
    · rw [ite_eq_left h, decide_eq_true_eq] at hc; exact k2 ⟨h, hc⟩
    · rw [ite_eq_right h] at hc; exact absurd hc (by decide)
  rw [ite_eq_right k3]
  have yp : 1 / 2 ^ 16 ≤ |val y| := by
    by_contra hc; push Not at hc; exact k2 (abs_lt.1 hc)
  have x1 : -1 < val y := by norm_num at hg; linarith only [hg]
  obtain ⟨lf, lv⟩ := hL.1 y hy x1
  rw [zpow_zero, one_mul] at lv
  have hu := ulp_abs (z := Real.log (1 + val y)) (by
    intro hz
    have hq : 1 + val y ≠ 1 := by
      intro hq; rw [show val y = 0 by linarith only [hq], abs_zero] at yp; norm_num at yp
    exact Real.log_ne_zero_of_pos_of_ne_one (by linarith only [x1]) hq hz)
  have n2 := log1pmx_ge x1
  -- `|x| ≤ 2^19·|F|`
  have hF : |val y| ≤ 2 ^ 19 * -log1pmx (val y) := by
    have hq : 0 < 4 * (1 + |val y|) := by linarith only [abs_nonneg (val y)]
    have : 1 / 2 ^ 19 * |val y| ≤ val y ^ 2 / (4 * (1 + |val y|)) := by
      rw [le_div_iff₀ hq, ← sq_abs]
      have a1 := mul_le_mul_of_nonneg_right yp (abs_nonneg (val y))
      have a2 : |val y| ≤ |val y| * |val y| * 2 ^ 16 := by norm_num at a1 ⊢; linarith only [a1]
      have a0 := mul_nonneg (abs_nonneg (val y)) (abs_nonneg (val y))
      rw [show 1 / 2 ^ 19 * |val y| * (4 * (1 + |val y|)) =
        1 / 2 ^ 17 * |val y| + 1 / 2 ^ 17 * (|val y| * |val y|) by ring, sq]
      have a3 := mul_self_nonneg (val y)
      norm_num at a2 ⊢; linarith only [a2, a3]
    norm_num at this ⊢; linarith only [this, n2]
  have hFp : 0 < -log1pmx (val y) := by norm_num at hF yp; linarith only [hF, yp]
  have eG : Real.log (1 + val y) = log1pmx (val y) + val y := by unfold log1pmx; ring
  have lG := abs_add_le (log1pmx (val y)) (val y)
  rw [← eG, abs_of_neg (by linarith only [hFp] : log1pmx (val y) < 0)] at lG
  -- `|F| ≤ 2^129`
  have Fhi : -log1pmx (val y) ≤ 2 ^ 130 := by
    have h3 : -(18 : ℝ) ≤ Real.log (1 + val y) := by
      have := Real.log_le_log (by positivity) hg
      rw [one_div, Real.log_inv, Real.log_pow] at this
      have hl := Real.log_two_lt_d9
      push_cast at this; linarith only [this, hl]
    have := (abs_le.1 h2).2
    norm_num at this ⊢; linarith only [h3, eG, this]
  set F := log1pmx (val y)
  set l := val (L y)
  set G := Real.log (1 + val y)
  have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 70 := inv_pow_le (by norm_num)
  have e1 : |l - val y - F| ≤ 1 / 2 ^ 31 * -F := by
    rw [show l - val y - F = l - G by rw [eG]; ring]
    norm_num at hu t500 hF yp ⊢; linarith only [lv, hu, t500, hF, yp, lG, hFp]
  have bz : |l - val y| ≤ 2 * -F := by
    have := abs_sub_abs_le_abs_sub (l - val y) F
    rw [abs_of_neg (by linarith only [hFp] : F < 0)] at this
    norm_num at e1; linarith only [this, e1, hFp]
  have rf : Fin64 (L y - y) := sub_fin lf hy (by
    rw [two_1023]; exact (bz.trans (by linarith only [Fhi] : 2 * -F ≤ 2 * 2 ^ 130)).trans (by norm_num))
  have rv := roundAt_err (l - val y)
  rw [← sub_val rf, u_val] at rv
  have hη : η ≤ 1 / 2 ^ 70 := by norm_num [η]
  refine ⟨rf, ?_⟩
  rw [abs_of_neg (by linarith only [hFp] : F < 0)]
  have := abs_sub_le (val (L y - y)) (l - val y) F
  norm_num at rv hη e1 hF yp ⊢
  linarith only [this, rv, hη, e1, bz, hF, yp, hFp]

/-! ## `log1mexp` -/

/-- `L(-E(y))` below `-2^-16`, `G(-y) + y/2` from there on. -/
def lmQ (E L G : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if decide (y < f64w wM16) then L (-(E y)) else G (-y) + f64w 0x3fe0000000000000 * y

theorem lmQ_spec {E L G : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) (hG : Mathri.Log.LogSpec64 G 0) {y : Binary64}
    (hy : Fin64 y) (h : val y < 0) (h1 : -104 ≤ val y) (h0 : 1 / 2 ^ 149 ≤ |val y|) :
    Fin64 (lmQ E L G y) ∧
      |val (lmQ E L G y) - log1mexp (val y)| ≤ 1 / 2 ^ 26 * |log1mexp (val y)| := by
  have c2 := lt_w hy dM16
  push_cast at c2
  have Fn := log1mexp_neg h
  have Fg := log1mexp_ge h
  unfold lmQ
  simp only [c2, decide_eq_true_eq]
  by_cases k : val y < -(1 / 2 ^ 16)
  · simp only [k, ite_true]
    obtain ⟨ef, ev, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [h1], by linarith only [h]⟩)
    have hr := expm1_rel (x := val y) (by rw [abs_of_neg h]; linarith only [k])
    have A0 := Real.exp_pos (val y)
    have A1 := exp_lt h
    have hA : 1 / 2 ^ 20 ≤ 1 - Real.exp (val y) := by
      by_cases hs : |val y| ≤ 1
      · have := abs_expm1_ge hs
        rw [abs_of_neg h, abs_of_neg (by linarith only [A1] : Real.exp (val y) - 1 < 0)] at this
        norm_num at k ⊢; linarith only [this, k]
      · have h3 : val y ≤ -1 := by
          push Not at hs; rw [abs_of_neg h] at hs; linarith only [hs]
        have h4 := Real.exp_le_exp.2 h3
        have h5 := Real.exp_neg_one_lt_d9
        norm_num; linarith only [h4, h5]
    set A := Real.exp (val y)
    set e := val (E y)
    obtain ⟨e1, e2⟩ := abs_le.1 ev
    norm_num at e1 e2 hA
    have pA : 0 < 1 - A := by linarith only [A1]
    have pe : 0 < 1 - e := by linarith only [e2, hA, A1]
    have vz : val (-(E y)) = -e := val_neg ef
    obtain ⟨lf, lv⟩ := hL.1 (-(E y)) (neg_fin ef) (by rw [vz]; linarith only [pe])
    rw [zpow_zero, one_mul, vz, ← sub_eq_add_neg] at lv
    have hu := ulp_abs (z := Real.log (1 - e)) (Real.log_neg pe (by
      linarith only [e1, A0])).ne
    refine ⟨lf, ?_⟩
    -- `log(1 - e) - log(1 - A)`
    have hd : |Real.log (1 - e) - Real.log (1 - A)| ≤ 1 / 2 ^ 30 * A := by
      have k1 := Real.log_le_sub_one_of_pos (div_pos pe pA)
      have k2 := Real.log_le_sub_one_of_pos (div_pos pA pe)
      rw [Real.log_div pe.ne' pA.ne'] at k1
      rw [Real.log_div pA.ne' pe.ne'] at k2
      have i1 : (1 - e) / (1 - A) - 1 = (A - e) / (1 - A) := by field_simp; ring
      have i2 : (1 - A) / (1 - e) - 1 = (e - A) / (1 - e) := by field_simp; ring
      rw [i1] at k1; rw [i2] at k2
      have hA2 := mul_le_mul_of_nonneg_left hA A0.le
      have j1 : (A - e) / (1 - A) ≤ 1 / 2 ^ 30 * A := by
        rw [div_le_iff₀ pA]; norm_num; linarith only [hA2, e1, A0]
      have j2 : (e - A) / (1 - e) ≤ 1 / 2 ^ 30 * A := by
        rw [div_le_iff₀ pe]
        have hA3 : A * (1 / 2097152) ≤ A * (1 - e) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA, e2, A1]) A0.le
        norm_num; linarith only [hA3, e2, A0]
      rw [abs_le]; constructor <;> linarith only [k1, k2, j1, j2]
    have hF : log1mexp (val y) = Real.log (1 - A) := rfl
    rw [hF] at Fn Fg ⊢
    set F := Real.log (1 - A)
    set G' := Real.log (1 - e)
    rw [abs_of_neg Fn]
    have s1 := abs_sub_le (val (L (-(E y)))) G' F
    have s2 := abs_sub_abs_le_abs_sub G' F
    rw [abs_of_neg Fn] at s2
    have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := inv_pow_le (by norm_num)
    have hAlo := two_pow_le_exp (x := val y) 152 (by norm_num; linarith only [h1])
    norm_num at hu hd t500 hAlo ⊢
    linarith only [s1, s2, lv, hu, hd, t500, hAlo, Fg, A0]
  · simp only [k, ite_false]
    have k' := not_lt.1 k
    obtain ⟨c1, c4⟩ := half_spec
    have hn := log1mexp_near h k'
    have vz : val (-y) = -val y := val_neg hy
    have np : 0 < -val y := by linarith only [h]
    obtain ⟨gf, gv⟩ := hG.1 (-y) (neg_fin hy) (by rw [vz]; exact np)
    rw [zpow_zero, one_mul, vz] at gv
    have l1 : Real.log (-val y) ≤ -11 := by
      have := Real.log_le_log np (by linarith only [k'] : -val y ≤ 1 / 2 ^ 16)
      rw [one_div, Real.log_inv, Real.log_pow] at this
      have hl := Real.log_two_gt_d9
      push_cast at this; linarith only [this, hl]
    have l2 : -(104 : ℝ) ≤ Real.log (-val y) := by
      rw [abs_of_neg h] at h0
      have := Real.log_le_log (by positivity) h0
      rw [one_div, Real.log_inv, Real.log_pow] at this
      have hl := Real.log_two_lt_d9
      push_cast at this; linarith only [this, hl]
    have hu := ulp_abs (z := Real.log (-val y)) (by linarith only [l1] : Real.log (-val y) < 0).ne
    set l := Real.log (-val y)
    rw [abs_of_neg (by linarith only [l1] : l < 0)] at hu
    have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 70 := inv_pow_le (by norm_num)
    norm_num at k' hu t500 hn
    obtain ⟨mf, mv⟩ := mul_abs' c1 hy (by
      rw [c4, abs_le]; constructor <;> linarith only [k', h])
    rw [c4] at mv
    set m := val (f64w 0x3fe0000000000000 * y)
    set g := val (G (-y))
    have g1 := abs_le.1 gv
    have m1 := abs_le.1 mv
    norm_num at m1
    have rf : Fin64 (G (-y) + f64w 0x3fe0000000000000 * y) := add_fin gf mf (by
      rw [two_1023]
      refine le_trans (abs_le.2 ⟨?_, ?_⟩ : |g + m| ≤ 200) (by norm_num) <;>
        linarith only [g1.1, g1.2, m1.1, m1.2, l1, l2, hu, t500, k', h])
    have rv := roundAt_err (g + m)
    rw [← add_val rf, u_val] at rv
    have hb : |g + m| ≤ 200 := abs_le.2 ⟨by linarith only [g1.1, m1.1, l1, l2, hu, t500, k', h],
      by linarith only [g1.2, m1.2, l1, l2, hu, t500, k', h]⟩
    have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
    refine ⟨rf, ?_⟩
    have n1 := abs_le.1 hn
    have r1 := abs_le.1 rv
    rw [abs_of_neg Fn, abs_le]
    norm_num at r1 hη ⊢
    constructor <;>
      linarith only [n1.1, n1.2, r1.1, r1.2, g1.1, g1.2, m1.1, m1.2, hu, hb, l1, l2, hη, t500, h, k']

end Mathri.Special.Exprel
