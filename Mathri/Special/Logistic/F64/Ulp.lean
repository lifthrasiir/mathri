/-
The kernels of the binary64 programs within 4 ulps of the exact value, in round-to-nearest, from
any `e^x` (`E`) and `log(1 + x)` (`L`) within one ulp. The bounds count the ulps of each step, not
relative errors alone (`ulp w ≤ 2·ulp v` for `w ≤ 2v`):

* `1/(1 + E(-y))` for `-2 ≤ y ≤ 40` (`lgQ_ulp`): `e^(-y) ≤ 8`, so its error counts for `8/9` at most;
* `b - b·(b/(1 + b))`, `b = E(y)`, for `-40 ≤ y < -2` (`lgB_ulp`): the correction is below `b/7`;
* `L(E(y))` for `-40 ≤ y ≤ 40` (`spQ_ulp`): the error of `E(y)` counts for 2 ulps at most, and that
  of `L` too.

`logit` is in `Mathri.Special.Logistic.F64.UlpLogit`.
-/
module

public import Mathri.Special.Logistic.F64.Kernel
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem ulp_ge' (v : ℝ) : 1 / 2 ^ 53 * |v| ≤ ulp v := by
  have := ulp_ge v
  rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this

/-- `ulp w ≤ 2·ulp v` for `0 < w ≤ 2v`. -/
theorem ulp_dbl {v w : ℝ} (w0 : 0 < w) (h : w ≤ 2 * v) : ulp w ≤ 2 * ulp v := by
  have v0 : 0 < v := by linarith only [w0, h]
  obtain ⟨c, hc, e, hv, -⟩ := ulp_spec v
  rw [abs_of_pos v0] at hv
  have hw : |w| < 2 ^ (c + 54) := by
    rw [abs_of_pos w0, show c + 54 = c + 53 + 1 by ring, zpow_add_one₀ (by norm_num)]
    linarith only [h, hv]
  have := ulp_le_of_lt w0.ne' (by omega) hw
  rw [show c + 54 - 53 = c + 1 by ring, zpow_add_one₀ (by norm_num), ← e] at this
  linarith only [this]

/-- Within `4u`, relatively, is within 4 ulps. -/
theorem p2_of_rel {a v : ℝ} (h : |a - v| ≤ 4 / 2 ^ 53 * |v|) : |a - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have := ulp_ge' v
  norm_num at this h ⊢
  linarith only [this, h]

/-- `a` within an ulp of `w`, `|w - v| ≤ u·v`: within 4 ulps of `v`. -/
theorem p2_of_near {a v w : ℝ} (h : |a - w| ≤ ulp w) (v0 : 0 < v) (w0 : 0 < w)
    (h1 : |w - v| ≤ 1 / 2 ^ 53 * v) : |a - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have hv : 1 / 2 ^ 53 * v ≤ v := mul_le_of_le_one_left v0.le (by norm_num)
  have hu := ulp_dbl (v := v) w0 (by linarith only [(abs_le.1 h1).2, hv])
  have hr := ulp_ge' v
  rw [abs_of_pos v0] at hr
  have h0 : 0 ≤ 1 / 2 ^ 53 * v := by positivity
  have := abs_sub_le a w v
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [this, h, h1, hu, hr, h0]

/-! ## `logistic` -/

/-- **`lgQ` is `logistic`** within 4 ulps, for `-2 ≤ y ≤ 40`. -/
theorem lgQ_ulp {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (h1 : -2 ≤ val y) (h2 : val y ≤ 40) :
    Fin64 (lgQ E y) ∧ |val (lgQ E y) - logistic (val y)| ≤ 2 ^ (2 : ℤ) * ulp (logistic (val y)) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨hf, he, -, -⟩ := exp_rel hE (y := -y) (neg_fin hy) (by
    rw [val_neg hy, abs_neg, abs_le]; constructor <;> linarith only [h1, h2])
  rw [val_neg hy] at he
  have l2 := exp_le_two_pow' (x := -val y) 3 (by norm_num; linarith only [h1])
  norm_num at l2
  set A := Real.exp (-val y) with hA
  have A0 : 0 < A := Real.exp_pos _
  set e := val (E (-y))
  obtain ⟨e1, e2⟩ := abs_le.1 he
  -- the error of `e` against `1 + A`
  have eA : 1 / 2 ^ 52 * A ≤ 178 / 100 / 2 ^ 53 * (1 + A) := by
    norm_num; linarith only [l2, A0]
  have p1 : 1 / 2 ≤ 1 + e := by norm_num at e1 l2; linarith only [e1, A0, l2]
  have p2 : 1 + e ≤ 10 := by norm_num at e2 l2; linarith only [e2, A0, l2]
  obtain ⟨sf, sv⟩ := add_rel o1 hf
    (by rw [o2, abs_of_pos (by linarith only [p1])]; exact le_trans (by norm_num) p1)
    (by rw [o2, abs_of_pos (by linarith only [p1])]; exact p2.trans (by norm_num))
  rw [o2, abs_of_pos (by linarith only [p1] : 0 < 1 + e)] at sv
  set s := f64w 0x3ff0000000000000 + E (-y)
  obtain ⟨s1, s2⟩ := abs_le.1 sv
  have k1 : (1 - 28 / 10 / 2 ^ 53) * (1 + A) ≤ val s := by
    norm_num at s1 e1 eA ⊢; linarith only [s1, e1, eA, A0]
  have k2 : val s ≤ (1 + 28 / 10 / 2 ^ 53) * (1 + A) := by
    norm_num at s2 e2 eA ⊢; linarith only [s2, e2, eA, A0]
  have hA' : 0 < 1 + A := by linarith only [A0]
  have hs0 : 0 < val s := lt_of_lt_of_le (mul_pos (by norm_num) hA') k1
  have q1 : 1 / 2 ≤ val s := by norm_num at k1 ⊢; linarith only [k1, A0]
  have q2 : val s ≤ 11 := by norm_num at k2 ⊢; linarith only [k2, l2, A0]
  obtain ⟨qf, qv⟩ := div_rel o1 sf hs0.ne'
    (by rw [o2, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hs0 (q2.trans (by norm_num)))
    (by rw [o2, abs_of_pos (by positivity)]
        exact le_trans (one_div_le_one_div_of_le (by norm_num) q1) (by norm_num))
  rw [o2, abs_of_pos (by positivity : 0 < 1 / val s)] at qv
  refine ⟨qf, p2_of_rel ?_⟩
  rw [abs_of_pos (logistic_pos _)]
  unfold logistic lgQ
  rw [← hA]
  obtain ⟨t1, t2⟩ := abs_le.1 qv
  have r1 : (1 - 29 / 10 / 2 ^ 53) * (1 / (1 + A)) ≤ 1 / val s := by
    rw [mul_one_div, div_le_div_iff₀ hA' hs0, one_mul]
    have := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1 - 29 / 10 / 2 ^ 53)
    have h3 : (1 - 29 / 10 / 2 ^ 53 : ℝ) * ((1 + 28 / 10 / 2 ^ 53) * (1 + A)) ≤ 1 * (1 + A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hA'.le
    linarith only [this, h3]
  have r2 : 1 / val s ≤ (1 + 29 / 10 / 2 ^ 53) * (1 / (1 + A)) := by
    rw [mul_one_div, div_le_div_iff₀ hs0 hA', one_mul]
    have := mul_le_mul_of_nonneg_left k1 (by norm_num : (0 : ℝ) ≤ 1 + 29 / 10 / 2 ^ 53)
    have h3 : 1 * (1 + A) ≤ (1 + 29 / 10 / 2 ^ 53 : ℝ) * ((1 - 28 / 10 / 2 ^ 53) * (1 + A)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hA'.le
    linarith only [this, h3]
  have hB : 0 < 1 / (1 + A) := by positivity
  set B := 1 / (1 + A)
  set r := 1 / val s
  norm_num at t1 t2 r1 r2 ⊢
  rw [abs_le]
  constructor <;> linarith only [t1, t2, r1, r2, hB]

/-- `b - b·(b/(1 + b))` for `b = E(y)`. -/
def lgB (E : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  E y - E y * (E y / (f64w 0x3ff0000000000000 + E y))

/-- The real step of `lgB`: `r` is the rounded correction. -/
theorem lgB_real {B b r q : ℝ} (B0 : 0 < B) (B1 : B ≤ 14 / 100) (hb : |b - B| ≤ 1 / 2 ^ 52 * B)
    (hr : |r - b * (b / (1 + b))| ≤ 42 / 10 / 2 ^ 53 * (b * (b / (1 + b))))
    (hq : |q - (b - r)| ≤ 101 / 100 / 2 ^ 53 * |b - r|) :
    |q - B / (1 + B)| ≤ 39 / 10 / 2 ^ 53 * (B / (1 + B)) := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have b0 : 0 < b := by norm_num at b1; linarith only [b1, B0]
  have b3 : b ≤ 141 / 1000 := by norm_num at b2; linarith only [b2, B0, B1]
  have eg : b - b * (b / (1 + b)) = b / (1 + b) := by
    have : (1 : ℝ) + b ≠ 0 := by linarith only [b0]
    field_simp; ring
  -- `g = b/(1 + b)` against `F = B/(1 + B)`
  have hF : 0 < B / (1 + B) := by positivity
  have hg : 0 < b / (1 + b) := by positivity
  have dg : |b / (1 + b) - B / (1 + B)| ≤ 1 / 2 ^ 52 * (B / (1 + B)) := by
    have e : b / (1 + b) - B / (1 + B) = (b - B) / (1 + B) * (1 / (1 + b)) := by
      have : (1 : ℝ) + b ≠ 0 := by linarith only [b0]
      have : (1 : ℝ) + B ≠ 0 := by linarith only [B0]
      field_simp; ring
    have pB : (0 : ℝ) < 1 + B := by linarith only [B0]
    rw [e, abs_mul, abs_div, abs_of_pos pB, abs_of_pos (by positivity : 0 < 1 / (1 + b))]
    have h1 : 1 / (1 + b) ≤ 1 := by rw [div_le_one (by linarith only [b0])]; linarith only [b0]
    have h2 : |b - B| / (1 + B) ≤ 1 / 2 ^ 52 * (B / (1 + B)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hb pB.le
    calc |b - B| / (1 + B) * (1 / (1 + b)) ≤ |b - B| / (1 + B) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact h2
  have ht : b * (b / (1 + b)) ≤ 141 / 1000 * (b / (1 + b)) := mul_le_mul_of_nonneg_right b3 hg.le
  have ht0 : 0 < b * (b / (1 + b)) := mul_pos b0 hg
  set t := b * (b / (1 + b))
  set g := b / (1 + b)
  set F := B / (1 + B)
  obtain ⟨g1, g2⟩ := abs_le.1 dg
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  norm_num at g1 g2 r1 r2
  have hbr : 0 < b - r := by linarith only [eg, r2, ht, hg, ht0]
  rw [abs_of_pos hbr] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  norm_num at q1 q2 ⊢
  rw [abs_le]
  constructor <;> linarith only [q1, q2, g1, g2, r1, r2, ht, ht0, eg, hF, hg]

/-- **`lgB` is `logistic`** within 4 ulps, for `-40 ≤ y ≤ -2`. -/
theorem lgB_ulp {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (h1 : -40 ≤ val y) (h2 : val y ≤ -2) :
    Fin64 (lgB E y) ∧ |val (lgB E y) - logistic (val y)| ≤ 2 ^ (2 : ℤ) * ulp (logistic (val y)) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨hf, he, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩)
  have l1 := two_pow_le_exp (x := val y) 60 (by norm_num; linarith only [h1])
  have l2 : Real.exp (val y) ≤ 14 / 100 := by
    have h3 := Real.exp_neg_one_lt_d9
    have h4 : Real.exp (val y) ≤ Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h2])
    have h5 : Real.exp (-1) * Real.exp (-1) ≤ 0.37 * 0.37 :=
      mul_self_le_mul_self (Real.exp_pos _).le (by linarith only [h3])
    norm_num at h5; linarith only [h4, h5]
  unfold lgB
  set B := Real.exp (val y) with hB
  have B0 : 0 < B := Real.exp_pos _
  set x := E y
  obtain ⟨b1, b2⟩ := abs_le.1 he
  norm_num at b1 b2
  have b0 : 1 / 2 ^ 61 ≤ val x := by norm_num at l1 ⊢; linarith only [b1, l1, B0]
  have bp : 0 < val x := lt_of_lt_of_le (by positivity) b0
  have b3 : val x ≤ 141 / 1000 := by linarith only [b2, l2, B0]
  -- `1 + b`, `b/(1 + b)`, `b·(b/(1 + b))`
  obtain ⟨sf, sv⟩ := add_rel o1 hf
    (by rw [o2, abs_of_pos (by linarith only [bp])]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1) (by linarith only [bp]))
    (by rw [o2, abs_of_pos (by linarith only [bp])]
        exact le_trans (by linarith only [b3] : 1 + val x ≤ 2) (by norm_num))
  rw [o2, abs_of_pos (by linarith only [bp] : 0 < 1 + val x)] at sv
  set s := f64w 0x3ff0000000000000 + x
  have hs := abs_le.1 sv
  have s1 : 9 / 10 ≤ val s := by have := hs.1; norm_num at this; linarith only [this, bp, b3]
  have s2 : val s ≤ 2 := by have := hs.2; norm_num at this; linarith only [this, bp, b3]
  have sp : 0 < val s := by linarith only [s1]
  have qpos : 0 < val x / val s := by positivity
  have qlo : 1 / 2 ^ 62 ≤ val x / val s := by
    rw [le_div_iff₀ sp]; norm_num at b0 ⊢; linarith only [b0, s2]
  have qhi : val x / val s ≤ 1 := by rw [div_le_one sp]; linarith only [b3, s1]
  obtain ⟨df, dv⟩ := div_rel hf sf sp.ne'
    (by rw [abs_of_pos qpos]
        exact le_trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))) qlo)
    (by rw [abs_of_pos qpos]; exact qhi.trans (by norm_num))
  set d := x / s
  have hq := quot_real bp (by linarith only [bp] : 0 < 1 + val x)
    (by rw [sub_self, abs_zero]; positivity) sv dv
  have gp : 0 < val x / (1 + val x) := by positivity
  have glo : 1 / 2 ^ 62 ≤ val x / (1 + val x) := by
    rw [le_div_iff₀ (by linarith only [bp])]; norm_num at b0 ⊢; linarith only [b0, b3]
  have ghi : val x / (1 + val x) ≤ 1 := by
    rw [div_le_one (by linarith only [bp])]; linarith only [bp]
  have G2 : val x / (1 + val x) ≤ val x := by
    rw [div_le_iff₀ (by linarith only [bp])]
    have := mul_pos bp bp
    linarith only [this]
  set g := val x / (1 + val x)
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  norm_num at q1 q2
  have dlo : 1 / 2 ^ 63 ≤ val d := by norm_num at glo ⊢; linarith only [q1, glo, gp]
  have dhi : val d ≤ 2 := by linarith only [q2, ghi, gp]
  have dp : 0 < val d := lt_of_lt_of_le (by positivity) dlo
  have mp : 0 < val x * val d := mul_pos bp dp
  have mlo : 1 / 2 ^ 124 ≤ val x * val d :=
    le_trans (by norm_num) (mul_le_mul b0 dlo (by positivity) bp.le)
  have mhi : val x * val d ≤ 1 :=
    (mul_le_mul b3 dhi dp.le (by norm_num)).trans (by norm_num)
  have rf : Fin64 (x * d) := mul_fin hf df (by
    rw [two_1023, abs_of_pos mp]; exact mhi.trans (by norm_num))
  have rv : |val (x * d) - val x * val d| ≤ 101 / 100 / 2 ^ 53 * (val x * val d) := by
    have := round_rel (z := val x * val d) (by
      rw [abs_of_pos mp]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) mlo)
    rwa [← mul_val rf, abs_of_pos mp] at this
  -- the correction within `4.2u`
  have hr : |val (x * d) - val x * g| ≤ 42 / 10 / 2 ^ 53 * (val x * g) := by
    have m1 := mul_le_mul_of_nonneg_left q1 bp.le
    have m2 := mul_le_mul_of_nonneg_left q2 bp.le
    have m0 : 0 < val x * g := mul_pos bp gp
    obtain ⟨r1, r2⟩ := abs_le.1 rv
    have e1 : val x * (31 / 90071992547409920 * g) = 31 / 90071992547409920 * (val x * g) := by ring
    rw [mul_add, e1] at m1 m2
    set M := val x * val d
    set N := val x * g
    norm_num at r1 r2 ⊢
    rw [abs_le]
    constructor <;> linarith only [m1, m2, r1, r2, m0]
  have t1 : val x * g ≤ 141 / 1000 * val x :=
    le_trans (mul_le_mul_of_nonneg_left (G2.trans b3) bp.le) (by linarith only [bp])
  have t0 : 0 < val x * g := mul_pos bp gp
  have hr' := (abs_le.1 hr).2
  have hr'' := (abs_le.1 hr).1
  norm_num at hr' hr''
  have dfp : 1 / 2 * val x ≤ val x - val (x * d) := by linarith only [hr', t1, t0, bp]
  obtain ⟨ff, fv⟩ := sub_rel hf rf
    (by rw [abs_of_pos (by linarith only [dfp, bp])]
        refine le_trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 62 ≤ 2 ^ 1000)) ?_
        norm_num at b0 ⊢; linarith only [dfp, b0])
    (by rw [abs_of_pos (by linarith only [dfp, bp])]
        exact le_trans (by linarith only [hr'', t0, b3] : val x - val (x * d) ≤ 1) (by norm_num))
  refine ⟨ff, p2_of_rel ?_⟩
  have := lgB_real B0 l2 he hr fv
  rw [abs_of_pos (logistic_pos _), logistic_eq, ← hB]
  exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-! ## `log1pexp` -/

/-- `L z` for `z` near `a`, when the error of `z` counts for 2 ulps of `log(1 + a)` at most. -/
theorem L_ulp {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {z : Binary64}
    (hz : Fin64 z) (hz0 : 0 < val z) {a : ℝ}
    (h : |Real.log (1 + val z) - Real.log (1 + a)| ≤ 2 * ulp (Real.log (1 + a)))
    (h2 : Real.log (1 + val z) ≤ 2 * Real.log (1 + a)) :
    Fin64 (L z) ∧ |val (L z) - Real.log (1 + a)| ≤ 2 ^ (2 : ℤ) * ulp (Real.log (1 + a)) := by
  obtain ⟨lf, lv⟩ := hL.1 z hz (by linarith only [hz0])
  rw [zpow_zero, one_mul] at lv
  have hu := ulp_dbl (Real.log_pos (by linarith only [hz0] : 1 < 1 + val z)) h2
  refine ⟨lf, ?_⟩
  have := abs_sub_le (val (L z)) (Real.log (1 + val z)) (Real.log (1 + a))
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [this, lv, h, hu]

/-- `L_ulp` from a relative error `d` of `z` that counts for `κ·d < 2u`. -/
theorem L_ulp_rel {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {z : Binary64}
    (hz : Fin64 z) {a d κ : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d ≤ 4 / 2 ^ 53)
    (h : |val z - a| ≤ d * a) (hk : a / (1 + a) ≤ κ * Real.log (1 + a))
    (hdk : 101 / 100 * d * κ ≤ 2 / 2 ^ 53) :
    Fin64 (L z) ∧ |val (L z) - Real.log (1 + a)| ≤ 2 ^ (2 : ℤ) * ulp (Real.log (1 + a)) := by
  have hr := log1p_relK ha.le hd0 (hd.trans (by norm_num)) h hk
  have hla : 0 < Real.log (1 + a) := Real.log_pos (by linarith only [ha])
  have hda : d * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right (hd.trans (by norm_num)) ha.le
  have e : 101 / 100 * d * (κ * Real.log (1 + a)) = 101 / 100 * d * κ * Real.log (1 + a) := by ring
  have h1 := mul_le_mul_of_nonneg_right hdk hla.le
  rw [e] at hr
  have hu := ulp_ge' (Real.log (1 + a))
  rw [abs_of_pos hla] at hu
  have h2 : 2 / 2 ^ 53 * Real.log (1 + a) ≤ 1 * Real.log (1 + a) :=
    mul_le_mul_of_nonneg_right (by norm_num) hla.le
  refine L_ulp hL hz (by linarith only [(abs_le.1 h).1, hda, ha]) ?_ ?_
  · have e2 : 2 / 2 ^ 53 * Real.log (1 + a) = 2 * (1 / 2 ^ 53 * Real.log (1 + a)) := by ring
    linarith only [hr, h1, hu, e2]
  · linarith only [(abs_le.1 (hr.trans h1)).2, h2]

/-- **`spQ` is `log1pexp`** within 4 ulps, for `-40 ≤ y ≤ 40`. -/
theorem spQ_ulp {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64} (hy : Fin64 y) (hb : -40 ≤ val y)
    (hb' : val y ≤ 40) :
    Fin64 (spQ E L y) ∧ |val (spQ E L y) - log1pexp (val y)| ≤ 2 ^ (2 : ℤ) * ulp (log1pexp (val y)) := by
  obtain ⟨hf, he, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [hb], by linarith only [hb']⟩)
  have A0 := Real.exp_pos (val y)
  unfold spQ log1pexp
  by_cases h0 : 0 ≤ val y
  · exact L_ulp_rel hL hf A0 (by norm_num) (by norm_num) he (kappa_one (Real.one_le_exp h0))
      (by norm_num)
  · -- `e^y ≤ 1`: `log(1 + b) - log(1 + a)` is at most `b - a`, an ulp of `a ≤ 2·log(1 + a)`
    have hl := Real.log_two_gt_d9
    obtain ⟨-, hu⟩ := hE.1 y hy (by linarith only [hb', hl])
    rw [zpow_zero, one_mul] at hu
    have A1 : Real.exp (val y) ≤ 1 := Real.exp_le_one_iff.2 (not_le.1 h0).le
    have hge := log1p_ge A0.le A1
    set a := Real.exp (val y)
    have hz0 : 0 < val (E y) := by
      have := (abs_le.1 he).1; norm_num at this; linarith only [this, A0]
    have hd := ulp_dbl (v := Real.log (1 + a)) A0 (by linarith only [hge])
    have pa : 0 < 1 + a := by linarith only [A0]
    have pb : 0 < 1 + val (E y) := by linarith only [hz0]
    have lip : |Real.log (1 + val (E y)) - Real.log (1 + a)| ≤ |val (E y) - a| := by
      have k1 := Real.log_le_sub_one_of_pos (div_pos pb pa)
      have k2 := Real.log_le_sub_one_of_pos (div_pos pa pb)
      rw [Real.log_div pb.ne' pa.ne'] at k1
      rw [Real.log_div pa.ne' pb.ne'] at k2
      have e1 : (1 + val (E y)) / (1 + a) - 1 = (val (E y) - a) / (1 + a) := by field_simp; ring
      have e2 : (1 + a) / (1 + val (E y)) - 1 = (a - val (E y)) / (1 + val (E y)) := by
        field_simp; ring
      rw [e1] at k1; rw [e2] at k2
      have m1 : (val (E y) - a) / (1 + a) ≤ |val (E y) - a| := by
        rw [div_le_iff₀ pa]
        have := le_abs_self (val (E y) - a)
        have := mul_nonneg (abs_nonneg (val (E y) - a)) A0.le
        linarith
      have m2 : (a - val (E y)) / (1 + val (E y)) ≤ |val (E y) - a| := by
        rw [div_le_iff₀ pb, abs_sub_comm]
        have := le_abs_self (a - val (E y))
        have := mul_nonneg (abs_nonneg (a - val (E y))) hz0.le
        linarith
      rw [abs_le]; constructor <;> linarith only [k1, k2, m1, m2]
    refine L_ulp hL hf hz0 (lip.trans (hu.trans hd)) ?_
    have h3 := (abs_le.1 (lip.trans he)).2
    norm_num at h3
    linarith only [h3, hge, A0]

end Mathri.Special.Logistic
