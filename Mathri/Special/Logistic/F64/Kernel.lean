/-
The binary64 computations behind every program of the family, in round-to-nearest, with relative
errors (`u = 2^-53`), from any `e^x` (`E`) and `log(1 + x)` (`L`) within one ulp
(`Mathri.Exp.ExpSpec64`, `Mathri.Log1p.Log1pSpec64`):

* `lgQ E y = 1/(1 + E(-y))`, within `2^-50` of `logistic y` for `|y| ≤ 600` (`lgQ_spec`);
* `spQ E L y = L(E y)`, within `2^-50` of `log1pexp y` for `-600 ≤ y ≤ 690` (`spQ_spec`);
* `ltQ L y = L((1 - 2y)/y)` below `1/2`, `L((2y - 1)/(1 - y))` from there on, within `2^-50` of
  `|logit y|` for `2^-1000 ≤ y < 1`, `y ≠ 1/2` (`ltQ_spec`).

No step cancels: `1 - 2y` and `1 - y` are rounded once from exact operands, and `log(1 + t)` for
`t ≥ 0` passes a relative error of `t` on with a factor of about 1 at most
(`Mathri.Special.Logistic.log1p_rel`). The binary32 programs run these kernels.
-/
module

public import Mathri.Special.Logistic.F64.Err
public import Mathri.Log1p.Spec
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs' values -/

/-- `1/(1 + E(-y))`. -/
def lgQ (E : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  f64w 0x3ff0000000000000 / (f64w 0x3ff0000000000000 + E (-y))

/-- `L(E y)`. -/
def spQ (E L : Binary64 → Binary64) (y : Binary64) : Binary64 := L (E y)

/-- `L(|1 - 2y|/min(y, 1 - y))`. -/
def ltQ (L : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if decide (y < f64w 0x3fe0000000000000) then L ((f64w 0x3ff0000000000000 - (y + y)) / y)
  else L (((y + y) - f64w 0x3ff0000000000000) / (f64w 0x3ff0000000000000 - y))

/-- The real step of `lgQ`: `s ≈ 1 + e`, `q ≈ 1/s`. -/
theorem lg_real {A e s q : ℝ} (hA : 0 < A) (he : |e - A| ≤ 1 / 2 ^ 52 * A)
    (hs : |s - (1 + e)| ≤ 101 / 100 / 2 ^ 53 * |1 + e|) (hq : |q - 1 / s| ≤ 101 / 100 / 2 ^ 53 * |1 / s|) :
    |q - 1 / (1 + A)| ≤ 1 / 2 ^ 50 * (1 / (1 + A)) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hA' : 0 < 1 + A := by linarith only [hA]
  have he0 : 0 < 1 + e := by
    have : 1 / 2 ^ 52 * A ≤ A := mul_le_of_le_one_left hA.le (by norm_num)
    linarith only [e1, this]
  rw [abs_of_pos he0] at hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  -- `|s - (1 + A)| ≤ 3.1u(1 + A)`
  have k1 : (1 - 31 / 10 / 2 ^ 53) * (1 + A) ≤ s := by
    have : (1 - 101 / 100 / 2 ^ 53) * (1 + e) ≤ s := by linarith only [s1]
    have h2 : (1 - 101 / 100 / 2 ^ 53) * (1 + (1 - 1 / 2 ^ 52) * A) ≤
        (1 - 101 / 100 / 2 ^ 53) * (1 + e) :=
      mul_le_mul_of_nonneg_left (by linarith only [e1]) (by norm_num)
    norm_num at this h2 ⊢
    linarith only [this, h2, hA]
  have k2 : s ≤ (1 + 31 / 10 / 2 ^ 53) * (1 + A) := by
    have : s ≤ (1 + 101 / 100 / 2 ^ 53) * (1 + e) := by linarith only [s2]
    have h2 : (1 + 101 / 100 / 2 ^ 53) * (1 + e) ≤
        (1 + 101 / 100 / 2 ^ 53) * (1 + (1 + 1 / 2 ^ 52) * A) :=
      mul_le_mul_of_nonneg_left (by linarith only [e2]) (by norm_num)
    norm_num at this h2 ⊢
    linarith only [this, h2, hA]
  have hs0 : 0 < s := lt_of_lt_of_le (mul_pos (by norm_num) hA') k1
  rw [abs_of_pos (by positivity : 0 < 1 / s)] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  -- `1/s` against `1/(1 + A)`
  have r1 : (1 - 32 / 10 / 2 ^ 53) * (1 / (1 + A)) ≤ 1 / s := by
    rw [mul_one_div, div_le_div_iff₀ hA' hs0, one_mul]
    have := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1 - 32 / 10 / 2 ^ 53)
    have h3 : (1 - 32 / 10 / 2 ^ 53 : ℝ) * ((1 + 31 / 10 / 2 ^ 53) * (1 + A)) ≤ 1 * (1 + A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hA'.le
    linarith only [this, h3]
  have r2 : 1 / s ≤ (1 + 32 / 10 / 2 ^ 53) * (1 / (1 + A)) := by
    rw [mul_one_div, div_le_div_iff₀ hs0 hA', one_mul]
    have := mul_le_mul_of_nonneg_left k1 (by norm_num : (0 : ℝ) ≤ 1 + 32 / 10 / 2 ^ 53)
    have h3 : 1 * (1 + A) ≤ (1 + 32 / 10 / 2 ^ 53 : ℝ) * ((1 - 31 / 10 / 2 ^ 53) * (1 + A)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hA'.le
    linarith only [this, h3]
  have hB : 0 < 1 / (1 + A) := by positivity
  set B := 1 / (1 + A)
  set r := 1 / s
  norm_num at q1 q2 r1 r2 ⊢
  rw [abs_le]
  constructor <;> linarith only [q1, q2, r1, r2, hB]

/-- **`lgQ` is `logistic`** within `2^-50`, relatively. -/
theorem lgQ_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (hb : |val y| ≤ 600) :
    Fin64 (lgQ E y) ∧ |val (lgQ E y) - logistic (val y)| ≤ 1 / 2 ^ 50 * logistic (val y) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨hf, he, l1, l2⟩ := exp_rel hE (y := -y) (neg_fin hy)
    (by rw [val_neg hy, abs_neg]; linarith only [hb])
  rw [val_neg hy] at he l1 l2
  replace l2 := exp_le_two_pow' (x := -val y) 900 (by
    norm_num; linarith only [(abs_le.1 hb).1])
  set A := Real.exp (-val y) with hA
  have A0 : 0 < A := Real.exp_pos _
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hm : 1 / 2 ^ 52 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) A0.le
  have p1 : 1 ≤ 1 + val (E (-y)) := by linarith only [e1, hm, A0]
  have p2 : 1 + val (E (-y)) ≤ 2 ^ 902 := by
    have : (1 : ℝ) + 2 * 2 ^ 900 ≤ 2 ^ 902 := by norm_num
    linarith only [e2, hm, l2, this]
  obtain ⟨sf, sv⟩ := add_rel o1 hf (by
      rw [o2, abs_of_pos (by linarith only [p1])]
      exact le_trans (by norm_num) p1)
    (by rw [o2, abs_of_pos (by linarith only [p1])]; exact p2.trans (by norm_num))
  rw [o2] at sv
  set s := f64w 0x3ff0000000000000 + E (-y)
  have sv' := sv
  rw [abs_of_pos (by linarith only [p1] : 0 < 1 + val (E (-y)))] at sv'
  obtain ⟨s1, s2⟩ := abs_le.1 sv'
  have hm2 : 101 / 100 / 2 ^ 53 * (1 + val (E (-y))) ≤ 1 / 2 * (1 + val (E (-y))) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [p1])
  have q1 : 1 / 2 ≤ val s := by linarith only [s1, hm2, p1]
  have q2 : val s ≤ 2 ^ 903 := by
    have : (2 : ℝ) * 2 ^ 902 = 2 ^ 903 := by norm_num
    linarith only [s2, hm2, p2, this]
  have hs0 : 0 < val s := by linarith only [q1]
  have r1 : 1 / 2 ^ 1000 ≤ |val (f64w 0x3ff0000000000000) / val s| := by
    rw [o2, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le hs0
    exact q2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have r2 : |val (f64w 0x3ff0000000000000) / val s| ≤ 2 ^ 1023 := by
    rw [o2, abs_of_pos (by positivity), div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
    have h2 : (1 : ℝ) ≤ 2 ^ 1023 * (1 / 2) := by norm_num
    linarith only [this, h2]
  obtain ⟨qf, qv⟩ := div_rel o1 sf hs0.ne' r1 r2
  rw [o2] at qv
  exact ⟨qf, lg_real A0 he sv qv⟩

/-- `log(1 + a)` for `a` between `2^-1000` and `2^1010`: its ulp is relative, and it is at least
`2^-1001`. -/
theorem L_rel {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {z : Binary64}
    (hz : Fin64 z) {a d : ℝ} (ha : 1 / 2 ^ 900 ≤ a) (hd0 : 0 ≤ d) (hd : d ≤ 4 / 2 ^ 53)
    (h : |val z - a| ≤ d * a) :
    Fin64 (L z) ∧ |val (L z) - Real.log (1 + a)| ≤ (102 / 100 * d + 21 / 10 / 2 ^ 53) *
      Real.log (1 + a) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hda : d * a ≤ 1 / 2 * a :=
    mul_le_mul_of_nonneg_right (hd.trans (by norm_num)) ha0.le
  have hz0 : 1 / 2 * a ≤ val z := by linarith only [h1, hda]
  have hz0' : 0 < val z := by linarith only [hz0, ha0]
  obtain ⟨lf, lv⟩ := hL.1 z hz (by linarith only [hz0'])
  rw [zpow_zero, one_mul] at lv
  have hr := log1p_rel ha0.le hd0 (hd.trans (by norm_num)) h
  have hlow : 1 / 2 ^ 1000 ≤ Real.log (1 + val z) := by
    have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 902 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e : (1 : ℝ) / 2 ^ 902 = 1 / 4 * (1 / 2 ^ 900) := by norm_num
    by_cases hz1 : val z ≤ 1
    · have := log1p_ge hz0'.le hz1
      linarith only [this, hz0, ha, h3, e]
    · push Not at hz1
      have h4 := log1p_ge (a := 1) (by norm_num) le_rfl
      have h5 : Real.log (1 + 1) ≤ Real.log (1 + val z) :=
        Real.log_le_log (by norm_num) (by linarith only [hz1])
      have h6 : (1 : ℝ) / 2 ^ 902 ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact le_self_pow₀ (by norm_num) (by norm_num)
      exact (h3.trans h6).trans (h4.trans h5)
  have hlp : 0 < Real.log (1 + val z) := lt_of_lt_of_le (by positivity) hlow
  have hu := ulp_rel (z := Real.log (1 + val z)) (by rwa [abs_of_pos hlp])
  rw [abs_of_pos hlp] at hu
  refine ⟨lf, ?_⟩
  have hla : 0 < Real.log (1 + a) := Real.log_pos (by linarith only [ha0])
  have hdl : d * Real.log (1 + a) ≤ 4 / 2 ^ 53 * Real.log (1 + a) :=
    mul_le_mul_of_nonneg_right hd hla.le
  have hdl0 : 0 ≤ d * Real.log (1 + a) := mul_nonneg hd0 hla.le
  set F := Real.log (1 + a)
  set G := Real.log (1 + val z)
  obtain ⟨g1, g2⟩ := abs_le.1 hr
  obtain ⟨g3, g4⟩ := abs_le.1 (lv.trans hu)
  set D := d * F
  have e1 : 101 / 100 * d * F = 101 / 100 * D := by ring
  have e2 : (102 / 100 * d + 21 / 10 / 2 ^ 53) * F = 102 / 100 * D + 21 / 10 / 2 ^ 53 * F := by ring
  rw [e1] at g1 g2
  rw [e2, abs_le]
  norm_num at g1 g2 g3 g4 hdl ⊢
  constructor <;> linarith only [g1, g2, g3, g4, hdl, hdl0, hla]

/-- **`spQ` is `log1pexp`** within `2^-50`, relatively. -/
theorem spQ_spec {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64} (hy : Fin64 y) (hb : -600 ≤ val y)
    (hb' : val y ≤ 690) :
    Fin64 (spQ E L y) ∧ |val (spQ E L y) - log1pexp (val y)| ≤ 1 / 2 ^ 50 * log1pexp (val y) := by
  obtain ⟨hf, he, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [hb], hb'⟩)
  have l1 := two_pow_le_exp (x := val y) 900 (by norm_num; linarith only [hb])
  obtain ⟨lf, lv⟩ := L_rel hL hf l1 (by norm_num) (by norm_num) he
  refine ⟨lf, lv.trans ?_⟩
  have := log1pexp_pos (val y)
  unfold log1pexp at this ⊢
  exact mul_le_mul_of_nonneg_right (by norm_num) this.le

/-- `L(n/d)` for the rounded `n` and `d`. -/
theorem L_quot {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {a b : Binary64}
    (fa : Fin64 a) (fb : Fin64 b) {n d : ℝ} (hn : 1 / 2 ^ 60 ≤ n) (hn1 : n ≤ 1)
    (hd : 1 / 2 ^ 1000 ≤ d) (hd1 : d ≤ 1)
    (h1 : |val a - n| ≤ 101 / 100 / 2 ^ 53 * n) (h2 : |val b - d| ≤ 101 / 100 / 2 ^ 53 * d) :
    Fin64 (L (a / b)) ∧
      |val (L (a / b)) - Real.log (1 + n / d)| ≤ 1 / 2 ^ 50 * Real.log (1 + n / d) := by
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have m1 : 101 / 100 / 2 ^ 53 * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by norm_num) n0.le
  have m2 : 101 / 100 / 2 ^ 53 * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right (by norm_num) d0.le
  have p1 : 1 / 2 ^ 61 ≤ val a := by
    have : (1 : ℝ) / 2 ^ 61 = 1 / 2 * (1 / 2 ^ 60) := by norm_num
    linarith only [this, a1, m1, hn]
  have p2 : val a ≤ 2 := by linarith only [a2, m1, hn1]
  have p3 : 1 / 2 ^ 1001 ≤ val b := by
    have : (1 : ℝ) / 2 ^ 1001 = 1 / 2 * (1 / 2 ^ 1000) := by norm_num
    linarith only [this, b1, m2, hd]
  have p4 : val b ≤ 2 := by linarith only [b2, m2, hd1]
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) p1
  have b0 : 0 < val b := lt_of_lt_of_le (by positivity) p3
  have q1 : 1 / 2 ^ 1000 ≤ |val a / val b| := by
    rw [abs_of_pos (by positivity), le_div_iff₀ b0]
    have t : (1 : ℝ) / 2 ^ 1000 * val b ≤ 1 / 2 ^ 1000 * 2 :=
      mul_le_mul_of_nonneg_left p4 (by positivity)
    have t2 : (1 : ℝ) / 2 ^ 1000 * 2 ≤ 1 / 2 ^ 61 := by norm_num
    linarith only [t, t2, p1]
  have q2 : |val a / val b| ≤ 2 ^ 1023 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ b0]
    have t : (2 : ℝ) ^ 1023 * (1 / 2 ^ 1001) ≤ 2 ^ 1023 * val b :=
      mul_le_mul_of_nonneg_left p3 (by positivity)
    have t2 : (2 : ℝ) ≤ 2 ^ 1023 * (1 / 2 ^ 1001) := by norm_num
    linarith only [t, t2, p2]
  obtain ⟨qf, qv⟩ := div_rel fa fb b0.ne' q1 q2
  have hq := quot_real n0 d0 h1 h2 qv
  have hlow : 1 / 2 ^ 900 ≤ n / d := by
    rw [le_div_iff₀ d0]
    have t : (1 : ℝ) / 2 ^ 900 * d ≤ 1 / 2 ^ 900 * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
    have t2 : (1 : ℝ) / 2 ^ 900 * 1 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [t, t2, hn]
  obtain ⟨lf, lv⟩ := L_rel hL qf hlow (by norm_num) (by norm_num) hq
  refine ⟨lf, lv.trans ?_⟩
  have hp : 0 < n / d := by positivity
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos (by linarith only [hp])).le

/-- **`ltQ` is `|logit|`** within `2^-50`, relatively, for `2^-1000 ≤ y < 1`, `y ≠ 1/2`. -/
theorem ltQ_spec {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64}
    (hy : Fin64 y) (h0 : 1 / 2 ^ 1000 ≤ val y) (h1 : val y < 1) (hh : val y ≠ 1 / 2) :
    Fin64 (ltQ L y) ∧ |val (ltQ L y) - (|logit (val y)|)| ≤ 1 / 2 ^ 50 * |logit (val y)| ∧
      (val y < 1 / 2 → logit (val y) < 0) ∧ (1 / 2 < val y → 0 < logit (val y)) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨c1, c2⟩ := half_spec
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) h0
  -- `2y` is exact
  have f2 : Fin64 (y + y) := add_fin hy hy (by
    rw [two_1023, abs_of_pos (by linarith only [y0])]
    exact le_trans (by linarith only [h1]) (by norm_num : (2 : ℝ) ≤ 2 ^ 1023))
  have v2 : val (y + y) = 2 * val y := by
    rw [add_exact f2 (by
      obtain ⟨m, e, hx, hm, he⟩ := onGrid_val hy
      refine ⟨m, e + 1, ?_, hm, by omega⟩
      rw [hx, zpow_add_one₀ (by norm_num)]; ring)]
    ring
  -- `|1 - 2y| ≥ 2^-53`
  have gap : 1 / 2 ^ 60 ≤ |1 - 2 * val y| := by
    by_cases hq : 1 / 4 ≤ val y
    · obtain ⟨n, hn⟩ := grid_quarter hy hq
      have e : 1 - 2 * val y = ((2 ^ 53 - n : ℤ) : ℝ) * (1 / 2 ^ 53) := by
        rw [hn]; push_cast; ring
      have hne : (2 ^ 53 - n : ℤ) ≠ 0 := by
        intro hc
        rw [hc] at e
        exact hh (by push_cast at e; linarith only [e])
      have h1' : (1 : ℝ) ≤ |((2 ^ 53 - n : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
      have := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      exact le_trans (by norm_num) this
    · push Not at hq
      rw [abs_of_pos (by linarith only [hq])]
      have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
      linarith only [hq, this]
  have weak : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
  unfold ltQ
  by_cases hlt : val y < 1 / 2
  · rw [ite_eq_left (decide_eq_true ((lt_iff hy c1).2 (by rw [c2]; exact hlt)))]
    have np : 0 < 1 - 2 * val y := by linarith only [hlt]
    rw [abs_of_pos np] at gap
    obtain ⟨nf, nv⟩ := sub_rel o1 f2
      (by rw [o2, v2, abs_of_pos np]; exact weak.trans gap)
      (by rw [o2, v2, abs_of_pos np]; linarith only [y0, big])
    rw [o2, v2, abs_of_pos np] at nv
    obtain ⟨lf, lv⟩ := L_quot hL nf hy gap (by linarith only [y0]) h0 h1.le nv
      (by rw [sub_self, abs_zero]; positivity)
    have hneg : 0 < Real.log (1 + (1 - 2 * val y) / val y) :=
      Real.log_pos (by have : 0 < (1 - 2 * val y) / val y := by positivity
                       linarith only [this])
    rw [logit_lo y0 h1, abs_neg, abs_of_pos hneg]
    exact ⟨lf, lv, fun _ => by linarith only [hneg], fun h => absurd h (by linarith only [hlt])⟩
  · have hgt : 1 / 2 < val y := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hh)
    rw [ite_eq_right (by
      rw [decide_eq_true_eq]
      exact fun h => hlt (by have := (lt_iff hy c1).1 h; rwa [c2] at this))]
    have np : 0 < 2 * val y - 1 := by linarith only [hgt]
    have dp : 0 < 1 - val y := by linarith only [h1]
    rw [abs_sub_comm, abs_of_pos np] at gap
    -- `1 - y ≥ 2^-54`
    have gap2 : 1 / 2 ^ 54 ≤ 1 - val y := by
      obtain ⟨n, hn⟩ := grid_quarter hy (by linarith only [hgt])
      have e : 1 - val y = ((2 ^ 54 - n : ℤ) : ℝ) * (1 / 2 ^ 54) := by rw [hn]; push_cast; ring
      have hp : (0 : ℤ) < 2 ^ 54 - n := by
        rw [e] at dp
        exact_mod_cast pos_of_mul_pos_left dp (by positivity)
      have h1' : (1 : ℝ) ≤ ((2 ^ 54 - n : ℤ) : ℝ) := by exact_mod_cast hp
      rw [e]
      have := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 54)
      linarith only [this]
    have weak2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 54 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨nf, nv⟩ := sub_rel f2 o1
      (by rw [o2, v2, abs_of_pos np]; exact weak.trans gap)
      (by rw [o2, v2, abs_of_pos np]; linarith only [h1, big])
    rw [o2, v2, abs_of_pos np] at nv
    obtain ⟨df, dv⟩ := sub_rel o1 hy
      (by rw [o2, abs_of_pos dp]; exact weak2.trans gap2)
      (by rw [o2, abs_of_pos dp]; linarith only [y0, big])
    rw [o2, abs_of_pos dp] at dv
    obtain ⟨lf, lv⟩ := L_quot hL nf df gap (by linarith only [h1]) (weak2.trans gap2)
      (by linarith only [y0]) nv dv
    have hpos : 0 < Real.log (1 + (2 * val y - 1) / (1 - val y)) :=
      Real.log_pos (by have : 0 < (2 * val y - 1) / (1 - val y) := by positivity
                       linarith only [this])
    rw [logit_hi h1, abs_of_pos hpos]
    exact ⟨lf, lv, fun h => absurd h (by linarith only [hgt]), fun _ => hpos⟩

end Mathri.Special.Logistic
