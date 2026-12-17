/-
The error of `powf`'s core (`Mathri.Pow.pwMag`) before its tail.

With `X = |x|` and `Y` the exponent, `ℓ = log2 X`, the kernel of `log2f` gives `L` within
`7·2^-53·|ℓ| + 8η` of `ℓ` (`Mathri.Log2.l2Ker_spec`), and `t = RN(Y·L)`. For `|Y| ≤ 2^128`
(`pw_t_real`):

* `-151 ≤ t < 128`: `|t - Y·ℓ| ≤ 2^-42` (`|Y·L| ≤ 152`, so `|Y·ℓ| ≤ 153`);
* `t < -151`: `Y·ℓ < -150.9`, so `X^Y < 2^-150`, which rounds to `+0`;
* `t ≥ 128`: `Y·ℓ ≥ 128 - 2^-42`, so `X^Y` is beyond the overflow threshold.

On the middle range the exponential `E` of `exp2f`'s core is within `3·2^-53·2^t` of `2^t`
(`Mathri.Pow.pwE_spec`), so within `2^-41·X^Y` of `X^Y = 2^(Y·ℓ)` (`pwCore_spec`).
-/
module

public import Mathri.Pow.F32.Red
public import Mathri.Pow.Spec
public import Mathri.Log2.F32.Spec
import Mathri.Real.Exp2
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The real part of the bound on `t`. -/
private theorem pw_t_real {u η Y ℓ L tv : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200)
    (hL : |L - ℓ| ≤ 7 * u * |ℓ| + 8 * η) (hY : |Y| ≤ 2 ^ 128)
    (ht : |tv - Y * L| ≤ u * |Y * L| + η) :
    (-151 ≤ tv → tv < 128 → |tv - Y * ℓ| ≤ 1 / 2 ^ 42) ∧
      (tv < -151 → Y * ℓ < -150.9) ∧ (128 ≤ tv → 128 - 1 / 2 ^ 42 ≤ Y * ℓ) := by
  -- `|Y·L - Y·ℓ| ≤ 7u·|Y·ℓ| + ε0`
  have hε0 : |Y| * (8 * η) ≤ 1 / 2 ^ 60 := by
    have h1 : |Y| * (8 * η) ≤ 2 ^ 128 * (8 * (1 / 2 ^ 200)) :=
      mul_le_mul hY (by linarith) (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ 128 * (8 * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  have hd : |Y * L - Y * ℓ| ≤ 7 * u * |Y * ℓ| + 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    rw [mul_add] at this
    have e : |Y| * (7 * u * |ℓ|) = 7 * u * |Y * ℓ| := by rw [abs_mul]; ring
    linarith
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hu0 : 0 ≤ u := by positivity
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · -- `|Y·L| ≤ 152`, then `|Y·ℓ| ≤ 153`
    have hYL : |Y * L| ≤ 152 := by
      by_contra hc
      push Not at hc
      rcases le_or_gt 0 (Y * L) with h0 | h0
      · rw [abs_of_nonneg h0] at ht1 hc
        rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h0] at ht2 hc
        rw [hu] at ht2; nlinarith
    have hYl : |Y * ℓ| ≤ 153 := by
      have := abs_sub_abs_le_abs_sub (Y * ℓ) (Y * L)
      rw [abs_sub_comm] at this
      have : |Y * ℓ| * (1 - 7 * u) ≤ 152 + 1 / 2 ^ 60 := by nlinarith
      rw [hu] at this; nlinarith
    rw [abs_le]
    rw [hu] at ht1 ht2 hd1 hd2
    have h3 : 0 ≤ |Y * L| := abs_nonneg _
    have h4 : 0 ≤ |Y * ℓ| := abs_nonneg _
    constructor <;> nlinarith
  · by_contra hc
    push Not at hc
    rcases le_or_gt 0 (Y * ℓ) with h0 | h0
    · rw [abs_of_nonneg h0] at hd1
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht1; rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h5] at ht1; rw [hu] at ht1 hd1; nlinarith
    · rw [abs_of_neg h0] at hd1
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht1; rw [hu] at ht1; nlinarith
      · rw [abs_of_neg h5] at ht1; rw [hu] at ht1 hd1; nlinarith
  · by_contra hc
    push Not at hc
    rcases le_or_gt 0 (Y * ℓ) with h0 | h0
    · rw [abs_of_nonneg h0] at hd2
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht2; rw [hu] at ht2 hd2; nlinarith
      · rw [abs_of_neg h5] at ht2; rw [hu] at ht2; nlinarith
    · rw [abs_of_neg h0] at hd2
      rcases le_or_gt 0 (Y * L) with h5 | h5
      · rw [abs_of_nonneg h5] at ht2; rw [hu] at ht2 hd2; nlinarith
      · rw [abs_of_neg h5] at ht2; rw [hu] at ht2; nlinarith

/-- `X^Y = 2^(Y·log2 X)` for `X > 0`. -/
theorem rpow_eq_two_rpow {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    X ^ Y = (2 : ℝ) ^ (Y * Real.logb 2 X) := by
  rw [Real.rpow_def_of_pos hX, Mathri.Real.two_rpow_eq, Real.logb]
  congr 1
  field_simp [(Mathri.Real.log2_pos).ne']

/-- `|2^d - 1| ≤ 2^-42·1.4` for `|d| ≤ 2^-42`. -/
private theorem two_rpow_sub_one_42 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 42) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 42 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 42 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 42 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 42 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- What `powf`'s core needs of its binary64 `log2` kernel: finite and within `7·u·|log2 x| + 8η`. -/
def PwLogSpec (lg : Binary32 → Binary64) : Prop :=
  ∀ {x : Binary32}, F32.Fin32 x → 0 < F32.val x →
    Fin64 (lg x) ∧ |val (lg x) - Real.logb 2 (F32.val x)| ≤ 7 * u * |Real.logb 2 (F32.val x)| + 8 * η

/-- `Mathri.Log2.l2KerF W` meets `PwLogSpec`. -/
theorem l2KerF_pwLogSpec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) : PwLogSpec (Mathri.Log2.l2KerF W) := by
  intro x hxf hx0
  obtain ⟨hLf, hLb⟩ := Mathri.Log2.l2Ker_spec hL hxf hx0
  refine ⟨hLf, hLb.trans ?_⟩
  have : (if |F32.val x - 1| < 1 / 32 then (7 : ℝ) else 7 / 4) ≤ 7 := by split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ u))
    (abs_nonneg (Real.logb 2 (F32.val x)))
  linarith only [this]

/-- Error of the Estrin inner polynomial `c1 + w·((c2 + w·c3) + w²·((c4 + w·c5) + w²·(c6 + w·c7)))`
against `l2InnerR` on `|w| ≤ 1/256`. -/
private theorem pwLogInner_real {w c1 c2 c3 c4 c5 c6 c7 w2 m3 p23 m5 p45 m7 p67 m67 q47 m47 q27 m27 a1 : ℝ}
    (hw : |w| ≤ 1 / 256)
    (hc1 : |c1| ≤ 1443 / 1000) (hc2 : |c2| ≤ 73 / 100) (hc3 : |c3| ≤ 49 / 100)
    (hc4 : |c4| ≤ 37 / 100) (hc5 : |c5| ≤ 29 / 100) (hc6 : |c6| ≤ 1 / 4) (hc7 : |c7| ≤ 21 / 100)
    (ew2 : |w2 - w * w| ≤ u * |w * w| + η)
    (em3 : |m3 - w * c3| ≤ u * |w * c3| + η) (ep23 : |p23 - (c2 + m3)| ≤ u * |c2 + m3| + η)
    (em5 : |m5 - w * c5| ≤ u * |w * c5| + η) (ep45 : |p45 - (c4 + m5)| ≤ u * |c4 + m5| + η)
    (em7 : |m7 - w * c7| ≤ u * |w * c7| + η) (ep67 : |p67 - (c6 + m7)| ≤ u * |c6 + m7| + η)
    (em67 : |m67 - w2 * p67| ≤ u * |w2 * p67| + η) (eq47 : |q47 - (p45 + m67)| ≤ u * |p45 + m67| + η)
    (em47 : |m47 - w2 * q47| ≤ u * |w2 * q47| + η) (eq27 : |q27 - (p23 + m47)| ≤ u * |p23 + m47| + η)
    (em27 : |m27 - w * q27| ≤ u * |w * q27| + η) (ea1 : |a1 - (c1 + m27)| ≤ u * |c1 + m27| + η) :
    |a1 - Mathri.Log2.l2InnerR c1 c2 c3 c4 c5 c6 c7 w| ≤ 147 / 100 / 2 ^ 53 ∧ |a1| ≤ 145 / 100 := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  rw [hu] at ew2 em3 ep23 em5 ep45 em7 ep67 em67 eq47 em47 eq27 em27 ea1
  have hw2 : |w * w| ≤ 1 / 65536 := by have := pm hw hw; linarith only [this]
  have dw2 : |w2 - w * w| ≤ 1 / 2 ^ 68 := by linarith only [ew2, hw2, hη]
  have aw2 : |w2| ≤ 1 / 65000 := by have := abs_le_of_sub dw2; linarith only [this, hw2]
  -- `p67 ≈ c6 + w·c7`
  have am7 : |w * c7| ≤ 1 / 1000 := by have := pm hw hc7; linarith only [this]
  have dm7 : |m7 - w * c7| ≤ 1 / 2 ^ 62 := by linarith only [em7, am7, hη]
  have bm7 : |m7| ≤ 2 / 1000 := by have := abs_le_of_sub dm7; linarith only [this, am7]
  have ap67' : |c6 + m7| ≤ 26 / 100 := by have := abs_add_le c6 m7; linarith only [this, hc6, bm7]
  have dp67 : |p67 - (c6 + w * c7)| ≤ 3 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le p67 (c6 + m7) (c6 + w * c7)
    rw [show c6 + m7 - (c6 + w * c7) = m7 - w * c7 by ring] at h1
    linarith only [h1, ep67, ap67', dm7, hη]
  have ap67 : |p67| ≤ 27 / 100 := by
    have h1 := abs_le_of_sub dp67; have h2 := abs_add_le c6 (w * c7); linarith only [h1, h2, hc6, am7]
  -- `p45 ≈ c4 + w·c5`
  have am5 : |w * c5| ≤ 2 / 1000 := by have := pm hw hc5; linarith only [this]
  have dm5 : |m5 - w * c5| ≤ 1 / 2 ^ 61 := by linarith only [em5, am5, hη]
  have bm5 : |m5| ≤ 3 / 1000 := by have := abs_le_of_sub dm5; linarith only [this, am5]
  have ap45' : |c4 + m5| ≤ 38 / 100 := by have := abs_add_le c4 m5; linarith only [this, hc4, bm5]
  have dp45 : |p45 - (c4 + w * c5)| ≤ 4 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le p45 (c4 + m5) (c4 + w * c5)
    rw [show c4 + m5 - (c4 + w * c5) = m5 - w * c5 by ring] at h1
    linarith only [h1, ep45, ap45', dm5, hη]
  have ap45 : |p45| ≤ 39 / 100 := by
    have h1 := abs_le_of_sub dp45; have h2 := abs_add_le c4 (w * c5); linarith only [h1, h2, hc4, am5]
  -- `p23 ≈ c2 + w·c3`
  have am3 : |w * c3| ≤ 2 / 1000 := by have := pm hw hc3; linarith only [this]
  have dm3 : |m3 - w * c3| ≤ 1 / 2 ^ 61 := by linarith only [em3, am3, hη]
  have bm3 : |m3| ≤ 3 / 1000 := by have := abs_le_of_sub dm3; linarith only [this, am3]
  have ap23' : |c2 + m3| ≤ 74 / 100 := by have := abs_add_le c2 m3; linarith only [this, hc2, bm3]
  have dp23 : |p23 - (c2 + w * c3)| ≤ 8 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le p23 (c2 + m3) (c2 + w * c3)
    rw [show c2 + m3 - (c2 + w * c3) = m3 - w * c3 by ring] at h1
    linarith only [h1, ep23, ap23', dm3, hη]
  have ap23 : |p23| ≤ 75 / 100 := by
    have h1 := abs_le_of_sub dp23; have h2 := abs_add_le c2 (w * c3); linarith only [h1, h2, hc2, am3]
  -- `q47 ≈ (c4 + w·c5) + w²·(c6 + w·c7)`
  set P47 := (c4 + w * c5) + w * w * (c6 + w * c7)
  have aP47 : |P47| ≤ 39 / 100 := by
    have h1 := abs_add_le (c4 + w * c5) (w * w * (c6 + w * c7))
    have h2 := abs_add_le c4 (w * c5)
    have h3 := pm hw2 (show |c6 + w * c7| ≤ 27 / 100 by have := abs_add_le c6 (w * c7); linarith only [this, hc6, am7])
    linarith only [h1, h2, h3, hc4, am5]
  have dm67_1 : |w2 * p67 - w * w * (c6 + w * c7)| ≤ 1 / 2 ^ 67 := by
    have := err_mul dw2 dp67 hw2 ap67; linarith only [this]
  have am67_0 : |w2 * p67| ≤ 1 / 200000 := by have := pm aw2 ap67; linarith only [this]
  have dm67 : |m67 - w * w * (c6 + w * c7)| ≤ 1 / 2 ^ 66 := by
    have := abs_sub_le m67 (w2 * p67) (w * w * (c6 + w * c7))
    linarith only [this, em67, am67_0, dm67_1, hη]
  have bm67 : |m67| ≤ 1 / 100000 := by
    have := abs_le_of_sub dm67
    have := pm hw2 (show |c6 + w * c7| ≤ 27 / 100 by have := abs_add_le c6 (w * c7); linarith only [this, hc6, am7])
    linarith only [‹|m67| ≤ _›, this]
  have aq47' : |p45 + m67| ≤ 4 / 10 := by have := abs_add_le p45 m67; linarith only [this, ap45, bm67]
  have dq47 : |q47 - P47| ≤ 9 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le q47 (p45 + m67) P47
    have h2 : p45 + m67 - P47 = (p45 - (c4 + w * c5)) + (m67 - w * w * (c6 + w * c7)) := by ring
    rw [h2] at h1
    have h3 := abs_add_le (p45 - (c4 + w * c5)) (m67 - w * w * (c6 + w * c7))
    linarith only [h1, h3, eq47, aq47', dp45, dm67, hη]
  have aq47 : |q47| ≤ 4 / 10 := by have := abs_le_of_sub dq47; linarith only [this, aP47]
  -- `q27 ≈ (c2 + w·c3) + w²·P47`
  set P27 := (c2 + w * c3) + w * w * P47
  have aP27 : |P27| ≤ 75 / 100 := by
    have h1 := abs_add_le (c2 + w * c3) (w * w * P47)
    have h2 := abs_add_le c2 (w * c3)
    have h3 := pm hw2 aP47
    linarith only [h1, h2, h3, hc2, am3]
  have dm47_1 : |w2 * q47 - w * w * P47| ≤ 1 / 2 ^ 66 := by
    have := err_mul dw2 dq47 hw2 aq47; linarith only [this]
  have am47_0 : |w2 * q47| ≤ 1 / 150000 := by have := pm aw2 aq47; linarith only [this]
  have dm47 : |m47 - w * w * P47| ≤ 1 / 2 ^ 65 := by
    have := abs_sub_le m47 (w2 * q47) (w * w * P47)
    linarith only [this, em47, am47_0, dm47_1, hη]
  have bm47 : |m47| ≤ 1 / 100000 := by
    have := abs_le_of_sub dm47; have := pm hw2 aP47; linarith only [‹|m47| ≤ _›, this]
  have aq27' : |p23 + m47| ≤ 76 / 100 := by have := abs_add_le p23 m47; linarith only [this, ap23, bm47]
  have dq27 : |q27 - P27| ≤ 16 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le q27 (p23 + m47) P27
    have h2 : p23 + m47 - P27 = (p23 - (c2 + w * c3)) + (m47 - w * w * P47) := by ring
    rw [h2] at h1
    have h3 := abs_add_le (p23 - (c2 + w * c3)) (m47 - w * w * P47)
    linarith only [h1, h3, eq27, aq27', dp23, dm47, hη]
  have aq27 : |q27| ≤ 76 / 100 := by have := abs_le_of_sub dq27; linarith only [this, aP27]
  -- `m27 ≈ w·P27`, `a1 ≈ c1 + m27`
  have dm27_1 : |w * q27 - w * P27| ≤ 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul hw dq27 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have am27_0 : |w * q27| ≤ 3 / 1000 := by have := pm hw aq27; linarith only [this]
  have dm27 : |m27 - w * P27| ≤ 1 / 2 ^ 59 := by
    have := abs_sub_le m27 (w * q27) (w * P27)
    linarith only [this, em27, am27_0, dm27_1, hη]
  have bm27 : |m27| ≤ 4 / 1000 := by
    have := abs_le_of_sub dm27; have := pm hw aP27; linarith only [‹|m27| ≤ _›, this]
  have aa1' : |c1 + m27| ≤ 1448 / 1000 := by have := abs_add_le c1 m27; linarith only [this, hc1, bm27]
  have heq : Mathri.Log2.l2InnerR c1 c2 c3 c4 c5 c6 c7 w = c1 + w * P27 := by
    unfold Mathri.Log2.l2InnerR; ring
  rw [heq]
  have da1 : |a1 - (c1 + w * P27)| ≤ 147 / 100 / 2 ^ 53 := by
    have h1 := abs_sub_le a1 (c1 + m27) (c1 + w * P27)
    rw [show c1 + m27 - (c1 + w * P27) = m27 - w * P27 by ring] at h1
    linarith only [h1, ea1, aa1', dm27, hη]
  refine ⟨da1, ?_⟩
  have := abs_le_of_sub da1
  have := abs_add_le c1 (w * P27)
  have := pm hw aP27
  linarith only [‹|a1| ≤ _›, ‹|c1 + w * P27| ≤ _›, ‹|w * P27| ≤ _›, hc1]

/-- **The Estrin `log2` kernel** meets `PwLogSpec` (`7·u·|log2 x| + 8η`). -/
theorem pwLog_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) : PwLogSpec (pwLog W) := by
  have htl : Mathri.Log2.L2TailOK (pwLogTail W) (35 / 10 / 2 ^ 53) := by
    intro w ll hwf hw hllf hll
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hL.bnd
    have hdec := hL.dec
    simp only [Bool.and_eq_true] at hdec
    obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hdec
    obtain ⟨f1, v1⟩ := of_decodes d1
    obtain ⟨f2, v2⟩ := of_decodes d2
    obtain ⟨f3, v3⟩ := of_decodes d3
    obtain ⟨f4, v4⟩ := of_decodes d4
    obtain ⟨f5, v5⟩ := of_decodes d5
    obtain ⟨f6, v6⟩ := of_decodes d6
    obtain ⟨f7, v7⟩ := of_decodes d7
    have cast_le : ∀ {q c : ℚ}, |q| ≤ c → |(q : ℝ)| ≤ c := fun h => by
      have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
    have r1 := cast_le hc1; have r2 := cast_le hc2; have r3 := cast_le hc3
    have r4 := cast_le hc4; have r5 := cast_le hc5; have r6 := cast_le hc6; have r7 := cast_le hc7
    push_cast at r1 r2 r3 r4 r5 r6 r7
    have b1 : |val (f64w W.wC1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
    have b2 : |val (f64w W.wC2)| ≤ 73 / 100 := by rw [v2]; exact r2
    have b3 : |val (f64w W.wC3)| ≤ 49 / 100 := by rw [v3]; exact r3
    have b4 : |val (f64w W.wC4)| ≤ 37 / 100 := by rw [v4]; exact r4
    have b5 : |val (f64w W.wC5)| ≤ 29 / 100 := by rw [v5]; exact r5
    have b6 : |val (f64w W.wC6)| ≤ 1 / 4 := by rw [v6]; exact r6
    have b7 : |val (f64w W.wC7)| ≤ 21 / 100 := by rw [v7]; exact r7
    obtain ⟨fw2, ew2, aw2⟩ := rn_mul hwf hwf hw hw (by norm_num)
    obtain ⟨fm3, em3, am3⟩ := rn_mul hwf f3 hw b3 (by norm_num)
    obtain ⟨fp23, ep23, ap23⟩ := rn_add f2 fm3 b2 am3 (by norm_num)
    obtain ⟨fm5, em5, am5⟩ := rn_mul hwf f5 hw b5 (by norm_num)
    obtain ⟨fp45, ep45, ap45⟩ := rn_add f4 fm5 b4 am5 (by norm_num)
    obtain ⟨fm7, em7, am7⟩ := rn_mul hwf f7 hw b7 (by norm_num)
    obtain ⟨fp67, ep67, ap67⟩ := rn_add f6 fm7 b6 am7 (by norm_num)
    obtain ⟨fm67, em67, am67⟩ := rn_mul fw2 fp67 aw2 ap67 (by norm_num)
    obtain ⟨fq47, eq47, aq47⟩ := rn_add fp45 fm67 ap45 am67 (by norm_num)
    obtain ⟨fm47, em47, am47⟩ := rn_mul fw2 fq47 aw2 aq47 (by norm_num)
    obtain ⟨fq27, eq27, aq27⟩ := rn_add fp23 fm47 ap23 am47 (by norm_num)
    obtain ⟨fm27, em27, am27⟩ := rn_mul hwf fq27 hw aq27 (by norm_num)
    obtain ⟨fa1, ea1, aa1⟩ := rn_add f1 fm27 b1 am27 (by norm_num)
    obtain ⟨fp, ep, -⟩ := rn_mul hwf fa1 hw aa1 (by norm_num)
    rw [v1, v2, v3, v4, v5, v6, v7] at *
    obtain ⟨hi1, hi2⟩ := pwLogInner_real hw r1 r2 r3 r4 r5 r6 r7 ew2 em3 ep23 em5 ep45 em7 ep67
      em67 eq47 em47 eq27 em27 ea1
    have hq : |val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤
        292 / 100 / 2 ^ 53 * |val w| + η := Mathri.Log2.l2Q_real hi1 hi2 ep
    have happ := Mathri.Log2.l2Approx (Mathri.Log2.l2PolyOK_spec hL.poly) hw
    have hp : |val (pwLogPoly W w) - Real.logb 2 (1 + val w)| ≤ 35 / 10 / 2 ^ 53 * |val w| + η := by
      have e : val (pwLogPoly W w) - Real.logb 2 (1 + val w) =
          (val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)) +
            (val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w) - Real.logb 2 (1 + val w)) := by ring
      rw [e]
      have := abs_add_le (val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w))
        (val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w) - Real.logb 2 (1 + val w))
      have hw0 := abs_nonneg (val w)
      linarith only [this, hq, happ, hw0]
    have hpa : |val (pwLogPoly W w)| ≤ 1 / 2 := by
      have h1 := abs_le_of_sub hq
      have h2 : |val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤ 1 / 100 := by
        rw [abs_mul]
        have hi : |Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤ 146 / 100 := by
          have := abs_sub_abs_le_abs_sub (Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w))
            (val (f64w W.wC1 + w * (f64w W.wC2 + w * f64w W.wC3 +
              w * w * (f64w W.wC4 + w * f64w W.wC5 + w * w * (f64w W.wC6 + w * f64w W.wC7)))))
          rw [abs_sub_comm] at this
          linarith only [this, hi1, hi2]
        have := mul_le_mul hw hi (abs_nonneg _) (by norm_num)
        linarith only [this]
      have hη := η_le
      linarith only [h1, h2, hw, hη]
    obtain ⟨ft, et, at1⟩ := rn_add fp hllf hpa hll (by norm_num)
    refine ⟨ft, ?_, val (pwLogPoly W w), ?_, et⟩
    · have h1 := abs_le_of_sub et
      have h2 := abs_add_le (val (pwLogPoly W w)) (val ll)
      have hu : u = 1 / 2 ^ 53 := by norm_num
      have hη := η_le
      rw [hu] at h1
      change |val (pwLogPoly W w + ll)| ≤ 1
      unfold pwLogPoly at h2 hpa ⊢
      linarith only [h1, h2, hpa, hll, hη]
    · have hη0 : (0 : ℝ) ≤ η := by positivity
      linarith only [hp, hη0]
  intro x hxf hx0
  obtain ⟨hLf, hLb⟩ := Mathri.Log2.l2KerG_spec hL.tab (by norm_num) (by norm_num) htl hxf hx0
  refine ⟨hLf, hLb.trans ?_⟩
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have h1 : (if |F32.val x - 1| < 1 / 32 then 27 / 10 * u + 11 / 10 * (35 / 10 / 2 ^ 53)
      else 6 / 5 * u + 35 / 10 / 2 ^ 53 / 8) ≤ 7 * u := by
    rw [hu]; split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.logb 2 (F32.val x)))
  linarith only [this]

/-- `t = Y·L` against `Y·log2 X`, on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for any kernel
satisfying `PwLogSpec`. -/
theorem pwT_specG {lg : Binary32 → Binary64} (hL : PwLogSpec lg) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT lg ax yd
    let Yℓ := val yd * Real.logb 2 X
    Fin64 t ∧ (-151 ≤ val t → val t < 128 → |val t - Yℓ| ≤ 1 / 2 ^ 42) ∧
      (val t < -151 → Yℓ < -150.9) ∧ (128 ≤ val t → 128 - 1 / 2 ^ 42 ≤ Yℓ) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨hLf, hLb'⟩ := hL hxf hx0
  set L := val (lg (ofW32 ax)) with hLd
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  have hLa : |L| ≤ 151 := by
    have := abs_sub_abs_le_abs_sub L ℓ
    have : 7 * u * |ℓ| + 8 * η ≤ 1 := by
      have : 7 * u * |ℓ| ≤ 7 * u * 150 := mul_le_mul_of_nonneg_left hℓ (by positivity)
      have h2 : 7 * u * 150 + 8 * η ≤ 1 := by norm_num
      linarith
    linarith
  -- t
  have htf : Fin64 t := mul_fin hyf hLf (by
    rw [abs_mul]
    calc |Y| * |L| ≤ 2 ^ (128 : ℤ) * 151 := mul_le_mul hy hLa (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have htv : |val t - Y * L| ≤ u * |Y * L| + η := by
    show |val (yd * lg (ofW32 ax)) - Y * L| ≤ _
    rw [mul_val htf]; exact roundAt_err _
  have hu' : u = 1 / 2 ^ 53 := by norm_num
  have hη' : η ≤ 1 / 2 ^ 200 := by norm_num
  have hy' : |Y| ≤ 2 ^ 128 := by rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num]; exact hy
  exact ⟨htf, pw_t_real hu' (by positivity) hη' hLb' hy' htv⟩

/-- `t = Y·L` against `Y·log2 X`, for `l2KerF`. -/
theorem pwT_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT (Mathri.Log2.l2KerF W) ax yd
    let Yℓ := val yd * Real.logb 2 X
    Fin64 t ∧ (-151 ≤ val t → val t < 128 → |val t - Yℓ| ≤ 1 / 2 ^ 42) ∧
      (val t < -151 → Yℓ < -150.9) ∧ (128 ≤ val t → 128 - 1 / 2 ^ 42 ≤ Yℓ) :=
  pwT_specG (l2KerF_pwLogSpec hL) hxf hx0 hyf hy

/-- The three cases of the core on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for any `log2`
kernel satisfying `PwLogSpec` and the core of `exp2f`. -/
theorem pwCore_specG {lg : Binary32 → Binary64} (hL : PwLogSpec lg) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT lg ax yd
    Fin64 t ∧ (val t < -151 → X ^ val yd < 2 ^ (-150 : ℤ)) ∧
      (128 ≤ val t → ovf32 ≤ X ^ val yd) ∧
      (-151 ≤ val t → val t < 128 →
        Fin64 (pwE E t) ∧ |val (pwE E t) - X ^ val yd| ≤ 1 / 2 ^ 41 * X ^ val yd) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨htf, hmid, hlo, hhi⟩ := pwT_specG hL hxf hx0 hyf hy
  have hXY : X ^ Y = (2 : ℝ) ^ (Y * ℓ) := rpow_eq_two_rpow hx0 Y
  refine ⟨htf, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [hXY]
    have := hlo h
    calc (2 : ℝ) ^ (Y * ℓ) < 2 ^ ((-150 : ℤ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
  · rw [hXY]
    have := hhi h
    have h1 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 42 : ℝ)) ≤ 2 ^ (Y * ℓ) := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h2 := two_rpow_sub_one_42 (d := -(1 / 2 ^ 42 : ℝ)) (by rw [abs_neg, abs_of_pos (by norm_num)])
    rw [Mathri.Real.two_rpow_int] at h1
    -- keep `norm_num` away from the power: it would take a `2^42`-th root
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 42 : ℝ)) = q at h1 h2
    generalize (2 : ℝ) ^ (Y * ℓ) = P at h1 ⊢
    have h3 : 1 - 14 / 10 / 2 ^ 42 ≤ q := by
      have := (abs_le.1 h2).1; linarith
    have h4 : ovf32 ≤ (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 42) := by
      rw [ovf32_def]; norm_num
    have h5 : (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 42) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · obtain ⟨hEf, hEb⟩ := pwE_spec hE htf h1 h2
    refine ⟨hEf, ?_⟩
    have hd := hmid h1 h2
    set d := val t - Y * ℓ with hdd
    have h2t : (2 : ℝ) ^ val t = 2 ^ (Y * ℓ) * 2 ^ d := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have hs := two_rpow_sub_one_42 hd
    rw [hXY]
    set P := (2 : ℝ) ^ (Y * ℓ) with hPd
    have hP0 : 0 < P := Mathri.Real.two_rpow_pos _
    rw [h2t] at hEb
    have hq1 : |P * 2 ^ d - P| ≤ P * (14 / 10 / 2 ^ 42) := by
      rw [show P * 2 ^ d - P = P * (2 ^ d - 1) by ring, abs_mul, abs_of_pos hP0]
      exact mul_le_mul_of_nonneg_left hs hP0.le
    have hq2 : P * 2 ^ d ≤ P * (1 + 14 / 10 / 2 ^ 42) := by
      have := (abs_le.1 hs).2
      exact mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have e : val (pwE E t) - P = (val (pwE E t) - P * 2 ^ d) + (P * 2 ^ d - P) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : 3 / 2 ^ 53 * (P * 2 ^ d) ≤ 3 / 2 ^ 53 * (P * (1 + 14 / 10 / 2 ^ 42)) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    nlinarith

/-- The three cases of the core on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`, for `l2KerF`. -/
theorem pwCore_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) {E : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := pwT (Mathri.Log2.l2KerF W) ax yd
    Fin64 t ∧ (val t < -151 → X ^ val yd < 2 ^ (-150 : ℤ)) ∧
      (128 ≤ val t → ovf32 ≤ X ^ val yd) ∧
      (-151 ≤ val t → val t < 128 →
        Fin64 (pwE E t) ∧ |val (pwE E t) - X ^ val yd| ≤ 1 / 2 ^ 41 * X ^ val yd) :=
  pwCore_specG (l2KerF_pwLogSpec hL) hE hxf hx0 hyf hy

/-- The thresholds of the core, `-151` and `128`, as binary64. -/
theorem wM151_spec : Fin64 (f64w wM151) ∧ val (f64w wM151) = -151 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wM151 = (ExecFloat.Binary.ofNatBits 0xc062e00000000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xc062e00000000000 : Binary64) =
    0xc062e00000000000 := by decide
  rw [this]; norm_num

theorem w128_spec : Fin64 (f64w w128) ∧ val (f64w w128) = 128 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w w128 = (ExecFloat.Binary.ofNatBits 0x4060000000000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x4060000000000000 : Binary64) =
    0x4060000000000000 := by decide
  rw [this]; norm_num

end Mathri.Pow
