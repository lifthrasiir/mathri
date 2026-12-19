/-
**`y·log2 x` relatively, for the fast path of `pow_cr`.** The double-double `(th, tl)` of
`Mathri.Pow.F64.Ln.pfT` (the fast path of `pow_p0`), for `|y| ≤ 2^64`:

* `pzT_spec`: `th + tl` within `1.11·2^-65·|y·log2 x| + 2^-150` of `y·log2 x`, and
  `|tl| ≤ 1.04·2^-47·|y·log2 x| + 2^-150`.

The bounds of `pfT_spec` are absolute; Ziv's test of `pow_cr` needs a width that grows with `|th|`
and stays near `2^-62` for small `|th|`, so the same steps are bounded relatively here.
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.Log2.F64.Spec
import Mathri.Pow.F64.P0.LnT
import Mathri.Pow.F64.P0.LnLo
import Mathri.Real.Exp2
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Ln
open Mathri.Log2 (L64Words l64TabOK l64OrdOK abs_logb2_le64)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- `pfT` on real numbers, relatively to `M = |Y|·|G|`. -/
private theorem pzT_real {Y IH IL κ Λ G H L yh a1 a2 yl th b1 b2 b3 tl : ℝ}
    (hIH1 : 14426 / 10000 ≤ IH) (hIH2 : IH ≤ 14427 / 10000) (hIL : |IL| ≤ 1 / 2 ^ 55)
    (hI : |(IH + IL) * κ - 1| ≤ 1 / 2 ^ 108) (hκ1 : 6931 / 10000 ≤ κ) (hκ2 : κ ≤ 6932 / 10000)
    (hΛ : Λ = κ * G) (hG : |G| ≤ 1075)
    (hHL : |H + L - Λ| ≤ (11 / 10 * (1 / 2 ^ 65) + 1 / 2 ^ 80) * |Λ|) (hL : |L| ≤ 1 / 2 ^ 47 * |Λ|)
    (eyh : |yh - Y * IH| ≤ 1 / 9007199254740992 * |Y * IH| + 1 / 2 ^ 200)
    (ea1 : |a1 - (Y * IH - yh)| ≤ 1 / 9007199254740992 * |Y * IH - yh| + 1 / 2 ^ 200)
    (ea2 : |a2 - Y * IL| ≤ 1 / 9007199254740992 * |Y * IL| + 1 / 2 ^ 200)
    (eyl : |yl - (a1 + a2)| ≤ 1 / 9007199254740992 * |a1 + a2| + 1 / 2 ^ 200)
    (eth : |th - yh * H| ≤ 1 / 9007199254740992 * |yh * H| + 1 / 2 ^ 200)
    (eb1 : |b1 - (yh * H - th)| ≤ 1 / 9007199254740992 * |yh * H - th| + 1 / 2 ^ 200)
    (eb2 : |b2 - yl * H| ≤ 1 / 9007199254740992 * |yl * H| + 1 / 2 ^ 200)
    (eb3 : |b3 - (yh * L + b2)| ≤ 1 / 9007199254740992 * |yh * L + b2| + 1 / 2 ^ 200)
    (etl : |tl - (b1 + b3)| ≤ 1 / 9007199254740992 * |b1 + b3| + 1 / 2 ^ 200) :
    |th + tl - Y * G| ≤ 111 / 100 / 2 ^ 65 * (|Y| * |G|) + 1 / 2 ^ 150 ∧
      |tl| ≤ 104 / 100 / 2 ^ 47 * (|Y| * |G|) + 1 / 2 ^ 150 := by
  have hA := abs_nonneg Y
  have hGm := abs_nonneg G
  have hM0 : 0 ≤ |Y| * |G| := mul_nonneg hA hGm
  have hΛa : |Λ| = κ * |G| := by rw [hΛ, abs_mul, abs_of_pos (by linarith only [hκ1])]
  have hκG2 : κ * |G| ≤ 6932 / 10000 * |G| := mul_le_mul_of_nonneg_right hκ2 hGm
  have hΛm : |Λ| ≤ 746 := by linarith only [hΛa, hκG2, hG]
  -- `|Y|·|Λ| = κ·M`
  have hYL : |Y| * |Λ| ≤ 6932 / 10000 * (|Y| * |G|) := by
    rw [hΛa]
    have := mul_le_mul_of_nonneg_right hκ2 hM0
    linarith only [this]
  have hYL0 : 0 ≤ |Y| * |Λ| := mul_nonneg hA (abs_nonneg _)
  -- `H`
  have hH1 : |H| ≤ |Λ| * (1 + 1 / 2 ^ 46) := by
    have := abs_sub_abs_le_abs_sub (H + L) Λ
    have := abs_add_le (H + L) (-L); rw [add_neg_cancel_right, abs_neg] at this
    linarith only [this, ‹|H + L| - |Λ| ≤ |H + L - Λ|›, hHL, hL, abs_nonneg Λ]
  have hHm : |H| ≤ 750 := by linarith only [hH1, hΛm]
  have hYH : |Y| * |H| ≤ |Y| * (|Λ| * (1 + 1 / 2 ^ 46)) := mul_le_mul_of_nonneg_left hH1 hA
  -- `yh`
  have hYI : |Y * IH| = |Y| * IH := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < IH by linarith only [hIH1])]
  have hYIb : |Y| * IH ≤ |Y| * (14427 / 10000) := mul_le_mul_of_nonneg_left hIH2 hA
  have hyh1 : |yh| ≤ |Y| * (14428 / 10000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eyh; linarith only [this, hYI, hYIb, hA]
  -- `yh·H`
  have hP : |yh * H| ≤ 10002 / 10000 * (|Y| * |G|) + 1 / 2 ^ 190 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hyh1 (abs_nonneg H)
    linarith only [this, hYH, hYL, hHm, abs_nonneg H, hM0, hYL0]
  have hb1' : |yh * H - th| ≤ 1 / 2 ^ 53 * (10002 / 10000 * (|Y| * |G|)) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; linarith only [eth, hP]
  have hb1 : |b1| ≤ 1 / 2 ^ 53 * (10003 / 10000 * (|Y| * |G|)) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub eb1; linarith only [this, hb1', hM0]
  -- `yh·L`
  have hyhL : |yh * L| ≤ 10002 / 10000 / 2 ^ 47 * (|Y| * |G|) + 1 / 2 ^ 230 := by
    rw [abs_mul]
    have := mul_le_mul hyh1 hL (abs_nonneg L) (by positivity)
    linarith only [this, hYL, hΛm, abs_nonneg Λ, hA, hM0, hYL0]
  -- `yl`
  have hYIL : |Y * IL| ≤ |Y| * (1 / 2 ^ 55) := pm le_rfl hIL
  have hd1 : |Y * IH - yh| ≤ |Y| * (14427 / 10000) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; linarith only [eyh, hYI, hYIb]
  have ha1 : |a1| ≤ |Y| * (1804 / 10000) / 2 ^ 50 + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ea1; linarith only [this, hd1, hA]
  have ha2 : |a2| ≤ |Y| * (1 / 2 ^ 55) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ea2; linarith only [this, hYIL, hA]
  have ha12 : |a1 + a2| ≤ |Y| * (2118 / 10000) / 2 ^ 50 + 1 / 2 ^ 197 := by
    have := abs_add_le a1 a2; linarith only [this, ha1, ha2, hA]
  have hyl : |yl| ≤ |Y| / 2 ^ 52 + 1 / 2 ^ 196 := by
    have := abs_le_of_sub eyl; linarith only [this, ha12, hA]
  have hD : |yh + yl - Y * (IH + IL)| ≤ |Y| / 2 ^ 103 + 1 / 2 ^ 195 := by
    have e : yh + yl - Y * (IH + IL) = (yl - (a1 + a2)) + (a1 - (Y * IH - yh)) + (a2 - Y * IL) := by
      ring
    rw [e]
    have := abs_add_le ((yl - (a1 + a2)) + (a1 - (Y * IH - yh))) (a2 - Y * IL)
    have := abs_add_le (yl - (a1 + a2)) (a1 - (Y * IH - yh))
    linarith only [this, ‹|yl - (a1 + a2) + (a1 - (Y * IH - yh)) + (a2 - Y * IL)| ≤ _›, eyl, ea1, ea2,
      ha12, hd1, hYIL, hA]
  -- the products
  have hylH : |yl * H| ≤ 6934 / 10000 / 2 ^ 52 * (|Y| * |G|) + 1 / 2 ^ 185 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hyl (abs_nonneg H)
    linarith only [this, hYH, hYL, hHm, abs_nonneg H, hM0, hYL0]
  have hylL : |yl * L| ≤ 6933 / 10000 / 2 ^ 99 * (|Y| * |G|) + 1 / 2 ^ 185 := by
    rw [abs_mul]
    have := mul_le_mul hyl hL (abs_nonneg L) (by positivity)
    linarith only [this, hYL, hΛm, abs_nonneg Λ, hA, hM0, hYL0]
  have hHLa : |H + L| ≤ |Λ| * (1 + 1 / 2 ^ 64) := by
    have := abs_le_of_sub hHL; linarith only [this, abs_nonneg Λ]
  have hDHL : |(yh + yl - Y * (IH + IL)) * (H + L)| ≤
      (|Y| / 2 ^ 103 + 1 / 2 ^ 195) * (|Λ| * (1 + 1 / 2 ^ 64)) := pm hD hHLa
  have hIa : |IH + IL| ≤ 14428 / 10000 := by
    have := abs_add_le IH IL; rw [abs_of_pos (show (0 : ℝ) < IH by linarith only [hIH1])] at this
    linarith only [this, hIL, hIH2]
  have hT7 : |Y * (IH + IL) * (H + L - Λ)| ≤
      |Y| * (14428 / 10000) * ((11 / 10 * (1 / 2 ^ 65) + 1 / 2 ^ 80) * |Λ|) := pm (pm le_rfl hIa) hHL
  have hT8 : |Y * (G * ((IH + IL) * κ - 1))| ≤ |Y| * (|G| * (1 / 2 ^ 108)) := pm le_rfl (pm le_rfl hI)
  -- `b2`, `b3`
  have hb2 : |b2| ≤ 6935 / 10000 / 2 ^ 52 * (|Y| * |G|) + 1 / 2 ^ 184 := by
    have := abs_le_of_sub eb2; linarith only [this, hylH, hM0]
  have hb3a : |yh * L + b2| ≤ 10002 / 10000 / 2 ^ 47 * (|Y| * |G|) +
      6935 / 10000 / 2 ^ 52 * (|Y| * |G|) + 1 / 2 ^ 183 := by
    have := abs_add_le (yh * L) b2; linarith only [this, hyhL, hb2]
  have hb3 : |b3| ≤ 10003 / 10000 / 2 ^ 47 * (|Y| * |G|) +
      6936 / 10000 / 2 ^ 52 * (|Y| * |G|) + 1 / 2 ^ 182 := by
    have := abs_le_of_sub eb3; linarith only [this, hb3a, hM0]
  have hb13 : |b1 + b3| ≤ 1 / 2 ^ 53 * (10003 / 10000 * (|Y| * |G|)) +
      10003 / 10000 / 2 ^ 47 * (|Y| * |G|) + 6936 / 10000 / 2 ^ 52 * (|Y| * |G|) + 1 / 2 ^ 181 := by
    have := abs_add_le b1 b3; linarith only [this, hb1, hb3]
  refine ⟨?_, by have := abs_le_of_sub etl; linarith only [this, hb13, hM0]⟩
  have e : th + tl - Y * G = (tl - (b1 + b3)) + (b1 - (yh * H - th)) + (b3 - (yh * L + b2)) +
      (b2 - yl * H) + -(yl * L) + (yh + yl - Y * (IH + IL)) * (H + L) +
      Y * (IH + IL) * (H + L - Λ) + Y * (G * ((IH + IL) * κ - 1)) := by
    rw [hΛ]; ring
  rw [e]
  have s1 := abs_add_le ((tl - (b1 + b3)) + (b1 - (yh * H - th)) + (b3 - (yh * L + b2)) +
      (b2 - yl * H) + -(yl * L) + (yh + yl - Y * (IH + IL)) * (H + L) +
      Y * (IH + IL) * (H + L - Λ)) (Y * (G * ((IH + IL) * κ - 1)))
  have s2 := abs_add_le ((tl - (b1 + b3)) + (b1 - (yh * H - th)) + (b3 - (yh * L + b2)) +
      (b2 - yl * H) + -(yl * L) + (yh + yl - Y * (IH + IL)) * (H + L))
      (Y * (IH + IL) * (H + L - Λ))
  have s3 := abs_add6 (tl - (b1 + b3)) (b1 - (yh * H - th)) (b3 - (yh * L + b2)) (b2 - yl * H)
    (-(yl * L)) ((yh + yl - Y * (IH + IL)) * (H + L))
  rw [abs_neg] at s3
  linarith only [s1, s2, s3, etl, eb1, eb2, eb3, hb13, hb1', hb3a, hylH, hylL, hDHL, hT7, hT8, hYL,
    hM0, hA, abs_nonneg Λ, hΛm, hYL0]

/-! ## Rounded steps with room up to `2^100` -/

private theorem big100 : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem r_mul {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 100) :
    Fin64 (a * b) ∧
      |val (a * b) - val a * val b| ≤ 1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 200 := by
  have f := mul_fin ha hb (h.trans big100)
  exact ⟨f, by rw [mul_val f]; exact weaken_η (roundAt_err _)⟩

private theorem r_add {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 100) :
    Fin64 (a + b) ∧
      |val (a + b) - (val a + val b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 := by
  have f := add_fin ha hb (h.trans big100)
  exact ⟨f, by rw [add_val f]; exact weaken_η (roundAt_err _)⟩

private theorem r_fma {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 100) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have f := fma_fin ha hb hc (h.trans big100)
  exact ⟨f, by rw [fma_val f]; exact weaken_η (roundAt_err _)⟩

/-- `fma(a, b, -c)` against `a·b - c`. -/
private theorem r_fms {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b - val c| ≤ 2 ^ 100) :
    Fin64 (ExecFloat.Binary.fma a b (-c)) ∧
      |val (ExecFloat.Binary.fma a b (-c)) - (val a * val b - val c)| ≤
        1 / 9007199254740992 * |val a * val b - val c| + 1 / 2 ^ 200 := by
  have hn := val_neg hc
  have := r_fma ha hb (neg_fin hc) (by rw [hn, ← sub_eq_add_neg]; exact h)
  rw [hn, ← sub_eq_add_neg] at this
  exact this

private theorem crude {v z : ℝ} (h : |v - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200) :
    |v| ≤ 2 * |z| + 1 := by
  have := abs_le_of_sub h; linarith only [this, abs_nonneg z]

/-- **`(th, tl)`** on named results. -/

theorem pzT_core {x y H Lo yh a1 a2 yl th b1 b2 b3 tl : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) (fH : Fin64 H) (fL : Fin64 Lo)
    (eHL : |val H + val Lo - Real.log (val x)| ≤
      (11 / 10 * (1 / 2 ^ 65) + 1 / 2 ^ 80) * |Real.log (val x)|)
    (hLb : |val Lo| ≤ 1 / 2 ^ 47 * |Real.log (val x)|)
    (dyh : y * d64 wIL2H = yh) (da1 : ExecFloat.Binary.fma y (d64 wIL2H) (-yh) = a1)
    (da2 : y * d64 wIL2L = a2) (dyl : a1 + a2 = yl) (dth : yh * H = th)
    (db1 : ExecFloat.Binary.fma yh H (-th) = b1) (db2 : yl * H = b2)
    (db3 : ExecFloat.Binary.fma yh Lo b2 = b3) (dtl : b1 + b3 = tl) :
    Fin64 th ∧ Fin64 tl ∧
      |val th + val tl - val y * Real.logb 2 (val x)| ≤
        111 / 100 / 2 ^ 65 * |val y * Real.logb 2 (val x)| + 1 / 2 ^ 150 ∧
      |val tl| ≤ 104 / 100 / 2 ^ 47 * |val y * Real.logb 2 (val x)| + 1 / 2 ^ 150 := by
  obtain ⟨fIH, vIH⟩ := cIL2H
  obtain ⟨fIL, vIL⟩ := cIL2L
  have hIH : (qIL2H : ℝ) = 3248660424278399 / 2251799813685248 := by unfold qIL2H; push_cast; ring
  have hIL' : (qIL2L : ℝ) = 1651415998432073 / 81129638414606681695789005144064 := by
    unfold qIL2L; push_cast; ring
  rw [hIH] at vIH; rw [hIL'] at vIL
  have hκ1 := Mathri.Real.log2_gt
  have hκ2 := Mathri.Real.log2_lt
  have hG := abs_logb2_le64 hx hpos
  have hΛ : Real.log (val x) = Real.log 2 * Real.logb 2 (val x) := by
    rw [← Real.log_div_log]; field_simp
  have hΛm : |Real.log (val x)| ≤ 745 := by
    rw [hΛ, abs_mul, abs_of_pos (by linarith only [hκ1])]
    have := mul_le_mul hκ2.le hG (abs_nonneg _) (by norm_num); linarith only [this]
  have hHm : |val H| ≤ 800 := by
    have := abs_le_of_sub eHL
    have := abs_add_le (val H + val Lo) (-val Lo); rw [add_neg_cancel_right, abs_neg] at this
    linarith only [this, ‹|val H + val Lo| ≤ _›, hLb, hΛm, abs_nonneg (Real.log (val x))]
  have hLm : |val Lo| ≤ 1 := by linarith only [hLb, hΛm]
  -- the steps
  have hYI : |val y * val (d64 wIL2H)| ≤ 2 ^ 65 := by
    rw [vIH]; have := pm hy (le_refl |(3248660424278399 / 2251799813685248 : ℝ)|); norm_num at this ⊢
    linarith only [this]
  obtain ⟨fyh, eyh⟩ := r_mul fy fIH (hYI.trans (by norm_num))
  rw [dyh] at fyh eyh
  have byh := crude eyh
  have hd1 : |val y * val (d64 wIL2H) - val yh| ≤ 2 ^ 13 := by
    rw [abs_sub_comm]; linarith only [eyh, hYI]
  obtain ⟨fa1, ea1⟩ := r_fms fy fIH fyh (hd1.trans (by norm_num))
  rw [da1] at fa1 ea1
  have ba1 := crude ea1
  have hYL : |val y * val (d64 wIL2L)| ≤ 512 := by
    rw [vIL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1651415998432073 /
      81129638414606681695789005144064)]
    have := mul_le_mul_of_nonneg_right hy (by norm_num : (0 : ℝ) ≤ 1651415998432073 /
      81129638414606681695789005144064)
    linarith only [this]
  obtain ⟨fa2, ea2⟩ := r_mul fy fIL (hYL.trans (by norm_num))
  rw [da2] at fa2 ea2
  have ba2 := crude ea2
  have h12 : |val a1 + val a2| ≤ 2 ^ 16 := by
    have := abs_add_le (val a1) (val a2); linarith only [this, ba1, ba2, hd1, hYL]
  obtain ⟨fyl, eyl⟩ := r_add fa1 fa2 (h12.trans (by norm_num))
  rw [dyl] at fyl eyl
  have byl := crude eyl
  have hyhH : |val yh * val H| ≤ 2 ^ 77 := by
    have := pm (byh.trans (show 2 * |val y * val (d64 wIL2H)| + 1 ≤ 2 ^ 67 by linarith only [hYI]))
      hHm
    linarith only [this]
  obtain ⟨fth, eth⟩ := r_mul fyh fH (hyhH.trans (by norm_num))
  rw [dth] at fth eth
  have hb1' : |val yh * val H - val th| ≤ 2 ^ 78 := by
    rw [abs_sub_comm]; linarith only [eth, hyhH]
  obtain ⟨fb1, eb1⟩ := r_fms fyh fH fth (hb1'.trans (by norm_num))
  rw [db1] at fb1 eb1
  have hylH : |val yl * val H| ≤ 2 ^ 30 := by
    have := pm (byl.trans (show 2 * |val a1 + val a2| + 1 ≤ 2 ^ 18 by linarith only [h12])) hHm
    linarith only [this]
  obtain ⟨fb2, eb2⟩ := r_mul fyl fH (hylH.trans (by norm_num))
  rw [db2] at fb2 eb2
  have bb2 := crude eb2
  have hb3' : |val yh * val Lo + val b2| ≤ 2 ^ 70 := by
    have := pm (byh.trans (show 2 * |val y * val (d64 wIL2H)| + 1 ≤ 2 ^ 67 by linarith only [hYI]))
      hLm
    have := abs_add_le (val yh * val Lo) (val b2)
    linarith only [this, ‹|val yh * val Lo| ≤ 2 ^ 67 * 1›, bb2, hylH]
  obtain ⟨fb3, eb3⟩ := r_fma fyh fL fb2 (hb3'.trans (by norm_num))
  rw [db3] at fb3 eb3
  have hbt : |val b1 + val b3| ≤ 2 ^ 80 := by
    have := abs_add_le (val b1) (val b3)
    linarith only [this, crude eb1, crude eb3, hb1', hb3']
  obtain ⟨ftl, etl⟩ := r_add fb1 fb3 (hbt.trans (by norm_num))
  rw [dtl] at ftl etl
  rw [vIH] at eyh ea1
  rw [vIL] at ea2
  obtain ⟨k1, k2⟩ := pzT_real (Y := val y) (κ := Real.log 2) (G := Real.logb 2 (val x))
    (by norm_num) (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (by rw [← hIH, ← hIL']; exact il2_hl) hκ1.le hκ2.le hΛ (hG.trans (by norm_num)) eHL hLb
    eyh ea1 ea2 eyl eth eb1 eb2 eb3 etl
  rw [abs_mul]
  exact ⟨fth, ftl, k1, k2⟩

/-- **`(th, tl)` relatively**: `th + tl` within `1.11·2^-65·|X| + 2^-150` of
`X = y·log2 x`, and `|tl| ≤ 1.04·2^-47·|X| + 2^-150`. -/
theorem pzT_spec {L : L64Words} (htab : l64TabOK L.R L.Lh L.Ll = true)
    (hord : l64OrdOK L.R L.Lh L.Ll = true) {x y : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val x) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) :
    Fin64 (pfT L x y).1 ∧ Fin64 (pfT L x y).2 ∧
      |val (pfT L x y).1 + val (pfT L x y).2 - val y * Real.logb 2 (val x)| ≤
        111 / 100 / 2 ^ 65 * |val y * Real.logb 2 (val x)| + 1 / 2 ^ 150 ∧
      |val (pfT L x y).2| ≤ 104 / 100 / 2 ^ 47 * |val y * Real.logb 2 (val x)| + 1 / 2 ^ 150 := by
  obtain ⟨fH, fL, eHL, hLb⟩ := pfLn_spec htab hord hx hlo
  have hpos : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hlo
  exact pzT_core hx hpos fy hy fH fL eHL hLb rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Mathri.Pow.F64.LnCR
