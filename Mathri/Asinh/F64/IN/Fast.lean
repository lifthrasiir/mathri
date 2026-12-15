/-
The fast path of the binary64 `asinh_in`, `acosh_in` and `atanh_in`: `log X + c` as the fast path of
`asinh_cr` computes it (`Mathri.Asinh.asZiv`), without Ziv's test, then the test and the step toward
zero of `sin_in` (`Mathri.Sin.zStep`, `e = 2^-62`):

    (h, l) = log2's kernel on X,   rh = h·LH,   t = fma(h, LL, fma(h, LH, -rh))
    l' = fma(l, LH, t + c)
    asinh, acosh:  zStep(rh, l')                  ≈ ℓ = log X + c
    atanh:         zStep(rh·½, l'·½)              ≈ ℓ/2

`rh + l'` is within `64·2^-69·ℓ` of `ℓ` (`arInParts_spec`: the `46·2^-69` of
`Mathri.Asinh.as_ziv_real` and the rounding of `l·LH + m` into `l'`), so that `zStep` gives a strict
truncation of `ℓ` (of `ℓ/2`), or a NaN when its test fails (`arInZ_ok`, `atInZ_ok`). No axiom.
-/
module

public import Mathri.Asinh.F64.CR.FastZiv
public import Mathri.Sin.F64.IN.Near
public import Mathri.Asinh.F64.AtanhFn
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Log2.F64.Spec
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (zStep zStep_ok)

set_option exponentiation.threshold 2000

/-- The word of `2^-62`, the width of the test. -/
def wInE62 : Nat := 0x3c10000000000000

theorem wInE62_spec : Fin64 (d64 wInE62) ∧ val (d64 wInE62) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wInE62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The parts `(rh, l')` of `log X + c`, before any rounding of their sum. -/
def arInParts (W : L64Words) (X c : Binary64) : Binary64 × Binary64 :=
  let r := l64Ker W X (d64 w1024)
  let q := lnHead r.1
  (q.1, ExecFloat.Binary.fma r.2 (d64 wLnH) (q.2 + c))

/-- The fast path of `asinh_in` and `acosh_in`: a strict truncation of `log X + c`, or NaN. -/
def arInZ (W : L64Words) (X c : Binary64) : Binary64 :=
  zStep (d64 wInE62) (arInParts W X c).1 (arInParts W X c).2

/-- The fast path of `atanh_in`: a strict truncation of `(log X + c)/2`, or NaN. -/
def atInZ (W : L64Words) (X c : Binary64) : Binary64 :=
  zStep (d64 wInE62) ((arInParts W X c).1 * d64 wHalfAt) ((arInParts W X c).2 * d64 wHalfAt)

set_option maxRecDepth 8000 in
/-- **The parts of `log X + c`**: for a normal `X > 0` and `c` with `log X + c` within `2^-68·ℓ` of
`ℓ ∈ [2^-28, 750]` and `|c| ≤ 2^-20·ℓ`, `rh + l'` is within `64·2^-69·ℓ` of `ℓ`. -/
theorem arInParts_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    Fin64 (arInParts W X c).1 ∧ Fin64 (arInParts W X c).2 ∧
      |val (arInParts W X c).1 + val (arInParts W X c).2 - ℓ| ≤ 64 / 2 ^ 69 * ℓ ∧
      |val (arInParts W X c).2| ≤ 1 / 2 ^ 11 * ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKer_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fH, -⟩ := lnw64_spec
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  -- `ℓ' = y·log 2` against `ℓ`
  have hll : |y * Real.log 2 - ℓ| ≤ ℓ / 2 ^ 19 := by
    have := abs_sub (y * Real.log 2 + val c - ℓ) (val c)
    rw [show y * Real.log 2 + val c - ℓ - val c = y * Real.log 2 - ℓ by ring] at this
    have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 ≤ ℓ / 2 ^ 19 := by
      have := hℓ0.le; ring_nf; nlinarith only [this]
    linarith only [‹|y * Real.log 2 - ℓ| ≤ _›, hc2, hc1, this]
  obtain ⟨l1, l2⟩ := abs_le.1 hll
  have hyl : 0 < y * Real.log 2 := by
    have : ℓ / 2 ^ 19 < ℓ := by have := hℓ0; linarith only [this, (by positivity : 0 < ℓ / 2 ^ 19),
      (show ℓ / 2 ^ 19 * 2 ^ 19 = ℓ by field_simp)]
    linarith only [l1, this]
  have hy0 : 0 < y := pos_of_mul_pos_left hyl Mathri.Real.log2_pos.le
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne'
    · exact h
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
  rw [abs_of_pos hyl] at s1 s2 s3
  set h := (l64Ker W X (d64 w1024)).1 with hh
  set l := (l64Ker W X (d64 w1024)).2 with hl
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  set ℓ' := y * Real.log 2 with hℓ'
  have hℓ'1 : ℓ' ≤ ℓ + ℓ / 2 ^ 19 := by linarith only [l2]
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, hℓ'1, hℓ0]
  have bA : |A| ≤ 1 := by linarith only [s2, hℓ1, hℓ'1, hℓ0]
  have bc : |val c| ≤ 1 := by linarith only [hc1, hℓ1, hℓ0]
  -- `m = RN(t + c)`
  have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le t (val c); linarith only [this, bt, bc]))
  have em := roundAt_err (t + val c)
  rw [← add_val fm, hu] at em
  set m := val ((lnHead h).2 + c) with hmd
  have hη' : η ≤ 1 / 2 ^ 900 * ℓ := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 28) := by norm_num
    nlinarith only [this, hη, hℓ]
  have bm0 : |m - (t + val c)| ≤ ℓ / 2 ^ 72 := by
    have k := abs_add_le t (val c)
    have : 1 / 2 ^ 53 * |t + val c| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 50 * ℓ' + ℓ / 2 ^ 20) :=
      mul_le_mul_of_nonneg_left (by linarith only [k, s3, hc1]) (by norm_num)
    linarith only [em, this, hη', hℓ'1, hℓ0]
  have hS : |rh + A + m - ℓ| ≤ 46 / 2 ^ 69 * ℓ := by
    have e : rh + A + m - ℓ = (rh + A + t - ℓ') + (m - (t + val c)) + (ℓ' + val c - ℓ) := by ring
    rw [e]
    have := abs_add_three (rh + A + t - ℓ') (m - (t + val c)) (ℓ' + val c - ℓ)
    have k : 43 / 2 ^ 69 * ℓ' ≤ 43 / 2 ^ 69 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [this, s1, bm0, hc2, k, hℓ0]
  have hA : |A| ≤ 102 / 100 / 2 ^ 12 * ℓ := by
    have k : 101 / 100 / 2 ^ 12 * ℓ' ≤ 101 / 100 / 2 ^ 12 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [s2, k, hℓ0]
  have ht : |m| ≤ 1 / 2 ^ 19 * ℓ := by
    have k1 := abs_sub_abs_le_abs_sub m (t + val c)
    have k2 := abs_add_le t (val c)
    have k : 1 / 2 ^ 50 * ℓ' ≤ 1 / 2 ^ 50 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [k1, k2, bm0, s3, hc1, k, hℓ0]
  -- `l' = RN(A + m)`
  have bAm : |A + m| ≤ 103 / 100 / 2 ^ 12 * ℓ := by
    have := abs_add_le A m; linarith only [this, hA, ht, hℓ0]
  have fl' : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)) :=
    fma_fin g2 fH fm (big1023 (by linarith only [bAm, hℓ1, hℓ0]))
  have el := roundAt_err (A + m)
  rw [← fma_val fl', hu] at el
  set l' := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c))
  have bl : |l' - (A + m)| ≤ 17 / 2 ^ 69 * ℓ := by
    have : 1 / 2 ^ 53 * |A + m| ≤ 1 / 2 ^ 53 * (103 / 100 / 2 ^ 12 * ℓ) :=
      mul_le_mul_of_nonneg_left bAm (by norm_num)
    linarith only [el, this, hη', hℓ0]
  refine ⟨f1, fl', ?_, ?_⟩
  · have e : rh + l' - ℓ = (rh + A + m - ℓ) + (l' - (A + m)) := by ring
    show |rh + l' - ℓ| ≤ _
    rw [e]
    have := abs_add_le (rh + A + m - ℓ) (l' - (A + m))
    linarith only [this, hS, bl, hℓ0]
  · have := abs_sub_abs_le_abs_sub l' (A + m)
    show |l'| ≤ _
    linarith only [this, bl, bAm, hℓ0]

set_option maxRecDepth 8000 in
/-- **The fast path of `asinh_in` and `acosh_in`** is a strict truncation of `ℓ`, or not finite. -/
theorem arInZ_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (arInZ W X c) ∨ TruncOK (arInZ W X c) ℓ := by
  obtain ⟨f1, f2, e1, e2⟩ := arInParts_spec hI fX hlo fc hℓ hℓ1 hc1 hc2
  obtain ⟨fE, vE⟩ := wInE62_spec
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have ha : |ℓ| = ℓ := abs_of_pos hℓ0
  exact zStep_ok f1 f2 fE vE (by norm_num) (by norm_num) (K := 64 / 2 ^ 69) (by norm_num)
    (by norm_num) (by norm_num) (by rw [ha]; exact e1)
    (by rw [ha]; linarith only [e2, hℓ0]) (by rw [ha]; linarith only [hℓ])
    (by rw [ha]; linarith only [hℓ1])

set_option maxRecDepth 8000 in
/-- **The step toward zero on the halved parts**: for finite `(rh, l')` within `K0·ℓ` of
`ℓ ∈ [2^-28, 750]` and `|l'| ≤ 2^-11·ℓ`, `zStep E (rh·½) (l'·½)` is a strict truncation of `ℓ/2`,
or not finite, when `E = e` covers `K0 + 34·2^-69` (`rh·½` is exact, and `l'·½` within half an
ulp of `l'/2`). -/
theorem zHalf_ok {p : Binary64 × Binary64} {E : Binary64} {e K0 ℓ : ℝ} (f1 : Fin64 p.1)
    (f2 : Fin64 p.2) (fE : Fin64 E) (vE : val E = e) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 50)
    (hK0 : 0 ≤ K0) (hK1 : K0 + 34 / 2 ^ 69 ≤ 1 / 2 ^ 58)
    (hKe : (K0 + 34 / 2 ^ 69) * (1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 120 ≤ e * (1 - 1 / 2 ^ 52))
    (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (e1 : |val p.1 + val p.2 - ℓ| ≤ K0 * ℓ) (e2 : |val p.2| ≤ 1 / 2 ^ 11 * ℓ) :
    ¬ Fin64 (zStep E (p.1 * d64 wHalfAt) (p.2 * d64 wHalfAt)) ∨
      TruncOK (zStep E (p.1 * d64 wHalfAt) (p.2 * d64 wHalfAt)) (ℓ / 2) := by
  obtain ⟨fh, vh⟩ := atanh_half_spec
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη := η_tiny
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set rh := val p.1 with hrh
  set l' := val p.2 with hl'
  have hη' : η ≤ 1 / 2 ^ 900 * ℓ := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 28) := by norm_num
    nlinarith only [this, hη, hℓ]
  have hKℓ : K0 * ℓ ≤ ℓ / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right hK1 hℓ0.le
    linarith only [this, mul_nonneg (by norm_num : (0 : ℝ) ≤ 34 / 2 ^ 69) hℓ0.le]
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  -- `rh` is normal, and `rh·½` exact
  have hr1 : 1 / 2 ^ 29 ≤ rh := by linarith only [a1, b2, hKℓ, hℓ, hℓ0]
  have hr2 : rh ≤ 751 := by linarith only [a2, b1, hKℓ, hℓ1, hℓ0]
  have hr0 : 0 < rh := lt_of_lt_of_le (by positivity) hr1
  have p30 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 30 := by
    rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hrh1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |rh| := by rw [abs_of_pos hr0]; exact p30.trans (le_trans (by norm_num) hr1)
  have hrh2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |rh * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (by positivity), zpow_neg_one]; exact p30.trans (by linarith only [hr1])
  have fh' : Fin64 (p.1 * d64 wHalfAt) := mul_fin f1 fh (big1023 (by
    rw [vh, abs_of_pos (by positivity), zpow_neg_one]; linarith only [hr2]))
  have vh' : val (p.1 * d64 wHalfAt) = rh / 2 := by
    rw [mul_val fh', vh, roundAt_mul_two_zpow (-1) hrh1 hrh2, roundAt_of_onGrid (onGrid_val f1),
      zpow_neg_one, div_eq_mul_inv]
  -- `l'·½` within half an ulp
  have fl'' : Fin64 (p.2 * d64 wHalfAt) := mul_fin f2 fh (big1023 (by
    rw [vh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1 : ℤ)), zpow_neg_one]
    have : |l'| ≤ 1 := by linarith only [e2, hℓ1, hℓ0]
    nlinarith only [this, abs_nonneg l']))
  have el := roundAt_err (l' * 2 ^ (-1 : ℤ))
  rw [← vh, ← mul_val fl'', vh, hu, zpow_neg_one] at el
  set l2 := val (p.2 * d64 wHalfAt)
  have bl : |l2 - l' / 2| ≤ 17 / 2 ^ 69 * ℓ := by
    have hl2 : |l' * 2⁻¹| ≤ 1 / 2 ^ 12 * ℓ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith only [e2]
    have : 1 / 2 ^ 53 * |l' * 2⁻¹| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 12 * ℓ) :=
      mul_le_mul_of_nonneg_left hl2 (by norm_num)
    rw [show l' / 2 = l' * 2⁻¹ by ring]
    linarith only [el, this, hη', hℓ0]
  have hs : |ℓ / 2| = ℓ / 2 := abs_of_pos (by positivity)
  refine zStep_ok fh' fl'' fE vE he0 he1 (K := K0 + 34 / 2 ^ 69) (add_nonneg hK0 (by norm_num)) hK1 hKe ?_ ?_
    (by rw [hs]; linarith only [hℓ]) (by rw [hs]; linarith only [hℓ1])
  · rw [hs, vh', show (K0 + 34 / 2 ^ 69) * (ℓ / 2) = K0 * ℓ / 2 + 17 / 2 ^ 69 * ℓ by ring]
    have e : rh / 2 + l2 - ℓ / 2 = (rh + l' - ℓ) / 2 + (l2 - l' / 2) := by ring
    rw [e]
    have k1 := abs_add_le ((rh + l' - ℓ) / 2) (l2 - l' / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at k1
    linarith only [k1, e1, bl]
  · rw [hs]
    have := abs_sub_abs_le_abs_sub l2 (l' / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith only [this, bl, e2, hℓ0]

set_option maxRecDepth 8000 in
/-- **The fast path of `atanh_in`** is a strict truncation of `ℓ/2`, or not finite (`zHalf_ok`,
`K0 = 64·2^-69`). -/
theorem atInZ_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (atInZ W X c) ∨ TruncOK (atInZ W X c) (ℓ / 2) := by
  obtain ⟨f1, f2, e1, e2⟩ := arInParts_spec hI fX hlo fc hℓ hℓ1 hc1 hc2
  obtain ⟨fE, vE⟩ := wInE62_spec
  exact zHalf_ok f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hℓ hℓ1 e1 e2

end Mathri.Asinh
