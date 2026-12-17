/-
The test of the fast paths of the binary64 `expm1_in`: `Mathri.Sinh`'s test (`zW_near`) with the
width `w` of `cr`'s Ziv test, which covers the error `B` of `h + l` as `B + (|l| + w)·2^-53 +
2^-200 ≤ w` (`Mathri.Expm1.PairOK`): `y = RN(h + l)`, `d = RN((h - y) + l)`, and past the test
`|d| > |w|`, `s` is nearer to `h + l` than `y` is (`emW_near`), so `stepZ y d` truncates `s`
strictly (`emStep_trunc`).

`truncOK_scaleZ`: `Mathri.Sinh.truncOK_scale` for a scaling `2^k` of either sign, the result normal.
-/
module

public import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.Interval
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Sin.F32.CR.Fast

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Of two finite binary64 numbers, the one with the smaller magnitude word has the smaller
magnitude. -/
private theorem abs_lt_of_magW' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < ExecFloat.Binary.toNatBits b % 2 ^ 63) :
    |val a| < |val b| := by
  rw [abs_val_word ha, abs_val_word hb]
  exact wordVal_lt h

/-- `RN` of a difference of two values of the same sign within a factor of two is exact. -/
private theorem sterbenz_absW' {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hab : 0 < a * b)
    (h1 : |a| ≤ 2 * |b|) (h2 : |b| ≤ 2 * |a|) : Model.roundAt fmt (a - b) = a - b := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hab) with hn | hp
  · have hbn : b < 0 := by nlinarith
    rw [abs_of_neg hn, abs_of_neg hbn] at h1 h2
    have := sterbenz (onGrid_neg ha) (onGrid_neg hb) (u := -a) (v := -b) (by linarith) (by linarith)
    rw [show -a - -b = -(a - b) by ring, Model.roundAt_neg_nearest] at this
    linarith
  · have hbp : 0 < b := by nlinarith
    rw [abs_of_pos hp, abs_of_pos hbp] at h1 h2
    exact sterbenz ha hb h1 h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The test** (`Mathri.Sinh`'s, with the width of Ziv's test of `cr`): if `h + l` is within `B ≤ 2^-56·|s|` of `s`, `|l| ≤ |s|/8`, `2^-61 ≤ |s| ≤ 2^62`
and the magnitude word of `d = RN(RN(h - RN(h + l)) + l)` exceeds that of `W`, with
`(1 + 2^-52)·B + 2^-190 ≤ |W|`, then `y = RN(h + l)` is a nearest binary64 to `v = h + l`, `s` is
nearer to `v` than `y` is, `d` has the sign of `v - y`, and `|y| ≥ 2^-63`. -/
theorem emW_near {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 56 * |s|) (hW : B + (|val l| + |val W|) / 2 ^ 53 + 1 / 2 ^ 200 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62)
    (ht : ExecFloat.Binary.toNatBits W % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    Fin64 (h + l) ∧ 1 / 2 ^ 63 ≤ |val (h + l)| ∧ Nearest (h + l) (val h + val l) ∧
      |s - (val h + val l)| < |val h + val l - val (h + l)| ∧
      SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))
        (val h + val l - val (h + l)) := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  have hab := abs_add_le H L
  have hsa := abs_sub_abs_le_abs_sub s (H + L)
  have hsb := abs_sub_abs_le_abs_sub (H + L) s
  rw [abs_sub_comm] at hsa
  have hHL := abs_sub_abs_le_abs_sub H (-L)
  rw [sub_neg_eq_add, abs_neg] at hHL
  have hs0 := abs_nonneg s
  have hH1 : |s| ≤ 2 * |H| := by linarith only [hsa, hy, hab, hl, hlow, hB1, hs0]
  have hH2 : |H| ≤ 2 * |s| := by linarith only [hsb, hy, hHL, hl, hs0, hB1]
  -- `y = RN(v)`
  have fy : Fin64 (h + l) := add_fin fh fl (Mathri.Sin.fin_le (by linarith only [hab, hH2, hl, hs1]))
  have vy : val (h + l) = Model.roundAt fmt (H + L) := add_val fy
  set Y := val (h + l) with hYd
  have ey := roundAt_err (H + L)
  rw [← vy, hu] at ey
  have hvs1 : |H + L| ≤ (1 + 1 / 2 ^ 56) * |s| := by linarith only [hsb, hy, hs0, hB1]
  have hvs2 : (1 - 1 / 2 ^ 56) * |s| ≤ |H + L| := by linarith only [hsa, hy, hs0, hB1]
  have hYv := abs_sub_abs_le_abs_sub Y (H + L)
  have hYv' := abs_sub_abs_le_abs_sub (H + L) Y
  rw [abs_sub_comm] at hYv'
  have hηs : η ≤ 1 / 2 ^ 139 * |s| := by linarith only [hη, hlow]
  have hY1 : |Y| ≤ (1 + 1 / 2 ^ 52) * |s| := by linarith only [hYv, ey, hvs1, hηs, hs0]
  have hY2 : (1 - 1 / 2 ^ 52) * |s| ≤ |Y| := by linarith only [hYv', ey, hvs2, hvs1, hηs, hs0]
  -- `H` and `Y` share a sign
  have hD1 : |H + L - Y| ≤ 1 / 2 ^ 52 * |s| := by
    rw [abs_sub_comm]; linarith only [ey, hvs1, hηs, hs0]
  have hHY : 0 < H * Y := by
    refine pos_mul_of_near ?_
    have h1 : H - Y = (H + L - Y) - L := by ring
    have h2 := abs_sub (H + L - Y) L
    rw [← h1] at h2
    linarith only [h2, hD1, hl, hY2, hlow]
  -- `h - y` is exact
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (Mathri.Sin.fin_le (by
    have := abs_sub H Y; linarith only [this, hH2, hY1, hs1, hs0]))
  have hH3 : |H| ≤ (1 + 1 / 2 ^ 2) * |s| := by linarith only [hsb, hy, hHL, hl, hs0, hB1]
  have hH4 : (1 - 1 / 2 ^ 2) * |s| ≤ |H| := by linarith only [hsa, hy, hab, hl, hlow, hB1, hs0]
  have vd1 : val (h - (h + l)) = H - Y := by
    rw [sub_val fd1]
    exact sterbenz_absW' (onGrid_val fh) (onGrid_val fy) hHY
      (by linarith only [hH3, hY2, hlow, hs0]) (by linarith only [hH4, hY1, hlow, hs0])
  -- `d = RN(D)`, `D = v - y`
  set D := H + L - Y with hDd
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (Mathri.Sin.fin_le (by
    rw [vd1, show H - Y + L = D by rw [hDd]; ring]; linarith only [hD1, hs1, hs0]))
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test
  have hlt := abs_lt_of_magW' fW fd ht
  rw [vd] at hlt
  -- `|D|` exceeds the error `B`
  have ed := roundAt_err D
  rw [hu] at ed
  have hdD := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
  have hD : B < |D| := by
    by_contra hc
    rw [not_lt] at hc
    have hDa := abs_nonneg D
    have hLa := abs_nonneg L
    have hWa : |val W| < (1 + 1 / 2 ^ 53) * |D| + η := by linarith only [hlt, hdD, ed]
    nlinarith only [hWa, hc, hW, hη, hη0, hDa, hLa]
  -- the sign of `d`
  have hd0 : val dd ≠ 0 := by
    intro h0
    rw [vd] at h0
    rw [h0, abs_zero] at hlt
    exact absurd hlt (not_lt.2 (abs_nonneg _))
  have sgn_p : 0 < val dd → 0 < D := by
    intro hp
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hp]
  have sgn_n : val dd < 0 → D < 0 := by
    intro hn
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hn]
  refine ⟨fy, by linarith only [hY2, hlow], nearest_of_rn vy, ?_,
    signW_bits fd (fun h => absurd h hd0) sgn_p sgn_n⟩
  rw [abs_sub_comm]
  exact lt_of_le_of_lt hy hD

set_option maxRecDepth 10000 in
/-- **The step truncates**: past the test, `stepZ y d` is a strict truncation of `s`. -/
theorem emStep_trunc {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 56 * |s|) (hW : B + (|val l| + |val W|) / 2 ^ 53 + 1 / 2 ^ 200 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62)
    (ht : ExecFloat.Binary.toNatBits W % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    TruncOK (stepZ (h + l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))) s := by
  obtain ⟨fy, hy63, hn, hnear, sd⟩ := emW_near fh fl fW hB1 hW hy hl hlow hs1 ht
  have hy0 : val (h + l) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hy63; exact absurd hy63 (not_le.2 (by norm_num))
  refine truncOK_stepZ (endsOK_of_near fy hy0 hn hnear sd) (word_two_of_abs fy ?_)
  refine lt_of_lt_of_le ?_ hy63
  rw [show (-1073 : ℤ) = -(1073 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))

/-- **The scaling by the word keeps a strict truncation**, for `2^k` of either sign, from a
positive normal `c` to a normal result below `2^1024`. -/
theorem truncOK_scaleZ {c : Binary64} {v : ℝ} (h : TruncOK c v) (hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c)
    {k : ℤ} (hck : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ k) (hv : v * 2 ^ k < 2 ^ (1024 : ℤ))
    (hv1 : v < 2 ^ (1024 : ℤ)) :
    TruncOK (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) +
      BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) (v * 2 ^ k) := by
  obtain ⟨fc, hcv, hlt, habove, hnf⟩ := h
  have hQ0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hQ' : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hc0 : 0 < val c := lt_of_lt_of_le (two_zpow_pos _) hc
  have hv0 : 0 < v := by
    by_contra hn; rw [not_lt] at hn; nlinarith only [hcv, hc0, hn]
  rw [abs_of_pos hc0, abs_of_pos hv0] at hlt
  have h3 : val c * 2 ^ k < 2 ^ (1024 : ℤ) := lt_of_le_of_lt (by nlinarith only [hlt, hQ0]) hv
  obtain ⟨fr, vr⟩ := scale_word fc k hc hck h3
  -- a binary64 between `c·2^k` and `v·2^k` scales back to one between `c` and `v`
  have back : ∀ w : Binary64, Fin64 w → val c * 2 ^ k ≤ |val w| → |val w| ≤ v * 2 ^ k →
      ∃ w' : Binary64, Fin64 w' ∧ val w' = |val w| * 2 ^ (-k) := by
    intro w hw hcw hwv
    have fa := abs_fin hw
    have va := val_abs hw
    have e1 : val c ≤ |val w| * 2 ^ (-k) := by
      have := mul_le_mul_of_nonneg_right hcw (two_zpow_pos (-k)).le
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one] at this; exact this
    have e2 : |val w| * 2 ^ (-k) ≤ v := by
      have := mul_le_mul_of_nonneg_right hwv (two_zpow_pos (-k)).le
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one] at this; exact this
    obtain ⟨f', v'⟩ := scale_word fa (-k) (by rw [va]; linarith only [hcw, hck])
      (by rw [va]; linarith only [hc, e1]) (by rw [va]; linarith only [e2, hv1])
    exact ⟨_, f', by rw [v', va]⟩
  refine ⟨fr, ?_, ?_, fun w hw hcw => ?_, fun w hw hwv => ?_⟩
  · rw [vr]; positivity
  · rw [vr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact mul_lt_mul_of_pos_right hlt hQ0
  · rw [vr, abs_of_pos (by positivity)] at hcw
    rw [abs_of_pos (by positivity)]
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨w', f', v'⟩ := back w hw hcw.le hle
    have hgt : |val c| < |val w'| := by
      rw [abs_of_pos hc0, v', abs_of_nonneg (by positivity)]
      have := mul_lt_mul_of_pos_right hcw (two_zpow_pos (-k))
      rwa [mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one] at this
    have := habove w' f' hgt
    rw [abs_of_pos hv0, v', abs_of_nonneg (by positivity)] at this
    have := mul_lt_mul_of_pos_right this hQ0
    rw [mul_assoc, hQ', mul_one] at this
    linarith only [this, hle]
  · have hw0 : 0 < val w := by rw [hwv]; positivity
    obtain ⟨w', f', v'⟩ := back w hw (by rw [abs_of_pos hw0, hwv]; nlinarith only [hlt, hQ0])
      (by rw [abs_of_pos hw0, hwv])
    refine hnf w' f' ?_
    rw [v', abs_of_pos hw0, hwv, mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one]

end Mathri.Expm1
