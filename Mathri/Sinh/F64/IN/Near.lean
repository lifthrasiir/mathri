/-
The test of the fast paths of the binary64 `sinh_in`, `cosh_in` and `tanh_in`: from a pair `(h, l)`
within `B` of `s`, `y = RN(h + l)` and `d = RN((h - y) + l)`, and the test that the magnitude word of
`d` exceeds that of a width `W` with `(1 + 2^-52)·B + 2^-190 ≤ |W|` (`zStepW`).

As `Mathri.Sin.zStep`, whose width is `RN(h·e)` for a relative error: here the width is any word,
the one of the Ziv test of `mathri_<f>_cr` (an error that follows `|n|`, not `|s|`, in the
polynomial paths), so the fast path of `_in` fails where that of `_cr` does. `h - y` is exact
(Sterbenz, with `|l| ≤ |s|/8`), so `d = RN(D)`, `D = v - y`, `v = h + l`; past the test `|D| > B`:
`s` is nearer to `v` than `y` is, `y` is a nearest binary64 to `v` and `d` has the sign of `v - y`,
so `stepZ y d` is the truncation of `s` (`Mathri.F64.truncOK_stepZ`).
-/
module

public import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.Interval
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Fast

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Of two finite binary64 numbers, the one with the smaller magnitude word has the smaller
magnitude. -/
private theorem abs_lt_of_magW {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < ExecFloat.Binary.toNatBits b % 2 ^ 63) :
    |val a| < |val b| := by
  rw [abs_val_word ha, abs_val_word hb]
  exact wordVal_lt h

/-- `RN` of a difference of two values of the same sign within a factor of two is exact. -/
private theorem sterbenz_absW {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hab : 0 < a * b)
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
/-- **The test**: if `h + l` is within `B ≤ 2^-57·|s|` of `s`, `|l| ≤ |s|/8`, `2^-61 ≤ |s| ≤ 2^62`
and the magnitude word of `d = RN(RN(h - RN(h + l)) + l)` exceeds that of `W`, with
`(1 + 2^-52)·B + 2^-190 ≤ |W|`, then `y = RN(h + l)` is a nearest binary64 to `v = h + l`, `s` is
nearer to `v` than `y` is, `d` has the sign of `v - y`, and `|y| ≥ 2^-63`. -/
private theorem zW_near {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 57 * |s|) (hW : (1 + 1 / 2 ^ 52) * B + 1 / 2 ^ 190 ≤ |val W|)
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
  have hvs1 : |H + L| ≤ (1 + 1 / 2 ^ 57) * |s| := by linarith only [hsb, hy, hs0, hB1]
  have hvs2 : (1 - 1 / 2 ^ 57) * |s| ≤ |H + L| := by linarith only [hsa, hy, hs0, hB1]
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
    exact sterbenz_absW (onGrid_val fh) (onGrid_val fy) hHY
      (by linarith only [hH3, hY2, hlow, hs0]) (by linarith only [hH4, hY1, hlow, hs0])
  -- `d = RN(D)`, `D = v - y`
  set D := H + L - Y with hDd
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (Mathri.Sin.fin_le (by
    rw [vd1, show H - Y + L = D by rw [hDd]; ring]; linarith only [hD1, hs1, hs0]))
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test
  have hlt := abs_lt_of_magW fW fd ht
  rw [vd] at hlt
  -- `|D|` exceeds the error `B`
  have ed := roundAt_err D
  rw [hu] at ed
  have hdD := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
  have hD : B < |D| := by
    by_contra hc
    rw [not_lt] at hc
    have hDa := abs_nonneg D
    linarith only [hlt, hdD, ed, hc, hW, hη, hDa]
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

/-- The fast path's last step from a pair `(h, l)` and a width `W`, then `fin`: `y = RN(h + l)` and
`d = RN((h - y) + l)`; `fin (stepZ y d)` when the magnitude word of `d` exceeds that of `W`, else
NaN. -/
def zStepWF (fin : Binary64 → Binary64) (W h l : Binary64) : Binary64 :=
  let y := h + l
  let d := h - y + l
  if ExecFloat.Binary.toNatBits W % 2 ^ 63 < ExecFloat.Binary.toNatBits d % 2 ^ 63 then
    fin (stepZ y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d)))
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The last step alone. -/
abbrev zStepW (W h l : Binary64) : Binary64 := zStepWF id W h l

set_option maxRecDepth 10000 in
/-- **The last step is NaN, or `fin` of a strict truncation of `s`**, under the hypotheses of
`zW_near`. -/
theorem zStepWF_ok (fin : Binary64 → Binary64) {h l W : Binary64} {s B : ℝ} (fh : Fin64 h)
    (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 57 * |s|) (hW : (1 + 1 / 2 ^ 52) * B + 1 / 2 ^ 190 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62) :
    zStepWF fin W h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      ∃ c, zStepWF fin W h l = fin c ∧ TruncOK c s := by
  unfold zStepWF
  dsimp only
  split_ifs with ht
  · right
    obtain ⟨fy, hy63, hn, hnear, sd⟩ := zW_near fh fl fW hB1 hW hy hl hlow hs1 ht
    have hy0 : val (h + l) ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hy63; exact absurd hy63 (not_le.2 (by norm_num))
    refine ⟨_, rfl, truncOK_stepZ (endsOK_of_near fy hy0 hn hnear sd) (word_two_of_abs fy ?_)⟩
    refine lt_of_lt_of_le ?_ hy63
    rw [show (-1073 : ℤ) = -(1073 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  · left; rfl

/-- **The last step is a strict truncation of `s`, or not finite.** -/
theorem zStepW_ok {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 57 * |s|) (hW : (1 + 1 / 2 ^ 52) * B + 1 / 2 ^ 190 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62) :
    ¬ Fin64 (zStepW W h l) ∨ TruncOK (zStepW W h l) s := by
  unfold zStepW
  rcases zStepWF_ok id fh fl fW hB1 hW hy hl hlow hs1 with h | ⟨c, hc, ht⟩
  · left; rw [h]; unfold Fin64; decide
  · right; rw [hc]; exact ht

end Mathri.Sinh
