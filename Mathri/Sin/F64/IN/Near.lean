/-
The test of the fast paths of the binary64 `sin_in`, `cos_in` and `tan_in`, with and without FMA: from a
kernel's `(h, l)`, `y = RN(h + l)` and `d = RN((h - y) + l)`, and the test that the magnitude word
of `d` exceeds that of `RN(h·e)`.

With `v = h + l` within `K·|s|` of `s`, `D = v - y`: `h - y` is exact (Sterbenz), so `d = RN(D)`.
Past the test, `|D| > K·|s|` when `K·(1 + 2^-9)·(1 + 2^-52) + 2^-120 ≤ e·(1 - 2^-52)`: `s` is nearer
to `v` than `y` is (`z_near`). The `sin` kernel with FMA has `K = 37·2^-69` and `e = 2^-62`, the
FMA-free one `K = 41·2^-64` and `e = 3·2^-60`; the `tan` quotient `K = 2^-61` and `e = 2^-60`.
-/
module

import Mathri.Sin.F64.CR.Fast
public import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **Magnitude words order magnitudes**: of two finite binary64 numbers, the one whose word without
its sign is smaller has the smaller magnitude. -/
private theorem abs_lt_of_mag {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < ExecFloat.Binary.toNatBits b % 2 ^ 63) :
    |val a| < |val b| := by
  rw [abs_val_word ha, abs_val_word hb]
  exact wordVal_lt h

/-- `RN` of a difference of two values of the same sign within a factor of two is exact, whatever
the sign. -/
private theorem sterbenz_abs {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hab : 0 < a * b)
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
/-- **The fast path's test**: if `h + l` is within `K·|s|` of `s`, `|l| ≤ 2^-10·|s|`,
`2^-61 ≤ |s| ≤ 2^62` and the magnitude word of `d = RN(RN(h - RN(h + l)) + l)` exceeds that of
`RN(h·e)`, then `y = RN(h + l)` is a nearest binary64 to `v = h + l`, `s` is nearer to `v` than
`y` is, `d` has the sign of `v - y`, and `|y| ≥ 2^-63`. -/
private theorem z_near {h l E : Binary64} {s K e : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (vE : val E = e) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 50) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 58)
    (hKe : K * (1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 120 ≤ e * (1 - 1 / 2 ^ 52))
    (hy : |val h + val l - s| ≤ K * |s|) (hl : |val l| ≤ 1 / 2 ^ 10 * |s|)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62)
    (ht : ExecFloat.Binary.toNatBits (h * E) % 2 ^ 63 <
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
  -- the kernel's error, below `2^-58·|s|`
  have hKs0 : 0 ≤ K * |s| := mul_nonneg hK0 (abs_nonneg s)
  have hKs1 : K * |s| ≤ 1 / 2 ^ 58 * |s| := mul_le_mul_of_nonneg_right hK1 (abs_nonneg s)
  -- `|h|` against `|s|`
  have hab := abs_add_le H L
  have hsa := abs_sub_abs_le_abs_sub s (H + L)
  have hsb := abs_sub_abs_le_abs_sub (H + L) s
  rw [abs_sub_comm] at hsa
  have hHL := abs_sub_abs_le_abs_sub H (-L)
  rw [sub_neg_eq_add, abs_neg] at hHL
  have hH1 : |s| ≤ (1 + 1 / 2 ^ 9) * |H| := by
    linarith only [hsa, hy, hab, hl, hlow, hKs1]
  have hH2 : |H| ≤ (1 + 1 / 2 ^ 9) * |s| := by
    linarith only [hsb, hy, hHL, hl, abs_nonneg s, hKs1]
  have hHl : 1 / 2 ^ 62 ≤ |H| := by linarith only [hH1, hlow]
  -- `y = RN(v)`
  have fy : Fin64 (h + l) := add_fin fh fl (fin_le (by linarith only [hab, hH2, hl, hs1]))
  have vy : val (h + l) = Model.roundAt fmt (H + L) := add_val fy
  set Y := val (h + l) with hYd
  have ey := roundAt_err (H + L)
  rw [← vy, hu] at ey
  have hvs1 : |H + L| ≤ (1 + 1 / 2 ^ 58) * |s| := by linarith only [hsb, hy, abs_nonneg s, hKs1]
  have hvs2 : (1 - 1 / 2 ^ 58) * |s| ≤ |H + L| := by linarith only [hsa, hy, abs_nonneg s, hKs1]
  have hYv := abs_sub_abs_le_abs_sub Y (H + L)
  have hYv' := abs_sub_abs_le_abs_sub (H + L) Y
  rw [abs_sub_comm] at hYv'
  have hηs : η ≤ 1 / 2 ^ 139 * |s| := by linarith only [hη, hlow]
  have hY1 : |Y| ≤ (1 + 1 / 2 ^ 52) * |s| := by linarith only [hYv, ey, hvs1, hηs, abs_nonneg s]
  have hY2 : (1 - 1 / 2 ^ 52) * |s| ≤ |Y| := by linarith only [hYv', ey, hvs2, hvs1, hηs, abs_nonneg s]
  -- `H` and `Y` share a sign
  have hD1 : |H + L - Y| ≤ 1 / 2 ^ 52 * |s| := by
    rw [abs_sub_comm]; linarith only [ey, hvs1, hηs, abs_nonneg s]
  have hHY : 0 < H * Y := by
    refine pos_mul_of_near ?_
    have h1 : H - Y = (H + L - Y) - L := by ring
    have h2 := abs_sub (H + L - Y) L
    rw [← h1] at h2
    linarith only [h2, hD1, hl, hY2, hlow]
  -- `h - y` is exact
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (fin_le (by
    have := abs_sub H Y; linarith only [this, hH2, hY1, hs1, abs_nonneg s]))
  have vd1 : val (h - (h + l)) = H - Y := by
    rw [sub_val fd1]
    exact sterbenz_abs (onGrid_val fh) (onGrid_val fy) hHY
      (by linarith only [hH2, hY2, hlow, abs_nonneg s]) (by linarith only [hH1, hY1, hlow, abs_nonneg s])
  -- `d = RN(D)`, `D = v - y`
  set D := H + L - Y with hDd
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (fin_le (by
    rw [vd1, show H - Y + L = D by rw [hDd]; ring]; linarith only [hD1, hs1, abs_nonneg s]))
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test
  have hHe0 : 0 ≤ |H| * e := mul_nonneg (abs_nonneg H) he0.le
  have hHe1 : |H| * e ≤ (1 + 1 / 2 ^ 9) * 2 ^ 12 := by
    have := mul_le_mul hH2 he1 he0.le (by positivity)
    linarith only [this, hs1, he0]
  have fhE : Fin64 (h * E) := mul_fin fh fE (fin_le (by
    rw [vE, abs_mul, abs_of_pos he0]; linarith only [hHe1]))
  have ehE := roundAt_err (H * val E)
  rw [← mul_val fhE, hu, vE, abs_mul, abs_of_pos he0] at ehE
  have hlt := abs_lt_of_mag fhE fd ht
  rw [vd] at hlt
  have hE1 := abs_sub_abs_le_abs_sub (H * e) (val (h * E))
  rw [abs_sub_comm, abs_mul, abs_of_pos he0] at hE1
  -- `|D|` exceeds the kernel's error
  have ed := roundAt_err D
  rw [hu] at ed
  have hdD := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
  have hD : K * |s| < |D| := by
    have h5 : |H| * e * (1 - 1 / 2 ^ 53) - η < (1 + 1 / 2 ^ 53) * |D| + η := by
      linarith only [hlt, hdD, ed, hE1, ehE]
    by_contra hc
    rw [not_lt] at hc
    have hKH0 : 0 ≤ K * |H| := mul_nonneg hK0 (abs_nonneg H)
    have hKH : K * |s| ≤ (1 + 1 / 2 ^ 9) * (K * |H|) := by
      have := mul_le_mul_of_nonneg_left hH1 hK0; linarith only [this]
    have hKeH := mul_le_mul_of_nonneg_right hKe (abs_nonneg H)
    have hηH : η ≤ 1 / 2 ^ 130 * |H| := by linarith only [hη, hHl]
    linarith only [h5, hc, hKH, hKH0, hKeH, hηH, hHe0, hHl]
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

/-! ## The test and the step toward zero -/

/-- The fast path's last step from a kernel's `(h, l)`, for the word `E` of `e`: `y = RN(h + l)` and
`d = RN((h - y) + l)`; the truncation `stepZ y d` when the magnitude word of `d` exceeds that of
`RN(h·e)`, else NaN. -/
def zStep (E h l : Binary64) : Binary64 :=
  let y := h + l
  let d := h - y + l
  if ExecFloat.Binary.toNatBits (h * E) % 2 ^ 63 < ExecFloat.Binary.toNatBits d % 2 ^ 63 then
    stepZ y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- **The last step is a strict truncation of `s`, or not finite**, under the hypotheses of
`z_near`. -/
theorem zStep_ok {h l E : Binary64} {s K e : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (vE : val E = e) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 50) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 58)
    (hKe : K * (1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 120 ≤ e * (1 - 1 / 2 ^ 52))
    (hy : |val h + val l - s| ≤ K * |s|) (hl : |val l| ≤ 1 / 2 ^ 10 * |s|)
    (hlow : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62) :
    ¬ Fin64 (zStep E h l) ∨ TruncOK (zStep E h l) s := by
  unfold zStep
  dsimp only
  split_ifs with ht
  · right
    obtain ⟨fy, hy63, hn, hnear, sd⟩ := z_near fh fl fE vE he0 he1 hK0 hK1 hKe hy hl hlow hs1 ht
    have hy0 : val (h + l) ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hy63; exact absurd hy63 (not_le.2 (by norm_num))
    refine truncOK_stepZ (endsOK_of_near fy hy0 hn hnear sd) (word_two_of_abs fy ?_)
    refine lt_of_lt_of_le ?_ hy63
    rw [show (-1073 : ℤ) = -(1073 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  · left; unfold Fin64; decide

end Mathri.Sin
