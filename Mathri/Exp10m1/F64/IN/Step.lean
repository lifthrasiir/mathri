/-
The step toward zero of the binary64 `exp10m1_in` past the test `|d| > |w|`, `y = RN(s + l)`,
`d = RN((s - y) + l)`:

* on the small paths (`smStep_trunc`, `smZS_trunc`): `Mathri.Expm1.emW_near` and `emStep_trunc`
  with `cr`'s slack `2^-1000` and down to `|10^x - 1| ≥ 2^-900` (`Mathri.Exp10m1.SmOK`), since the
  tiny path reaches `|x| = 2^-480`;
* on the exp path (`e10ExpStep_trunc`): `Mathri.Expm1.emExpStep_trunc` on `cr`'s `ExpOK10`, the
  scaling by `2^ie` and the sign of `x` after the step.

In either case `stepZ y d` truncates `10^x - 1` strictly (`Mathri.F64.TruncOK`).
-/
module

public import Mathri.Exp10m1.F64.CR.ExpPath
public import Mathri.Exp10m1.F64.CR.Small
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.F64.EndsZ
import Mathri.Expm1.F64.IN.Near
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.F64.Abs
import Mathri.F64.Interval
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Sin.F32.CR.Fast

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (emZS emFin)

set_option exponentiation.threshold 2000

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
/-- **The test on the small paths** (`Mathri.Expm1.emW_near` with the slack `2^-1000`, from
`|s| ≥ 2^-900`): `y = RN(h + l)` is a nearest binary64 to `v = h + l`, `s` is nearer to `v` than `y`
is, `d` has the sign of `v - y`, and `|y| ≥ 2^-901`. -/
theorem smW_near {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 56 * |s|) (hW : B + (|val l| + |val W|) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 900 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62)
    (ht : ExecFloat.Binary.toNatBits W % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    Fin64 (h + l) ∧ 1 / 2 ^ 901 ≤ |val (h + l)| ∧ Nearest (h + l) (val h + val l) ∧
      |s - (val h + val l)| < |val h + val l - val (h + l)| ∧
      SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))
        (val h + val l - val (h + l)) := by
  have hu := u_eq
  have hη := η_le1000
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
  have hηs : η ≤ 1 / 2 ^ 100 * |s| := by linarith only [hη, hlow]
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
/-- **The step truncates** on the small paths. -/
theorem smStep_trunc {h l W : Binary64} {s B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fW : Fin64 W)
    (hB1 : B ≤ 1 / 2 ^ 56 * |s|) (hW : B + (|val l| + |val W|) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ |val W|)
    (hy : |val h + val l - s| ≤ B) (hl : |val l| ≤ |s| / 8)
    (hlow : 1 / 2 ^ 900 ≤ |s|) (hs1 : |s| ≤ 2 ^ 62)
    (ht : ExecFloat.Binary.toNatBits W % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    TruncOK (stepZ (h + l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))) s := by
  obtain ⟨fy, hy63, hn, hnear, sd⟩ := smW_near fh fl fW hB1 hW hy hl hlow hs1 ht
  have hy0 : val (h + l) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hy63; exact absurd hy63 (not_le.2 (by norm_num))
  refine truncOK_stepZ (endsOK_of_near fy hy0 hn hnear sd) (word_two_of_abs fy ?_)
  refine lt_of_lt_of_le ?_ hy63
  rw [show (-1073 : ℤ) = -(1073 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))

/-- The magnitude test on words. -/
private theorem magW_lt {a b : BitVec 64}
    (h : (a &&& 0x7fffffffffffffff#64).toNat < (b &&& 0x7fffffffffffffff#64).toNat) :
    a.toNat % 2 ^ 63 < b.toNat % 2 ^ 63 := by
  have e : ∀ c : BitVec 64, (c &&& 0x7fffffffffffffff#64).toNat = c.toNat % 2 ^ 63 := fun c => by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rwa [e, e] at h

/-- **A small path with the step**: the accurate result `A` (a strict truncation itself), or the
step's. -/
theorem smZS_trunc {s l w : Binary64} {y : ℝ} (h : SmOK s l w y) {A : Binary64} (hA : TruncOK A y) :
    TruncOK (emZS stepZ A w s l) y := by
  obtain ⟨fs, fl, fw, hw0, -, -, -, ⟨δ, hd, hm⟩, hl8, hwy, hlow, hhi⟩ := h
  unfold emZS
  simp only
  split_ifs with ht
  · have ht' := magW_lt ht
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)] at ht'
    have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) hd
    have hwa : |val w| = val w := abs_of_nonneg hw0
    refine smStep_trunc fs fl fw (B := δ) ?_ (by rw [hwa]; exact hm) hd hl8 hlow hhi ht'
    have : δ ≤ val w := by
      have : 0 ≤ (|val l| + val w) / 2 ^ 53 := by positivity
      linarith only [hm, this]
    linarith only [this, hwy]
  · exact hA

set_option maxRecDepth 10000 in
private theorem w128_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) = 1 / 128 := by
  have := of_decodes (w := 0x3f80000000000000) (q := 1 / 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
/-- **The exp path's step**: past the test, the scaled step truncates `10^x - 1` strictly
(`Mathri.Expm1.emExpStep_trunc` on `ExpOK10`). -/
theorem e10ExpStep_trunc {x : Binary64} {p : Binary64 × Binary64 × Binary64 × BitVec 64}
    (hok : ExpOK10 x p)
    (ht : ExecFloat.Binary.toNatBits p.2.2.1 % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1) % 2 ^ 63) :
    TruncOK (emFin x p.2.2.2 (stepZ (p.1 + p.2.1)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))))
      (e10m1 (val x)) := by
  obtain ⟨ie, Y, hK, hie, ⟨δ, fs, fl, fw, hd, hW, hw0, -, hl, hs⟩, hwY, hY, hYb, hE⟩ := hok
  have hY0 : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have hYa : |Y| = Y := abs_of_pos hY0
  have hWa : |val p.2.2.1| = val p.2.2.1 := abs_of_nonneg hw0
  have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) hd
  have hδ : δ ≤ val p.2.2.1 := by
    have : 0 ≤ (|val p.2.1| + val p.2.2.1) / 2 ^ 53 := by positivity
    linarith only [hW, this]
  have hlw : |val p.2.1| / 2 ^ 53 ≤ val p.2.2.1 := by
    have : 0 ≤ val p.2.2.1 / 2 ^ 53 := by positivity
    have e : (|val p.2.1| + val p.2.2.1) / 2 ^ 53 = |val p.2.1| / 2 ^ 53 + val p.2.2.1 / 2 ^ 53 := by ring
    linarith only [hW, this, hd0, e]
  have hYup : Y ≤ 2 ^ 61 := by
    have a := abs_le.1 hd
    have r1 := le_abs_self (val p.1)
    have r2 := le_abs_self (val p.2.1)
    have : δ ≤ Y / 2 ^ 56 := hδ.trans hwY
    linarith only [a.1, r1, r2, hs, hl, this]
  have t0 := Mathri.Expm1.emStep_trunc fs fl fw (s := Y) (B := δ)
    (by rw [hYa]; linarith only [hδ, hwY]) (by rw [hWa]; exact hW) hd
    (by rw [hYa]; linarith only [hlw, hwY]) (by rw [hYa]; linarith only [hY])
    (by rw [hYa]; linarith only [hYup]) ht
  set c := stepZ (p.1 + p.2.1) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))
  -- `c ≥ 1/128`
  obtain ⟨f8, v8⟩ := w128_spec
  have hc8 := Mathri.Sinh.truncOK_abs_ge t0 f8 (by rw [v8, hYa]; norm_num; linarith only [hY])
  have hc0 : 0 < val c := by
    have := t0.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hY0]
  rw [v8, abs_of_pos hc0, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)] at hc8
  have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-7 : ℤ) * 2 ^ ie := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hck : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ ie := by
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (two_zpow_pos ie).le)
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; exact hc8
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 128 := by
      rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans hc8
  have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
  have hv : Y * 2 ^ ie < 2 ^ (1024 : ℤ) := by nlinarith only [hYb, hz]
  have hv1 : Y < 2 ^ (1024 : ℤ) := by
    have : Y ≤ 2 ^ (62 : ℤ) := by
      rw [show (2 : ℝ) ^ (62 : ℤ) = 2 ^ 62 by norm_num]; linarith only [hYup]
    exact lt_of_le_of_lt this (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have t1 := Mathri.Expm1.truncOK_scaleZ t0 hc hck hv hv1
  rw [hK, hE]
  unfold emFin Mathri.Expm1.sgnOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs
  · rw [one_mul]; exact t1
  · rw [neg_one_mul]; exact truncOK_neg t1

end Mathri.Exp10m1
