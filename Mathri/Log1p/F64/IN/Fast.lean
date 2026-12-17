/-
The fast path of the binary64 `log1p_in`: `asinh_in`'s (`Mathri.Asinh.arInZN`, `log X + c` without
Ziv's test, then `sin_in`'s step toward zero) on `log1p_cr`'s arguments `(X, c)`. For `x > 0` it is
`Mathri.Asinh.arInZN_ok`; for `-1 < x ≤ -2^-26` the target `ℓ = log(1 + x)` is negative, and the
parts of `log X + c` (`arInParts`, `arnInParts`) are bounded here with every quantity negated
(`arInParts_neg`, `arnInParts_neg`), as `Mathri.Log1p.F64.CR.ZivNeg` does for Ziv's test. `zStep`
then gives a strict truncation of `ℓ` or a NaN (`lpInZ_ok`). No axiom.
-/
module

public import Mathri.Asinh.F64.IN.NoFma.Fast
import Mathri.Asinh.F64.Kernel
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (zStep zStep_ok)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **The parts of `log X + c` for `ℓ < 0`**: for a normal `X > 0` and `c` with `log X + c` within
`2^-68·|ℓ|` of `ℓ ∈ [-750, -2^-28]` and `|c| ≤ 2^-20·|ℓ|`, `rh + l'` is within `64·2^-69·|ℓ|` of
`ℓ` (`Mathri.Asinh.arInParts_spec`, negated). -/
theorem arInParts_neg {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hc1 : |val c| ≤ -ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ -ℓ / 2 ^ 68) :
    Fin64 (arInParts W X c).1 ∧ Fin64 (arInParts W X c).2 ∧
      |val (arInParts W X c).1 + val (arInParts W X c).2 - ℓ| ≤ 64 / 2 ^ 69 * -ℓ ∧
      |val (arInParts W X c).2| ≤ 1 / 2 ^ 11 * -ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKer_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fH, -⟩ := lnw64_spec
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set Q := -ℓ with hQd
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  have hll : |y * Real.log 2 - ℓ| ≤ Q / 2 ^ 19 := by
    have := abs_sub (y * Real.log 2 + val c - ℓ) (val c)
    rw [show y * Real.log 2 + val c - ℓ - val c = y * Real.log 2 - ℓ by ring] at this
    have : Q / 2 ^ 68 + Q / 2 ^ 20 ≤ Q / 2 ^ 19 := by
      have := hQ0.le; ring_nf; nlinarith only [this]
    linarith only [‹|y * Real.log 2 - ℓ| ≤ _›, hc2, hc1, this]
  obtain ⟨l1, l2⟩ := abs_le.1 hll
  have hyl : y * Real.log 2 < 0 := by
    have : Q / 2 ^ 19 < Q := by
      have := hQ0; linarith only [this, (by positivity : 0 < Q / 2 ^ 19),
        (show Q / 2 ^ 19 * 2 ^ 19 = Q by field_simp)]
    linarith only [l2, this, hQd]
  have hy0 : y < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.1 h) Mathri.Real.log2_pos.le
    linarith only [this, hyl]
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne
    · exact h
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
  rw [abs_of_neg hyl] at s1 s2 s3
  set h := (l64Ker W X (d64 w1024)).1 with hh
  set l := (l64Ker W X (d64 w1024)).2 with hl
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  set ℓ' := -(y * Real.log 2) with hℓ'
  have hℓ'1 : ℓ' ≤ Q + Q / 2 ^ 19 := by linarith only [l1, hQd]
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, hℓ'1, hQ0]
  have bc : |val c| ≤ 1 := by linarith only [hc1, hℓ1, hQ0]
  -- `m = RN(t + c)`
  have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le t (val c); linarith only [this, bt, bc]))
  have em := roundAt_err (t + val c)
  rw [← add_val fm, hu] at em
  set m := val ((lnHead h).2 + c) with hmd
  have hη' : η ≤ 1 / 2 ^ 900 * Q := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 28) := by norm_num
    nlinarith only [this, hη, hℓ]
  have bm0 : |m - (t + val c)| ≤ Q / 2 ^ 72 := by
    have k := abs_add_le t (val c)
    have : 1 / 2 ^ 53 * |t + val c| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 50 * ℓ' + Q / 2 ^ 20) :=
      mul_le_mul_of_nonneg_left (by linarith only [k, s3, hc1]) (by norm_num)
    linarith only [em, this, hη', hℓ'1, hQ0]
  have hS : |rh + A + m - ℓ| ≤ 46 / 2 ^ 69 * Q := by
    have e : rh + A + m - ℓ = (rh + A + t - y * Real.log 2) + (m - (t + val c)) +
        (y * Real.log 2 + val c - ℓ) := by ring
    rw [e]
    have := abs_add_three (rh + A + t - y * Real.log 2) (m - (t + val c)) (y * Real.log 2 + val c - ℓ)
    have k : 43 / 2 ^ 69 * ℓ' ≤ 43 / 2 ^ 69 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [this, s1, bm0, hc2, k, hQ0]
  have hA : |A| ≤ 102 / 100 / 2 ^ 12 * Q := by
    have k : 101 / 100 / 2 ^ 12 * ℓ' ≤ 101 / 100 / 2 ^ 12 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [s2, k, hQ0]
  have ht : |m| ≤ 1 / 2 ^ 19 * Q := by
    have k1 := abs_sub_abs_le_abs_sub m (t + val c)
    have k2 := abs_add_le t (val c)
    have k : 1 / 2 ^ 50 * ℓ' ≤ 1 / 2 ^ 50 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [k1, k2, bm0, s3, hc1, k, hQ0]
  -- `l' = RN(A + m)`
  have bAm : |A + m| ≤ 103 / 100 / 2 ^ 12 * Q := by
    have := abs_add_le A m; linarith only [this, hA, ht, hQ0]
  have fl' : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c)) :=
    fma_fin g2 fH fm (big1023 (by linarith only [bAm, hℓ1, hQ0]))
  have el := roundAt_err (A + m)
  rw [← fma_val fl', hu] at el
  set l' := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c))
  have bl : |l' - (A + m)| ≤ 17 / 2 ^ 69 * Q := by
    have : 1 / 2 ^ 53 * |A + m| ≤ 1 / 2 ^ 53 * (103 / 100 / 2 ^ 12 * Q) :=
      mul_le_mul_of_nonneg_left bAm (by norm_num)
    linarith only [el, this, hη', hQ0]
  refine ⟨f1, fl', ?_, ?_⟩
  · have e : rh + l' - ℓ = (rh + A + m - ℓ) + (l' - (A + m)) := by ring
    show |rh + l' - ℓ| ≤ _
    rw [e]
    have := abs_add_le (rh + A + m - ℓ) (l' - (A + m))
    linarith only [this, hS, bl, hQ0]
  · have := abs_sub_abs_le_abs_sub l' (A + m)
    show |l'| ≤ _
    linarith only [this, bl, bAm, hQ0]

/-- `Mathri.Asinh.arnInParts_spec`'s real core, as it states it (`0 ≤ y`). -/
private theorem arn_real' {ℓ y Λ L rh d c m E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : 0 ≤ y)
    (hL : L = y * Λ) (hℓ : 1 / 2 ^ 28 ≤ ℓ)
    (hs : |rh + d - L| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * L)
    (hd : |d| ≤ 1 / 2 ^ 12 * y) (hcl : |L + c - ℓ| ≤ ℓ / 2 ^ 68) (hc : |c| ≤ ℓ / 2 ^ 20)
    (hm : |m - (d + c)| ≤ 1 / 2 ^ 53 * |d + c| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |rh + m - ℓ| ≤ 143 / 2 ^ 69 * ℓ ∧ |m| ≤ 1 / 2 ^ 11 * ℓ := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hyL : 6931 / 10000 * y ≤ L := by rw [hL]; nlinarith only [hΛ, hy]
  clear hL hΛ
  have hEℓ : E ≤ ℓ / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 28 / 2 ^ 900 := by norm_num
    linarith only [hE, this, hℓ]
  obtain ⟨l1, l2⟩ := abs_le.1 hcl
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hL1 : L ≤ ℓ + ℓ / 2 ^ 19 := by linarith only [l2, c1, hℓ0]
  have hyb : y ≤ 14428 / 10000 * L := by linarith only [hyL, hy]
  have bdc : |d + c| ≤ 14470 / 10000 / 2 ^ 12 * ℓ := by
    have := abs_add_le d c; linarith only [this, hd, hyb, hL1, hc, hℓ0]
  have k53 := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have em : |m - (d + c)| ≤ 2 / 2 ^ 65 * ℓ := by linarith only [hm, k53, hEℓ, hℓ0]
  have bm : |m| ≤ 1448 / 1000 / 2 ^ 12 * ℓ := by
    have := abs_sub_abs_le_abs_sub m (d + c); linarith only [this, em, bdc, hℓ0]
  refine ⟨?_, by linarith only [bm, hℓ0]⟩
  have e : rh + m - ℓ = (rh + d - L) + (m - (d + c)) + (L + c - ℓ) := by ring
  rw [e]
  have k := abs_add_three (rh + d - L) (m - (d + c)) (L + c - ℓ)
  have em' : |m - (d + c)| ≤ 1 / 2 ^ 53 * (14470 / 10000 / 2 ^ 12 * ℓ) + ℓ / 2 ^ 900 := by
    linarith only [hm, k53, hEℓ]
  linarith only [k, hs, em', hcl, hL1, hℓ0]

set_option maxRecDepth 8000 in
/-- **The parts of `log X + c` without FMA, for `ℓ < 0`** (`Mathri.Asinh.arnInParts_spec`,
negated): `rh + m` within `143·2^-69·|ℓ|` of `ℓ`. -/
theorem arnInParts_neg {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hc1 : |val c| ≤ -ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ -ℓ / 2 ^ 68) :
    Fin64 (arnInParts W X c).1 ∧ Fin64 (arnInParts W X c).2 ∧
      |val (arnInParts W X c).1 + val (arnInParts W X c).2 - ℓ| ≤ 143 / 2 ^ 69 * -ℓ ∧
      |val (arnInParts W X c).2| ≤ 1 / 2 ^ 11 * -ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKerD_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set Q := -ℓ with hQd
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  have hΛ := Mathri.Real.log2_gt
  have hΛ0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hyl : y * Real.log 2 < 0 := by
    obtain ⟨-, l2⟩ := abs_le.1 hc2
    obtain ⟨c1, -⟩ := abs_le.1 hc1
    have : Q / 2 ^ 68 + Q / 2 ^ 20 < Q := by
      have : Q / 2 ^ 68 + Q / 2 ^ 20 = Q * (1 / 2 ^ 68 + 1 / 2 ^ 20) := by ring
      rw [this]; nlinarith only [hQ0]
    linarith only [l2, c1, this, hQd]
  have hy0 : y < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.1 h) hΛ0.le
    linarith only [this, hyl]
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne
    · exact h
  obtain ⟨frh, fd, hs, hd, -⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
  rw [abs_of_neg hyl] at hs
  rw [abs_of_neg hy0] at hd
  unfold arnInParts
  dsimp only
  set q := lnHeadD (l64dKer W X (d64 w1024)).1 (l64dKer W X (d64 w1024)).2 with hq
  have bc : |val c| ≤ 1 := by
    have : Q / 2 ^ 20 ≤ 1 := by linarith only [hℓ1]
    linarith only [hc1, this]
  have bd : |val q.2| ≤ 1 := by
    have : 1 / 2 ^ 12 * -y ≤ 1 := by
      have := (abs_le.1 hy1).1; linarith only [this]
    linarith only [hd, this]
  have fm : Fin64 (q.2 + c) := add_fin fd fc (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bd, bc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  -- the real core on the negated quantities
  have hs' : |-val q.1 + -val q.2 - -(y * Real.log 2)| ≤
      (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * -(y * Real.log 2) := by
    rw [show -val q.1 + -val q.2 - -(y * Real.log 2) = -(val q.1 + val q.2 - y * Real.log 2) by ring,
      abs_neg]; exact hs
  have hd' : |-val q.2| ≤ 1 / 2 ^ 12 * -y := by rw [abs_neg]; exact hd
  have hcl' : |-(y * Real.log 2) + -val c - Q| ≤ Q / 2 ^ 68 := by
    rw [show -(y * Real.log 2) + -val c - Q = -(y * Real.log 2 + val c - ℓ) by rw [hQd]; ring,
      abs_neg]; exact hc2
  have hc' : |-val c| ≤ Q / 2 ^ 20 := by rw [abs_neg]; exact hc1
  have hm' : |-val (q.2 + c) - (-val q.2 + -val c)| ≤ 1 / 2 ^ 53 * |-val q.2 + -val c| + η := by
    rw [show -val (q.2 + c) - (-val q.2 + -val c) = -(val (q.2 + c) - (val q.2 + val c)) by ring,
      abs_neg, show -val q.2 + -val c = -(val q.2 + val c) by ring, abs_neg]; exact em
  obtain ⟨hS, bm⟩ := arn_real' hΛ (by linarith only [hy0]) (show -(y * Real.log 2) = -y * Real.log 2
    by ring) hℓ hs' hd' hcl' hc' hm' hη
  rw [abs_neg] at bm
  refine ⟨frh, fm, ?_, bm⟩
  rw [show val q.1 + val (q.2 + c) - ℓ = -(-val q.1 + -val (q.2 + c) - Q) by rw [hQd]; ring, abs_neg]
  exact hS

set_option maxRecDepth 8000 in
/-- **The fast path of `log1p_in`** (`Mathri.Asinh.arInZN`, with FMA or without) is a strict
truncation of `ℓ`, or not finite, for `ℓ` of either sign. -/
theorem lpInZ_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ |ℓ|)
    (hℓ1 : |ℓ| ≤ 750) (hc1 : |val c| ≤ |ℓ| / 2 ^ 20)
    (hc2 : |Real.log (val X) + val c - ℓ| ≤ |ℓ| / 2 ^ 68) :
    ¬ Fin64 (arInZN nf W X c) ∨ TruncOK (arInZN nf W X c) ℓ := by
  rcases le_or_gt 0 ℓ with h0 | h0
  · rw [abs_of_nonneg h0] at hℓ hℓ1 hc1 hc2
    exact arInZN_ok nf hI fX hlo fc hℓ hℓ1 hc1 hc2
  rw [abs_of_neg h0] at hℓ hℓ1 hc1 hc2
  have ha : |ℓ| = -ℓ := abs_of_neg h0
  cases nf
  · simp only [arInZN, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f1, f2, e1, e2⟩ := arInParts_neg hI fX hlo fc hℓ hℓ1 hc1 hc2
    obtain ⟨fE, vE⟩ := wInE62_spec
    exact zStep_ok f1 f2 fE vE (by norm_num) (by norm_num) (K := 64 / 2 ^ 69) (by norm_num)
      (by norm_num) (by norm_num) (by rw [ha]; exact e1)
      (by rw [ha]; linarith only [e2, h0]) (by rw [ha]; linarith only [hℓ])
      (by rw [ha]; linarith only [hℓ1])
  · simp only [arInZN, ↓reduceIte]
    obtain ⟨f1, f2, e1, e2⟩ := arnInParts_neg hI fX hlo fc hℓ hℓ1 hc1 hc2
    obtain ⟨fE, vE⟩ := Mathri.Sinh.wE61_spec
    exact zStep_ok f1 f2 fE vE (by norm_num) (by norm_num) (K := 143 / 2 ^ 69) (by norm_num)
      (by norm_num) (by norm_num) (by rw [ha]; exact e1)
      (by rw [ha]; linarith only [e2, h0]) (by rw [ha]; linarith only [hℓ])
      (by rw [ha]; linarith only [hℓ1])

end Mathri.Log1p
