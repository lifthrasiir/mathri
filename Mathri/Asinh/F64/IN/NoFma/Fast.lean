/-
The fast path of the binary64 `asinh_in`, `acosh_in` and `atanh_in` without FMA: `log X + c` as
the FMA-free fast path of `asinh_cr` computes it (`Mathri.Asinh.asnZiv`), without Ziv's test, then
the test and the step toward zero of `Mathri.Asinh.F64.IN.Fast` (`Mathri.Sin.zStep`), at the width
`e = 2^-61` in place of `2^-62`:

    (h, l) = l64dKer X,   (rh, d) = lnHeadD h l,   m = RN(d + c)
    asinh, acosh:  zStep(rh, m)                   ≈ ℓ = log X + c
    atanh:         zStep(rh·½, m·½)               ≈ ℓ/2

`rh + m` is within `143·2^-69·ℓ` of `ℓ` (`arnInParts_spec`, as in `asnZiv_spec`), and `|m|` at most
`1.45·2^-12·ℓ`, so that `zStep` gives a strict truncation of `ℓ` (of `ℓ/2`: `zHalf_ok`, `177·2^-69`),
or a NaN when its test fails (`arnInZ_ok`, `atnInZ_ok`). `arInZN` and `atInZN` choose between the
two fast paths. No axiom.
-/
module

public import Mathri.Asinh.F64.IN.Fast
public import Mathri.Asinh.F64.CR.NoFma.Ziv
import Mathri.Asinh.F64.Kernel
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (zStep zStep_ok)

set_option exponentiation.threshold 2000

/-- The parts `(rh, m)` of `log X + c` without FMA, before any rounding of their sum. -/
def arnInParts (W : L64Words) (X c : Binary64) : Binary64 × Binary64 :=
  let r := l64dKer W X (d64 w1024)
  let q := lnHeadD r.1 r.2
  (q.1, q.2 + c)

/-- The fast path of `asinh_in` and `acosh_in` without FMA: a strict truncation of `log X + c`, or
NaN. -/
def arnInZ (W : L64Words) (X c : Binary64) : Binary64 :=
  zStep (d64 Mathri.Sinh.wE61) (arnInParts W X c).1 (arnInParts W X c).2

/-- The fast path of `atanh_in` without FMA: a strict truncation of `(log X + c)/2`, or NaN. -/
def atnInZ (W : L64Words) (X c : Binary64) : Binary64 :=
  zStep (d64 Mathri.Sinh.wE61) ((arnInParts W X c).1 * d64 wHalfAt)
    ((arnInParts W X c).2 * d64 wHalfAt)

/-- The fast path of `asinh_in` and `acosh_in`, with FMA (`arInZ`) or without (`nf`). -/
def arInZN (nf : Bool) (W : L64Words) (X c : Binary64) : Binary64 :=
  if nf then arnInZ W X c else arInZ W X c

/-- The fast path of `atanh_in`, with FMA (`atInZ`) or without (`nf`). -/
def atInZN (nf : Bool) (W : L64Words) (X c : Binary64) : Binary64 :=
  if nf then atnInZ W X c else atInZ W X c

/-- **The parts without FMA**, on real numbers: `rh + d` within `117·2^-69·L` of `L = y·Λ`,
`L + c` within `2^-68·ℓ` of `ℓ` and `m = RN(d + c)` give `rh + m` within `143·2^-69·ℓ` of `ℓ`. -/
private theorem arn_real {ℓ y Λ L rh d c m E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : 0 ≤ y)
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
/-- **The parts of `log X + c` without FMA**: for a normal `X > 0` and `c` with `log X + c` within
`2^-68·ℓ` of `ℓ ∈ [2^-28, 750]` and `|c| ≤ 2^-20·ℓ`, `rh + m` is within `143·2^-69·ℓ` of `ℓ`. -/
theorem arnInParts_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    Fin64 (arnInParts W X c).1 ∧ Fin64 (arnInParts W X c).2 ∧
      |val (arnInParts W X c).1 + val (arnInParts W X c).2 - ℓ| ≤ 143 / 2 ^ 69 * ℓ ∧
      |val (arnInParts W X c).2| ≤ 1 / 2 ^ 11 * ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKerD_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  have hΛ := Mathri.Real.log2_gt
  have hΛ0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  -- `y > 0`
  have hyl : 0 < y * Real.log 2 := by
    obtain ⟨l1, -⟩ := abs_le.1 hc2
    obtain ⟨-, c1⟩ := abs_le.1 hc1
    have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 < ℓ := by
      have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 = ℓ * (1 / 2 ^ 68 + 1 / 2 ^ 20) := by ring
      rw [this]; nlinarith only [hℓ0]
    linarith only [l1, c1, this]
  have hy0 : 0 < y := pos_of_mul_pos_left hyl hΛ0.le
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne'
    · exact h
  obtain ⟨frh, fd, hs, hd, -⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
  rw [abs_of_pos hyl] at hs
  rw [abs_of_pos hy0] at hd
  unfold arnInParts
  dsimp only
  set q := lnHeadD (l64dKer W X (d64 w1024)).1 (l64dKer W X (d64 w1024)).2 with hq
  -- `m = RN(d + c)`
  have bc : |val c| ≤ 1 := by
    have : ℓ / 2 ^ 20 ≤ 1 := by linarith only [hℓ1]
    linarith only [hc1, this]
  have bd : |val q.2| ≤ 1 := by
    have : 1 / 2 ^ 12 * y ≤ 1 := by
      have := (abs_le.1 hy1).2; linarith only [this]
    linarith only [hd, this]
  have fm : Fin64 (q.2 + c) := add_fin fd fc (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bd, bc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  obtain ⟨hS, bm⟩ := arn_real hΛ hy0.le rfl hℓ hs hd hc2 hc1 em hη
  exact ⟨frh, fm, hS, bm⟩

set_option maxRecDepth 8000 in
/-- **The fast path of `asinh_in` and `acosh_in` without FMA** is a strict truncation of `ℓ`, or
not finite. -/
theorem arnInZ_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (arnInZ W X c) ∨ TruncOK (arnInZ W X c) ℓ := by
  obtain ⟨f1, f2, e1, e2⟩ := arnInParts_spec hI fX hlo fc hℓ hℓ1 hc1 hc2
  obtain ⟨fE, vE⟩ := Mathri.Sinh.wE61_spec
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have ha : |ℓ| = ℓ := abs_of_pos hℓ0
  exact zStep_ok f1 f2 fE vE (by norm_num) (by norm_num) (K := 143 / 2 ^ 69) (by norm_num)
    (by norm_num) (by norm_num) (by rw [ha]; exact e1)
    (by rw [ha]; linarith only [e2, hℓ0]) (by rw [ha]; linarith only [hℓ])
    (by rw [ha]; linarith only [hℓ1])

set_option maxRecDepth 8000 in
/-- **The fast path of `atanh_in` without FMA** is a strict truncation of `ℓ/2`, or not finite
(`zHalf_ok`, `K0 = 143·2^-69`). -/
theorem atnInZ_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (atnInZ W X c) ∨ TruncOK (atnInZ W X c) (ℓ / 2) := by
  obtain ⟨f1, f2, e1, e2⟩ := arnInParts_spec hI fX hlo fc hℓ hℓ1 hc1 hc2
  obtain ⟨fE, vE⟩ := Mathri.Sinh.wE61_spec
  exact zHalf_ok f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hℓ hℓ1 e1 e2

/-- **The fast path of `asinh_in` and `acosh_in`, with FMA or without.** -/
theorem arInZN_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (arInZN nf W X c) ∨ TruncOK (arInZN nf W X c) ℓ := by
  cases nf
  · simp only [arInZN, Bool.false_eq_true, ↓reduceIte]
    exact arInZ_ok hI fX hlo fc hℓ hℓ1 hc1 hc2
  · simp only [arInZN, ↓reduceIte]
    exact arnInZ_ok hI fX hlo fc hℓ hℓ1 hc1 hc2

/-- **The fast path of `atanh_in`, with FMA or without.** -/
theorem atInZN_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68) :
    ¬ Fin64 (atInZN nf W X c) ∨ TruncOK (atInZN nf W X c) (ℓ / 2) := by
  cases nf
  · simp only [atInZN, Bool.false_eq_true, ↓reduceIte]
    exact atInZ_ok hI fX hlo fc hℓ hℓ1 hc1 hc2
  · simp only [atInZN, ↓reduceIte]
    exact atnInZ_ok hI fX hlo fc hℓ hℓ1 hc1 hc2

end Mathri.Asinh
