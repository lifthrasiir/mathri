/-
`(1 + d)² + b² - 1 = 2d + d² + b²` in binary64, near the unit circle (`nearF`, for `|d| ≤ 1` and
`|b| ≤ 3/2`), within `9/4·2^-53` of itself and an absolute `10·2^-1075` (`nearF_spec`), whatever
cancels. The squares are exact as the sums of two values each (Dekker), and

- for `|d| < 2^-120` the sum `2d + b²` of three values is either `0` or at least `2^10 d²`, on the
  grid of its terms, so `d²` can be added to its rounded value;
- otherwise the exact value is `0` or at least `2^-235` of the terms, and five passes of 2Sum give
  it (`sum5F 5`); two do where the result is not below `2^-60`.

It is `0` for `|d| ≥ 2^-120` only at `d = -1`, `|b| = 1`: the unit circle has no other points with
binary64 coordinates off the axes (`circle`).
-/
module

public import Mathri.Complex.Log.F64.Sum5
public import Mathri.F64.TwoProd
import Mathri.Complex.Log.F64.Gap
import Mathri.F64.TwoProdTiny
import Mathri.F64.Split
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64
open Mathri.NoFma (IsMul)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The words of `2^-120` and `2^-60`. -/
def wTau : ℕ := 0x3870000000000000
def wQuick : ℕ := 0x3c30000000000000

/-- `|a|` for a finite `a`. -/
def absF (a : Binary64) : Binary64 := if decide (a < d64 0) = true then -a else a

def absE {Γ : List Ty} (a : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (.var a) (.f64 0)) (.neg64 (.var a)) (.var a)

/-- `2d + d² + b²`. -/
def nearF (d b : Binary64) : Binary64 :=
  let D := d + d
  let p2 := b * b
  let e2 := dkP b b p2
  let p1 := d * d
  if decide (absF d < d64 wTau) = true then sum3F D p2 e2 + p1
  else
    let e1 := dkP d d p1
    let r := sum5F 2 D p2 p1 e2 e1
    if decide (absF r < d64 wQuick) = true then sum5F 5 D p2 p1 e2 e1 else r

/-- A call of Dekker's product. -/
def dkCall {Γ : List Ty} (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "p"]) "clog_dk" .hot (dkPCall (v# 2) (v# 1) (v# 0))
    (.tcons a (.tcons b (.tcons p .tnil)))

theorem dkCall_eval {Γ : List Ty} (a b p : Exp Γ .f64) (pool : ℕ → Binary32) (ρ : Env Γ) :
    (dkCall a b p).evalP pool ρ = dkP (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) :=
  dkPCall_eval _ _ _ _ _

/-- `nearF` on the parameters `d`, `b`. -/
def nearIR : Exp [.f64, .f64] .f64 :=
  .let_ "D" (.add64 (v# 1) (v# 1)) <|
  .let_ "p2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "e2" (dkCall (v# 2) (v# 2) (v# 0)) <|
  .let_ "p1" (.mul64 (v# 4) (v# 4)) <|
  -- `[p1, e2, p2, D, b, d]`
  .note (.rem "b^2 = p2 + e2 exactly; for tiny d, add d^2 to the rounded sum of D = 2d, p2 and e2") <|
  .ite (.lt64 (absE (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 wTau))
    (.add64 (sum3E (v# 3) (v# 2) (v# 1)) (v# 0)) <|
  .note (.rem "else d^2 is exact too, p1 + e1, and the five values are added by passes of 2Sum") <|
  .let_ "e1" (dkCall (v# 5) (v# 5) (v# 0)) <|
  .let_ "r" (sum5E 2 (v# 4) (v# 3) (v# 1) (v# 2) (v# 0)) <|
  .note (.rem "two passes are enough unless the result is below 2^-60: then five") <|
  .ite (.lt64 (absE .zero) (.f64 wQuick)) (sum5E 5 (v# 5) (v# 4) (v# 2) (v# 3) (v# 1)) (v# 0)

/-- A call of `nearIR`. -/
def nearE {Γ : List Ty} (d b : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["d", "b"]) "clog_near" .hot nearIR (.tcons d (.tcons b .tnil))

/-! ## The parts -/

theorem absF_spec {a : Binary64} (fa : Fin64 a) : Fin64 (absF a) ∧ val (absF a) = |val a| := by
  have z : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold absF
  by_cases h : a < d64 0
  · rw [ite_eq_left (decide_eq_true h)]
    have := (lt_iff fa z.1).1 h
    rw [z.2] at this
    exact ⟨neg_fin fa, by rw [val_neg fa, abs_of_neg this]⟩
  · rw [ite_eq_right (by simpa using h)]
    have := mt (lt_iff fa z.1).2 h
    rw [z.2] at this
    exact ⟨fa, by rw [abs_of_nonneg (not_lt.1 this)]⟩

/-- The square as two values. -/
private theorem dk_sq {b : Binary64} (fb : Fin64 b) (hb : |val b| ≤ 3 / 2) :
    Fin64 (b * b) ∧ Fin64 (dkP b b (b * b)) ∧ val (b * b) = Model.roundAt fmt (val b ^ 2) ∧
      ∃ δ : ℝ, val (b * b) + val (dkP b b (b * b)) = val b ^ 2 + δ ∧ |δ| ≤ 8 * halfSub ∧
        (2 ^ (-484 : ℤ) ≤ |val b| → δ = 0) := by
  have h500 : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  by_cases h : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|
  · have hbb : |val b * val b| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_mul]
      have := mul_le_mul hb hb (abs_nonneg _) (by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨f1, f2, v⟩ := dkP_spec fb fb h (by linarith only [hb, h500]) h
      (by linarith only [hb, h500]) hbb
    exact ⟨f1, f2, by rw [mul_val f1, pow_two], 0, by rw [v]; ring,
      by rw [abs_zero]; exact mul_nonneg (by norm_num) halfSub_facts.1.le, fun _ => rfl⟩
  · obtain ⟨f1, f2, v⟩ := dkP_tiny fb fb (not_le.1 h).le (by linarith only [hb])
    exact ⟨f1, f2, by rw [mul_val f1, pow_two], _, by ring, v, fun h' => absurd h' h⟩

private theorem dbl {d : Binary64} (fd : Fin64 d) (h : |val d| ≤ 1) :
    Fin64 (d + d) ∧ val (d + d) = 2 * val d := by
  have g : OnGrid (val d + val d) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fd
    refine ⟨m, e + 1, ?_, hm, by omega⟩
    rw [hv, zpow_add₀ (by norm_num)]; ring
  have hs := abs_add_le (val d) (val d)
  have big : (2 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f, v, -⟩ := op_add fd fd (by linarith only [hs, h, big])
  exact ⟨f, by rw [v, roundAt_of_onGrid g]; ring⟩

/-! ## The error -/

set_option maxRecDepth 100000 in
/-- At `d = -1`, `|b| = 1`. -/
private theorem near_axis {d b : Binary64} (hd : val d = -1)
    (hb : |val b| = 1) : Fin64 (nearF d b) ∧ val (nearF d b) = 0 := by
  have w1 : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have w2 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have inj : ∀ {x y : Binary64}, val x = val y → val y ≠ 0 → x = y := by
    intro x y hv h0
    have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
      (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits y]
    show ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
    rw [this]; rfl
  have ed : d = d64 0xbff0000000000000 := inj (by rw [hd, w1.2]) (by rw [w1.2]; norm_num)
  have key : ∀ x : Binary64, x = d64 0 → Fin64 x ∧ val x = 0 := by
    rintro x rfl
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hb with h | h
  · have eb : b = d64 0x3ff0000000000000 := inj (by rw [h, w2.2]) (by rw [w2.2]; norm_num)
    rw [ed, eb]; exact key _ (by decide +kernel)
  · have eb : b = d64 0xbff0000000000000 := inj (by rw [h, w1.2]) (by rw [w1.2]; norm_num)
    rw [ed, eb]; exact key _ (by decide +kernel)

/-- **`2d + d² + b²`**, relatively accurate. -/
theorem nearF_spec {d b : Binary64} (fd : Fin64 d) (fb : Fin64 b) (hd : |val d| ≤ 1)
    (hb : |val b| ≤ 3 / 2) :
    Fin64 (nearF d b) ∧
      |val (nearF d b) - (2 * val d + val d ^ 2 + val b ^ 2)| ≤
        9 / 4 * (1 / 2 ^ 53) * |2 * val d + val d ^ 2 + val b ^ 2| + 10 * halfSub := by
  obtain ⟨fD, vD⟩ := dbl fd hd
  obtain ⟨fp2, fe2, vp2, δ, h2, hδ, -⟩ := dk_sq fb hb
  obtain ⟨fp1, fe1, vp1, δ1, h1, -, hδ1⟩ := dk_sq fd (by linarith only [hd])
  have wt : Fin64 (d64 wTau) ∧ val (d64 wTau) = 2 ^ (-120 : ℤ) := by
    have := of_decodes (w := wTau) (q := 1 / 2 ^ 120) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have wq : Fin64 (d64 wQuick) ∧ val (d64 wQuick) = 1 / 2 ^ 60 := by
    have := of_decodes (w := wQuick) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fa, va⟩ := absF_spec fd
  have hη : 0 ≤ halfSub := halfSub_facts.1.le
  have hη2 : halfSub ≤ 1 / 2 ^ 400 := halfSub_facts.2.1.trans (by norm_num)
  have hb2 : val b ^ 2 ≤ 9 / 4 := by
    rw [← sq_abs]; nlinarith only [hb, abs_nonneg (val b)]
  have hd2 : val d ^ 2 ≤ |val d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg _) hd
  have hb0 := sq_nonneg (val b)
  have hd0 := sq_nonneg (val d)
  have hda := abs_nonneg (val d)
  -- the roundings of the squares
  have r1 : |val (d * d) - val d ^ 2| ≤ 1 / 2 ^ 53 * val d ^ 2 + halfSub := by
    have := rn_err (val d ^ 2)
    rwa [← vp1, abs_of_nonneg hd0] at this
  have r2 : |val (b * b) - val b ^ 2| ≤ 1 / 2 ^ 53 * val b ^ 2 + halfSub := by
    have := rn_err (val b ^ 2)
    rwa [← vp2, abs_of_nonneg hb0] at this
  have bp1 : |val (d * d)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (d * d)) (val d ^ 2)
    rw [abs_of_nonneg hd0] at this
    linarith only [this, r1, hd2, hd, hη2]
  have bp2 : |val (b * b)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (b * b)) (val b ^ 2)
    rw [abs_of_nonneg hb0] at this
    linarith only [this, r2, hb2, hη2]
  have be2 : |val (dkP b b (b * b))| ≤ 8 := by
    have := abs_sub (val b ^ 2 + δ) (val (b * b))
    rw [show val b ^ 2 + δ - val (b * b) = val (dkP b b (b * b)) by linarith only [h2]] at this
    have a := abs_add_le (val b ^ 2) δ
    rw [abs_of_nonneg hb0] at a
    linarith only [this, a, bp2, hb2, hδ, hη2]
  have bD : |val (d + d)| ≤ 2 := by rw [vD, abs_mul, abs_two]; linarith only [hd]
  by_cases hs : absF d < d64 wTau
  · -- a small `d`
    have hs' := (lt_iff fa wt.1).1 hs
    rw [va, wt.2] at hs'
    have e : nearF d b = sum3F (d + d) (b * b) (dkP b b (b * b)) + d * d :=
      ite_eq_left (decide_eq_true hs)
    have big : (8 : ℝ) ≤ 2 ^ 898 := by norm_num
    have big' : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
    obtain ⟨f3, h3⟩ := sum3F_near fD fp2 fe2 (by linarith only [bD, big])
      (by linarith only [bp2, big]) (by linarith only [be2, big])
    rw [vD, show 2 * val d + val (b * b) + val (dkP b b (b * b)) =
      (2 * val d + val b ^ 2) + δ by linarith only [h2]] at h3
    have b3 : |val (sum3F (d + d) (b * b) (dkP b b (b * b)))| ≤ 50 := by
      have a := abs_sub_abs_le_abs_sub (val (sum3F (d + d) (b * b) (dkP b b (b * b))))
        ((2 * val d + val b ^ 2) + δ)
      have c := abs_add_le (2 * val d + val b ^ 2) δ
      have c' := abs_add_le (2 * val d) (val b ^ 2)
      rw [abs_mul, abs_two, abs_of_nonneg hb0] at c'
      linarith only [a, c, c', h3, hd, hb2, hδ, hη2]
    have a4 := abs_add_le (val (sum3F (d + d) (b * b) (dkP b b (b * b)))) (val (d * d))
    obtain ⟨f4, v4, -⟩ := op_add f3 fp1 (by linarith only [a4, b3, bp1, big'])
    have r4 := add_rel (onGrid_val f3) (onGrid_val fp1)
    rw [← v4] at r4
    rw [e]
    refine ⟨f4, ?_⟩
    have := small_real hd0 hη hδ
      (small_gap (onGrid_val fd) (onGrid_val fb) hs') h3 r1 r4
    rwa [show 2 * val d + val b ^ 2 + val d ^ 2 = 2 * val d + val d ^ 2 + val b ^ 2 by ring] at this
  · -- the passes
    have hs' := mt (lt_iff fa wt.1).2 hs
    rw [va, wt.2] at hs'
    have hs' := not_lt.1 hs'
    have d0 : val d ≠ 0 := by
      intro h; rw [h, abs_zero] at hs'; exact absurd hs' (not_le.2 (by positivity))
    have hδ1 := hδ1 ((zle (by norm_num)).trans hs')
    rw [hδ1, add_zero] at h1
    rcases large_gap (onGrid_val fd) (onGrid_val fb) hs' hd with h0 | hgap
    · obtain ⟨x1, x2⟩ := circle (onGrid_val fd) (onGrid_val fb) d0 hd h0
      obtain ⟨f, v⟩ := near_axis x1 x2
      exact ⟨f, by rw [v, h0]; norm_num; exact hη⟩
    have hS := terms_le hd hb0 hs' hη2 r1 r2 h2 hδ
    rw [← vD] at hS
    set T := 2 * val d + val d ^ 2 + val b ^ 2 with hT
    have hsum : val (d + d) + val (b * b) + val (d * d) + val (dkP b b (b * b)) +
        val (dkP d d (d * d)) = T + δ := by rw [vD, hT]; linarith only [h1, h2]
    have hS2 : 8 * (|val d| + val b ^ 2) ≤ 26 := by linarith only [hd, hb2]
    have hTδ := abs_add_le T δ
    have hTb : |T| ≤ 6 := by
      have a := abs_add_le (2 * val d + val d ^ 2) (val b ^ 2)
      have a' := abs_add_le (2 * val d) (val d ^ 2)
      rw [abs_mul, abs_two, abs_of_nonneg hd0] at a'
      rw [abs_of_nonneg hb0] at a
      linarith only [a, a', hd, hd2, hb2, hT]
    have be1 : |val (dkP d d (d * d))| ≤ 8 := by
      have := abs_sub (val d ^ 2) (val (d * d))
      rw [show val d ^ 2 - val (d * d) = val (dkP d d (d * d)) by linarith only [h1],
        abs_of_nonneg hd0] at this
      linarith only [this, bp1, hd2, hd]
    have big : (26 : ℝ) ≤ 2 ^ 19 := by norm_num
    have hT0 := abs_nonneg T
    -- a result with an error `c` beyond the relative one
    have fin : ∀ (r : Binary64) (c : ℝ), |val r - (T + δ)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T + δ| + c →
        c ≤ 1 / 2 ^ 58 * |T| → |val r - T| ≤ 9 / 4 * (1 / 2 ^ 53) * |T| + 10 * halfSub := by
      intro r c h hc
      have a := abs_add_le (val r - (T + δ)) δ
      rw [show val r - (T + δ) + δ = val r - T by ring] at a
      linarith only [a, h, hc, hTδ, hδ, hη, hT0]
    obtain ⟨g2, k2⟩ := sum5F_near 2 fD fp2 fp1 fe2 fe1 hS (hS2.trans big)
      (by linarith only [be1, big]) hsum (by linarith only [hTδ, hTb, hδ, hη2, big])
    obtain ⟨g5, k5⟩ := sum5F_near 5 fD fp2 fp1 fe2 fe1 hS (hS2.trans big)
      (by linarith only [be1, big]) hsum (by linarith only [hTδ, hTb, hδ, hη2, big])
    set r := sum5F 2 (d + d) (b * b) (d * d) (dkP b b (b * b)) (dkP d d (d * d)) with hr
    have e : nearF d b = if decide (absF r < d64 wQuick) = true then
        sum5F 5 (d + d) (b * b) (d * d) (dkP b b (b * b)) (dkP d d (d * d)) else r :=
      ite_eq_right (by simpa using hs)
    rw [e]
    obtain ⟨fr, vr⟩ := absF_spec g2
    by_cases hq : absF r < d64 wQuick
    · rw [ite_eq_left (decide_eq_true hq)]
      refine ⟨g5, fin _ _ k5 ?_⟩
      have : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 49) ^ 5 = 1 / 2 ^ 293 := by norm_num
      rw [this]
      linarith only [hgap, hT0]
    · rw [ite_eq_right (by simpa using hq)]
      have hq' := mt (lt_iff fr wq.1).2 hq
      rw [vr, wq.2] at hq'
      have hq' := not_lt.1 hq'
      refine ⟨g2, fin _ _ k2 ?_⟩
      have e2 : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 49) ^ 2 = 1 / 2 ^ 146 := by norm_num
      rw [e2] at k2 ⊢
      have a := abs_sub_abs_le_abs_sub (val r) (T + δ)
      linarith only [a, k2, hq', hTδ, hδ, hη2, hS2, hT0]

end Mathri.Complex.Log
