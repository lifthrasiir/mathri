/-
The arguments of the fast paths of the binary64 `asinh`, `acosh` and `atanh` without FMA: `X + T` for
`log(X + T)`, as `Mathri.Asinh.F64.CR.FastX` and the others make them with FMA. The reductions
`asinhT`, `acoshT` and `atanhT` on Dekker's products give `th + tl` within `2^-98`, `tl` at most `13/4`
half units of `th`. `X = th` does not wait for `tl`, whose second division ends some 30 cycles later.

A large argument takes the same operations, with `r = a`, and `±1` (from `2^50` on `0`) for the residue
that the correction of the root divides:

    q = N/(r + r),  th = b + s,  tl = (s - (th - b)) + q          b, s = r, a or a, r
-/
module

public import Mathri.Asinh.F64.AcoshRed
public import Mathri.Asinh.F64.AtanhRed
public import Mathri.Asinh.F64.CR.AcoshFastX
public import Mathri.Asinh.F64.Red
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.AtanhRedSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An argument `X + T` for `log Z`, within `2^-98`. -/
structure FsArgN (X T : Binary64) (Z : ℝ) : Prop where
  fX : Fin64 X
  fT : Fin64 T
  h0 : 1 / 2 ≤ val X
  h1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)
  hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X
  hZ : |val X + val T - Z| ≤ Z / 2 ^ 98

private theorem pow1020 {v : ℝ} (h : v ≤ 2 ^ 57) : v ≤ 2 ^ (1020 : ℤ) := by
  refine h.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem argN_mk {th tl : Binary64} {Z : ℝ} (fh : Fin64 th) (fl : Fin64 tl) (h1 : 1 ≤ val th)
    (h2 : val th ≤ 2 ^ 57) (hl : |val tl| ≤ 13 / 4 / 2 ^ 53 * val th) (hZ : |val th + val tl - Z| ≤ Z / 2 ^ 98) :
    FsArgN th tl Z := ⟨fh, fl, by linarith only [h1], .inl (pow1020 h2), hl, hZ⟩

/-- `b + s + N/(2r)`. -/
def fsEndN (b s r n : Binary64) : Binary64 × Binary64 :=
  (b + s, (s - ((b + s) - b)) + n / (r + r))

/-! ## `asinh` and `acosh` -/

/-- `(r, n)` with `√(1 + a²) ≈ r + n/(2r)`. -/
def asnRN (a : Binary64) : Binary64 × Binary64 :=
  let s := sumOne (a * a)
  let r := ExecFloat.Binary.sqrt s.1
  if a < d64 wP25 then (r, resN true r r s.1 + (s.2 + fmsN true a a (a * a)))
  else (a, if a < d64 wP50 then d64 wOne64 else d64 wZero64)

/-- `(X, T)` for `asinh a`. -/
def asnX (a : Binary64) : Binary64 × Binary64 := fsEndN (asnRN a).1 a (asnRN a).1 (asnRN a).2

/-- `(r, n)` with `√(x² - 1) ≈ r + n/(2r)`. -/
def acnRN (x : Binary64) : Binary64 × Binary64 :=
  let u := x - d64 wOne64
  let s := sumTwo (u * u) (u + u)
  let r := ExecFloat.Binary.sqrt s.1
  if x < d64 wP25 then (r, resN true r r s.1 + (s.2 + fmsN true u u (u * u)))
  else (x, if x < d64 wP50 then d64 wMOne64 else d64 wZero64)

/-- `(X, T)` for `acosh x`. -/
def acnX (x : Binary64) : Binary64 × Binary64 := fsEndN x (acnRN x).1 (acnRN x).1 (acnRN x).2

/-- `a + a + n/(2a)`: the first sum. -/
private theorem big_sum {a n : Binary64} (fa : Fin64 a) (h0 : 1 ≤ val a) (h1 : val a ≤ 2 ^ (1022 : ℤ))
    (fn : Fin64 n) (hn : |val n| ≤ 1) :
    Fin64 (a + a) ∧ val (a + a) = val a + val a ∧ Fin64 (n / (a + a)) ∧
      val (n / (a + a)) = Model.roundAt fmt (val n / (val a + val a)) ∧
      Fin64 ((a - ((a + a) - a)) + n / (a + a)) ∧ val ((a - ((a + a) - a)) + n / (a + a)) = val (n / (a + a)) := by
  have e2 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1022 : ℤ) * 2 := by
    rw [← zpow_add_one₀ (by norm_num)]; norm_num
  have fX : Fin64 (a + a) := add_fin fa fa (by
    rw [abs_of_pos (by linarith only [h0])]; linarith only [h1, e2])
  have vX : val (a + a) = val a + val a :=
    add_exact fX (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
  have ea : val (a + a) - val a = val a := by rw [vX]; ring
  have f1 : Fin64 (a + a - a) := sub_fin fX fa (by
    rw [ea, abs_of_pos (by linarith only [h0])]; linarith only [h1, e2, h0])
  have v1 : val (a + a - a) = val a := by rw [sub_exact f1 (by rw [ea]; exact onGrid_val fa), ea]
  have ez : val a - val (a + a - a) = 0 := by rw [v1, sub_self]
  have f2 : Fin64 (a - (a + a - a)) := sub_fin fa f1 (by rw [ez, abs_zero]; positivity)
  have v2 : val (a - (a + a - a)) = 0 := by rw [sub_exact f2 (by rw [ez]; exact onGrid_zero), ez]
  have hq : |val n / val (a + a)| ≤ 1 := by
    rw [vX, abs_div, abs_of_pos (by linarith only [h0] : 0 < val a + val a),
      div_le_iff₀ (by linarith only [h0])]
    linarith only [hn, h0]
  obtain ⟨fq, vq⟩ := div_ok fn fX (by rw [vX]; linarith only [h0]) (hq.trans (by norm_num))
  have ed : val (a - (a + a - a)) + val (n / (a + a)) = val (n / (a + a)) := by rw [v2, zero_add]
  have f3 : Fin64 ((a - ((a + a) - a)) + n / (a + a)) := add_fin f2 fq (by
    rw [ed, vq]
    exact (Mathri.F64.rn_abs _).trans (le_trans (by linarith only [hq])
      (show (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1023 : ℤ) from zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  exact ⟨fX, vX, fq, by rw [vq, vX], f3, by rw [add_exact f3 (by rw [ed]; exact onGrid_val fq), ed]⟩

/-- The value of `fsEndN` where the correction is small. -/
private theorem big_end {a n : Binary64} (fa : Fin64 a) (h0 : 2 ^ 25 ≤ val a) (h1 : val a ≤ 2 ^ (999 : ℤ))
    (fn : Fin64 n) (hn : |val n| ≤ 1) {Z : ℝ}
    (hZ : |val a + val a + Model.roundAt fmt (val n / (val a + val a)) - Z| ≤ Z / 2 ^ 98) :
    FsArgN (fsEndN a a a n).1 (fsEndN a a a n).2 Z := by
  obtain ⟨fX, vX, fq, vq, f3, v3⟩ := big_sum fa (by linarith only [h0])
    (h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) fn hn
  have e2 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (999 : ℤ) * 2 := by
    rw [← zpow_add_one₀ (by norm_num)]; norm_num
  have hq : |val n / (val a + val a)| ≤ 1 / 2 ^ 26 := by
    rw [abs_div, abs_of_pos (by linarith only [h0] : 0 < val a + val a),
      div_le_iff₀ (by linarith only [h0])]
    linarith only [hn, h0]
  have e3 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold fsEndN
  refine ⟨fX, f3, by rw [vX]; linarith only [h0], .inl (by rw [vX]; linarith only [h1, e2, e3]), ?_, by
    rw [v3, vX, vq]; exact hZ⟩
  rw [v3, vX, vq]
  have := rn_err (val n / (val a + val a))
  have h2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val n / (val a + val a))) (val n / (val a + val a))
  linarith only [this, h2, hq, h0]

/-- The same for `n = 0`. -/
private theorem huge_end {a : Binary64} (fa : Fin64 a) (h : ¬ a < d64 wP50) (h1 : val a ≤ 2 ^ (1022 : ℤ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq : |q * q - val a * val a| ≤ 1) :
    FsArgN (fsEndN a a a (d64 wZero64)).1 (fsEndN a a a (d64 wZero64)).2 (val a + q) := by
  obtain ⟨f50, v50⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
  push_cast at v50
  have h50 : 2 ^ 50 ≤ val a := by
    by_contra h2; push Not at h2; exact h ((lt_iff fa f50).2 (by rw [v50]; exact h2))
  obtain ⟨fz, vz⟩ := sp64_zero64
  have H := fsHuge_spec fa h h1 hq0 hq
  have hZ := H.hZ
  have h2 := H.h1
  rw [vz, add_zero] at hZ
  obtain ⟨fX, vX, fq, vq, f3, v3⟩ := big_sum fa (by linarith only [h50]) h1 fz (by rw [vz, abs_zero]; norm_num)
  rw [vz, zero_div, roundAt_of_onGrid onGrid_zero] at vq
  rw [vq] at v3
  unfold fsEndN
  refine ⟨fX, f3, by rw [vX]; linarith only [h50], .inr ⟨v3, ?_⟩, ?_, ?_⟩
  · exact h2.elim (fun h => h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (·.2)
  · rw [v3, vX, abs_zero]; linarith only [h50]
  · rw [v3, add_zero]
    have : 0 ≤ val a + q := by linarith only [hq0, h50]
    linarith only [hZ, this]

private theorem p25 : Fin64 (d64 wP25) ∧ val (d64 wP25) = 2 ^ 25 := by
  obtain ⟨f, v⟩ := of_decodes (w := wP25) (q := 2 ^ 25) (by decide +kernel)
  push_cast at v; exact ⟨f, v⟩

private theorem p50 : Fin64 (d64 wP50) ∧ val (d64 wP50) = 2 ^ 50 := by
  obtain ⟨f, v⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
  push_cast at v; exact ⟨f, v⟩

private theorem pow999 : (2 : ℝ) ^ 50 ≤ 2 ^ (999 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem half_inv {A : ℝ} : 1 / (A + A) = 1 / 2 / A := by rw [← two_mul, div_div]

/-- **The argument of `asinh`** without FMA. -/
theorem asnX_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 2 ^ (1022 : ℤ)) :
    FsArgN (asnX a).1 (asnX a).2 (val a + √(1 + val a * val a)) := by
  unfold asnX asnRN
  by_cases h : a < d64 wP25
  · simp only [h, ↓reduceIte]
    have h25 := (lt_iff fa p25.1).1 h
    rw [p25.2] at h25
    obtain ⟨fh, fl, t1, t2, t3, t4⟩ := asinhT_spec true fa h0 h25.le
    rw [sq] at t4
    exact argN_mk fh fl t1 (t2.trans (by norm_num)) (asinhT_tl true fa h0 h25.le) t4
  · have h25 : 2 ^ 25 ≤ val a := by
      by_contra hc; push Not at hc; exact h ((lt_iff fa p25.1).2 (by rw [p25.2]; exact hc))
    by_cases h50 : a < d64 wP50
    · simp only [h, h50, ↓reduceIte]
      have h2 := (lt_iff fa p50.1).1 h50
      rw [p50.2] at h2
      refine big_end fa h25 (h2.le.trans pow999) wOne64_spec.1 (by rw [wOne64_spec.2, abs_one]) ?_
      rw [wOne64_spec.2, half_inv]
      have k := fs_big_as h25 (rn_err (1 / 2 / val a))
      have : 0 ≤ val a + √(1 + val a * val a) := by linarith only [h25, Real.sqrt_nonneg (1 + val a * val a)]
      linarith only [k, this]
    · simp only [h, h50, ↓reduceIte]
      refine huge_end fa h50 h1 (Real.sqrt_nonneg _) (le_of_eq ?_)
      rw [Real.mul_self_sqrt (by linarith only [mul_self_nonneg (val a)]),
        show 1 + val a * val a - val a * val a = 1 by ring, abs_one]

/-- **The argument of `acosh`** without FMA. -/
theorem acnX_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x) (h1 : val x ≤ 2 ^ (1022 : ℤ)) :
    FsArgN (acnX x).1 (acnX x).2 (val x + √(val x * val x - 1)) := by
  unfold acnX acnRN
  by_cases h : x < d64 wP25
  · simp only [h, ↓reduceIte]
    have h25 := (lt_iff fx p25.1).1 h
    rw [p25.2] at h25
    obtain ⟨fh, fl, t1, t3, t4⟩ := acoshT_spec true fx h0 h25.le
    rw [sq] at t4
    have hs : √(val x * val x - 1) ≤ val x := by
      rw [Real.sqrt_le_left (by linarith only [h0])]; linarith only [sq (val x)]
    have h57 : val (acoshT true x).1 ≤ 2 ^ 57 := by
      linarith only [hs, h25, (abs_le.1 t4).2, (abs_le.1 t3).1, t1]
    exact argN_mk fh fl t1 h57 (acoshT_tl true fx h0 h25.le) t4
  · have h25 : 2 ^ 25 ≤ val x := by
      by_contra hc; push Not at hc; exact h ((lt_iff fx p25.1).2 (by rw [p25.2]; exact hc))
    by_cases h50 : x < d64 wP50
    · simp only [h, h50, ↓reduceIte]
      have h2 := (lt_iff fx p50.1).1 h50
      rw [p50.2] at h2
      obtain ⟨fm, vm⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
      push_cast at vm
      refine big_end fx h25 (h2.le.trans pow999) fm (by rw [show val (d64 wMOne64) = -1 from vm]; norm_num) ?_
      rw [show val (d64 wMOne64) = -1 from vm, neg_div, half_inv, Model.roundAt_neg]
      have k := fs_big_ac h25 (rn_err (1 / 2 / val x))
      have : 0 ≤ val x + √(val x * val x - 1) := by linarith only [h25, Real.sqrt_nonneg (val x * val x - 1)]
      refine le_trans (le_of_eq ?_) (k.trans (by linarith only [this]))
      rfl
    · simp only [h, h50, ↓reduceIte]
      refine huge_end fx h50 h1 (Real.sqrt_nonneg _) (le_of_eq ?_)
      rw [Real.mul_self_sqrt (by
          have := mul_le_mul h0 h0 (by norm_num) (by linarith only [h0]); linarith only [this]),
        show val x * val x - 1 - val x * val x = -1 by ring, abs_neg, abs_one]

/-! ## `atanh` -/

/-- `(X, T)` for `2·atanh a`. -/
def atnX (a : Binary64) : Binary64 × Binary64 := atanhT true a

/-- **The argument of `atanh`** without FMA. -/
theorem atnX_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 1 / 2 ^ 53) :
    FsArgN (atnX a).1 (atnX a).2 ((1 + val a) / (1 - val a)) := by
  obtain ⟨fh, fl, t1, t2, t3, t4⟩ := atanhT_spec true fa h0 h1
  exact argN_mk fh fl t1 t2 (atanhT_tl true fa h0 h1) t4

end Mathri.Asinh
