/-
The Taylor branch of the binary64 `atan` fast-path core as a binary64 program
(`Mathri.Atan.a64K2T`): every operation finite and within `u·|exact| + η`; the polynomial within
`2^-54 + 2^-66` of `-1/3 + s/5 - s²/7 + s³/9` (the last rounding of `P`, below `1/2`, within
`2^-55`); then the bound of `k2T_A` or, for `qh ≥ 23/6400`, of `k2T_B` with each rounding within
half the spacing of its binade (`rn_below`) (`a64K2T_spec`).
-/
import Mathri.Atan.F64.CR.FastKerTA
import Mathri.Atan.F64.CR.FastInst

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- One rounded subtraction: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem a64_rn_sub {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η ∧
      |val (a - b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a - b) := sub_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η := by
    rw [sub_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a - val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a - val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- `rn_below` with the bound as a fraction. -/
theorem rn_below' {v : ℝ} (k : ℕ) (hk : k ≤ 1000) (hk1 : 1 ≤ k) (h : |v| < 1 / 2 ^ (k - 1)) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ (k + 53) := by
  have hk' : (k : ℤ) ≤ 1000 := by exact_mod_cast hk
  have := rn_below v (-(k : ℤ)) (by linarith only [hk']) (by
    rw [show -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← one_div]
    exact h)
  rwa [show -(k : ℤ) - 53 = -((k + 53 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← one_div] at this

/-- The binade bounds of the second range. -/
theorem k2T_sz1 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 129 / 32768) : |x * x| < 1 / 2 ^ (16 - 1) := by
  rw [abs_of_nonneg (mul_self_nonneg x)]
  have := mul_le_mul h1 h1 h0 (by norm_num); norm_num at this ⊢; linarith only [this]

theorem k2T_sz2 {x S P : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 129 / 32768) (eS : |S - x * x| ≤ 1 / 2 ^ 69)
    (hP : |P| ≤ 33334 / 100000) : |S * P| < 1 / 2 ^ (18 - 1) ∧ |S| ≤ 1 / 64000 := by
  have hxx : x * x ≤ 129 / 32768 * (129 / 32768) := mul_le_mul h1 h1 h0 (by norm_num)
  have hS : |S| ≤ 1 / 64000 := by
    have := abs_le_of_sub eS; rw [abs_of_nonneg (mul_self_nonneg x)] at this
    linarith only [this, hxx]
  refine ⟨lt_of_le_of_lt (pm hS hP) (by norm_num), hS⟩

theorem k2T_sz3 {x S P m : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 129 / 32768) (hS : |S| ≤ 1 / 64000)
    (hP : |P| ≤ 33334 / 100000) (em : |m - S * P| ≤ 1 / 2 ^ 71) :
    |x * m| < 1 / 2 ^ (26 - 1) ∧ |x * m| ≤ 1 / 2 ^ 25 - 1 / 2 ^ 40 := by
  have hm : |m| ≤ 1 / 64000 * (33334 / 100000) + 1 / 2 ^ 71 := by
    have := abs_le_of_sub em; linarith only [this, pm hS hP]
  have := pm (show |x| ≤ 129 / 32768 by rw [abs_of_nonneg h0]; exact h1) hm
  constructor <;> norm_num at this ⊢ <;> linarith only [this]

theorem k2T_sz4 {x l S y z m : ℝ} (h1 : x ≤ 129 / 32768) (hl : |l| ≤ x / 2 ^ 50)
    (hS : |S| ≤ 1 / 64000) (hxm : |x * m| ≤ 1 / 2 ^ 25 - 1 / 2 ^ 40)
    (ey : |y - x * m| ≤ 1 / 2 ^ 79) (ez : |z - S * l| ≤ u * |S * l| + η) :
    |y - z| < 1 / 2 ^ (26 - 1) ∧ |y - z| ≤ 1 / 2 ^ 25 - 1 / 2 ^ 41 := by
  replace ez := weaken_η ez
  have hSl := pm hS hl
  have h2 := abs_le_of_sub ez
  have h3 := abs_le_of_sub ey
  have h4 := abs_sub y z
  constructor <;> norm_num at * <;> linarith

theorem k2T_sz5 {x l w y z : ℝ} (h1 : x ≤ 129 / 32768) (hl : |l| ≤ x / 2 ^ 50)
    (hyz : |y - z| ≤ 1 / 2 ^ 25 - 1 / 2 ^ 41) (ew : |w - (y - z)| ≤ 1 / 2 ^ 79) :
    |l + w| < 1 / 2 ^ (26 - 1) := by
  have h2 := abs_le_of_sub ew
  have h4 := abs_add_le l w
  norm_num at *; linarith

/-- The Taylor branch on the values of its steps. -/
theorem a64K2T_core {qh ql S b9 a7 b7 a5 b5 P m y z w L C3 C5 C7 C9 : Binary64}
    (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 129 / 32768) (hl : |val ql| ≤ val qh / 2 ^ 50)
    (r3 : |val C3 - -1 / 3| ≤ 1 / 2 ^ 55) (r5 : |val C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (r7 : |val C7 - -1 / 7| ≤ 1 / 2 ^ 55) (r9 : |val C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (eS : |val S - val qh * val qh| ≤ u * |val qh * val qh| + η)
    (hSv : val S = Model.roundAt fmt (val qh * val qh))
    (eb9 : |val b9 - val S * val C9| ≤ u * |val S * val C9| + η)
    (ea7 : |val a7 - (val C7 + val b9)| ≤ u * |val C7 + val b9| + η)
    (eb7 : |val b7 - val S * val a7| ≤ u * |val S * val a7| + η)
    (ea5 : |val a5 - (val C5 + val b7)| ≤ u * |val C5 + val b7| + η)
    (eb5 : |val b5 - val S * val a5| ≤ u * |val S * val a5| + η)
    (hPv : val P = Model.roundAt fmt (val C3 + val b5))
    (em : |val m - val S * val P| ≤ u * |val S * val P| + η)
    (hmv : val m = Model.roundAt fmt (val S * val P))
    (ey : |val y - val qh * val m| ≤ u * |val qh * val m| + η)
    (hyv : val y = Model.roundAt fmt (val qh * val m))
    (ez : |val z - val S * val ql| ≤ u * |val S * val ql| + η)
    (ew : |val w - (val y - val z)| ≤ u * |val y - val z| + η)
    (hwv : val w = Model.roundAt fmt (val y - val z))
    (eL : |val L - (val ql + val w)| ≤ u * |val ql + val w| + η)
    (hLv : val L = Model.roundAt fmt (val ql + val w)) :
    |val L| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val qh + val L - Real.arctan (val qh + val ql)| ≤ Real.arctan (val qh + val ql) / 2 ^ 68 := by
  have hxp : 0 < val qh := lt_of_lt_of_le (by norm_num) h0
  -- the polynomial
  set x := val qh with hxd
  have hs0 : 0 ≤ x * x := mul_self_nonneg x
  have hs1 : x * x ≤ 1 / 64000 := by
    have := mul_le_mul h1 h1 hxp.le (by norm_num); linarith only [this]
  have hSs : |val S - x * x| ≤ 1 / 2 ^ 68 := by
    have := weaken_η eS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have hs128 : |x * x| ≤ 1 / 128 := by rw [abs_of_nonneg hs0]; linarith only [hs1]
  obtain ⟨p7, q7⟩ := a64_hstep (hSs.trans (by norm_num)) hs128
    (r9.trans (by norm_num)) (by norm_num) r7 (by norm_num) eb9 ea7
  obtain ⟨p5, -⟩ := a64_hstep (hSs.trans (by norm_num)) hs128 p7 q7 r5 (by norm_num) eb7 ea5
  have hα5 : |1 / 5 + x * x * (-1 / 7 + x * x * (1 / 9))| ≤ 21 / 100 := by
    have := pm hs128 q7
    have h2 := abs_add_le (1 / 5 : ℝ) (x * x * (-1 / 7 + x * x * (1 / 9)))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at h2
    linarith only [this, h2]
  obtain ⟨pP, hPl⟩ := a64_P9a hs0 hs1 hSs p5 hα5 eb5 r3
  have hPr : |val P - (val (C3) + val b5)| ≤ 1 / 2 ^ 55 := by
    have := rn_below' 2 (by norm_num) (by norm_num) (show |val (C3) + val b5| < 1 / 2 ^ (2 - 1) by
      norm_num; linarith only [hPl])
    rw [← hPv] at this; simpa using this
  have eP : |val P - a64P9 (x * x)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 66 := by
    unfold a64P9
    have := abs_sub_le (val P) (val (C3) + val b5)
      (-1 / 3 + x * x * (1 / 5 + x * x * (-1 / 7 + x * x * (1 / 9))))
    linarith only [this, hPr, pP]
  have hP : |val P| ≤ 33334 / 100000 := by
    have := abs_le_of_sub eP
    have h2 := pm (show |x * x| ≤ 1 / 64000 by rw [abs_of_nonneg hs0]; exact hs1)
      (show |1 / 5 + x * x * (-1 / 7 + x * x * (1 / 9))| ≤ 21 / 100 from hα5)
    have h3 := abs_add_le (-1 / 3 : ℝ) (x * x * (1 / 5 + x * x * (-1 / 7 + x * x * (1 / 9))))
    have h4 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    unfold a64P9 at this
    linarith only [this, h2, h3, h4]
  have hlb := a64_atan_lb2 hxp h1 hl
  rcases le_or_gt x (23 / 6400) with hA | hB
  · obtain ⟨hE, hL⟩ := k2T_A h0 hA hl eS eP hP em ey ez ew eL
    exact ⟨by linarith only [hL, hlb, hxp], hE⟩
  · have eSb : |val S - x * x| ≤ 1 / 2 ^ 69 := by
      have := rn_below' 16 (by norm_num) (by norm_num) (k2T_sz1 hxp.le h1)
      rw [← hSv] at this; simpa using this
    obtain ⟨b2, hS⟩ := k2T_sz2 hxp.le h1 eSb hP
    have emb : |val m - val S * val P| ≤ 1 / 2 ^ 71 := by
      have := rn_below' 18 (by norm_num) (by norm_num) b2
      rw [← hmv] at this; simpa using this
    obtain ⟨b3, b3'⟩ := k2T_sz3 hxp.le h1 hS hP emb
    have eyb : |val y - x * val m| ≤ 1 / 2 ^ 79 := by
      have := rn_below' 26 (by norm_num) (by norm_num) b3
      rw [← hyv] at this; simpa using this
    obtain ⟨b4, b4'⟩ := k2T_sz4 h1 hl hS b3' eyb ez
    have ewb : |val w - (val y - val z)| ≤ 1 / 2 ^ 79 := by
      have := rn_below' 26 (by norm_num) (by norm_num) b4
      rw [← hwv] at this; simpa using this
    have b5' := k2T_sz5 h1 hl b4' ewb
    have eLb : |val L - (val ql + val w)| ≤ 1 / 2 ^ 79 := by
      have := rn_below' 26 (by norm_num) (by norm_num) b5'
      rw [← hLv] at this; simpa using this
    have hL := k2T_BL hB.le h1 hl eSb hP emb eyb ez ewb eLb
    exact ⟨by linarith only [hL, hlb, hxp], k2T_B hB.le h1 hl eSb eP hP emb eyb ez ewb eLb⟩


/-- **The Taylor branch**, `qh ≤ 129/32768`. -/
theorem a64K2T_spec {W : A64CRWords} (hI : A64CRInst W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 129 / 32768)
    (hl : |val ql| ≤ val qh / 2 ^ 50) :
    Fin64 (a64K2T W qh ql).1 ∧ Fin64 (a64K2T W qh ql).2 ∧
      0 ≤ val (a64K2T W qh ql).1 ∧ val (a64K2T W qh ql).1 ≤ 4 / 5 ∧
      |val (a64K2T W qh ql).2| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val (a64K2T W qh ql).1 + val (a64K2T W qh ql).2 - Real.arctan (val qh + val ql)| ≤
        Real.arctan (val qh + val ql) / 2 ^ 68 := by
  dsimp only [a64K2T]
  obtain ⟨f3, r3⟩ := hI.c3
  obtain ⟨f5, r5⟩ := hI.c5
  obtain ⟨f7, r7⟩ := hI.c7
  obtain ⟨f9, r9⟩ := hI.c9
  have k1 : ∀ {v c : ℝ}, |v - c| ≤ 1 / 2 ^ 55 → |c| ≤ 1 / 3 → |v| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have a3 := k1 r3 (by norm_num)
  have a5 := k1 r5 (by norm_num)
  have a7 := k1 r7 (by norm_num)
  have a9 := k1 r9 (by norm_num)
  have hxp : 0 < val qh := lt_of_lt_of_le (by norm_num) h0
  have hQa : |val qh| ≤ 1 := by rw [abs_of_pos hxp]; linarith only [h1]
  have hla : |val ql| ≤ 1 := hl.trans (by linarith only [h1])
  obtain ⟨gS, eS, aS⟩ := rn_mul fqh fqh hQa hQa (by norm_num)
  obtain ⟨gb9, eb9, ab9⟩ := rn_mul gS f9 aS a9 (by norm_num)
  obtain ⟨ga7, ea7, aa7⟩ := rn_add f7 gb9 a7 ab9 (by norm_num)
  obtain ⟨gb7, eb7, ab7⟩ := rn_mul gS ga7 aS aa7 (by norm_num)
  obtain ⟨ga5, ea5, aa5⟩ := rn_add f5 gb7 a5 ab7 (by norm_num)
  obtain ⟨gb5, eb5, ab5⟩ := rn_mul gS ga5 aS aa5 (by norm_num)
  obtain ⟨gP, -, aP⟩ := rn_add f3 gb5 a3 ab5 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gS gP aS aP (by norm_num)
  obtain ⟨gy, ey, ay⟩ := rn_mul fqh gm hQa am (by norm_num)
  obtain ⟨gz, ez, az⟩ := rn_mul gS fql aS hla (by norm_num)
  obtain ⟨gw, ew, aw⟩ := a64_rn_sub gy gz ay az (by norm_num)
  obtain ⟨gL, eL, -⟩ := rn_add fql gw hla aw (by norm_num)
  obtain ⟨c1, c2⟩ := a64K2T_core h0 h1 hl r3 r5 r7 r9 eS (mul_val gS) eb9 ea7 eb7 ea5 eb5
    (add_val gP) em (mul_val gm) ey (mul_val gy) ez ew (sub_val gw) eL (add_val gL)
  exact ⟨fqh, gL, hxp.le, by linarith only [h1], c1, c2⟩

end Mathri.Atan
