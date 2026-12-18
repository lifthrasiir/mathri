/-
The error of the binary64 `cosh` program of every mode (`Mathri.Sinh.chaF`) on real numbers, every
operation within `2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.F64.weakM`), before the
final `fixDD`, which needs `h + l` within `(2^-54 - 2^-60)·|v|` of `v`:

* `cha_order`: from `A ≥ (1 + 2^-10)·B·D` (`a ≥ 2^-11`), `N = th2·D ≤ th`, which makes the first
  step of Fast2Sum on `th + N` exact.
* `chaMid_real`: the middle path, `h + l` within `2^-58` of `A + B·D`.
* `chaBig_real`: the big path, `th + fl` against `A + B` for `B ≤ 2^-63·A`.
* `chaSmall_real`: the small path, `1 + l` against `cosh a` on `[2^-26, 2^-11]`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64

/-- The order of the two terms of the middle path. -/
theorem cha_order {th fl th2 fl2 D A B : ℝ} (h1 : 1 ≤ th) (h1' : 1 ≤ th2)
    (hfl : |fl| ≤ th / 2 ^ 12) (hfl2 : |fl2| ≤ th2 / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB : |th2 + fl2 - B| ≤ 13 * th2 / 2 ^ 65)
    (hD0 : 0 < D) (hAB : (1 + 1 / 2 ^ 10) * (B * D) ≤ A) : th2 * D ≤ th := by
  have a1 := (abs_le.1 hA).1
  have a2 := (abs_le.1 hfl).2
  have b1 := (abs_le.1 hB).2
  have b2 := (abs_le.1 hfl2).1
  -- th2·(1 - 2^-11) ≤ B, A ≤ th·(1 + 2^-11)
  have hB' : th2 * (1 - 1 / 2 ^ 12 - 1 / 2 ^ 60) ≤ B := by linarith only [b1, b2, h1']
  have hA' : A ≤ th * (1 + 1 / 2 ^ 12 + 1 / 2 ^ 60) := by linarith only [a1, a2, h1]
  have h3 := mul_le_mul_of_nonneg_right hB' hD0.le
  have h4 : 0 ≤ th2 * D := mul_nonneg (by linarith only [h1']) hD0.le
  linarith only [h3, hAB, hA', h4, h1]

set_option maxHeartbeats 1000000 in
/-- **The middle path**: `h = th + N` rounded, `e = (th - h) + N` with `th - h` exact,
`f = fma(fl2, D, fl)`, `l = f + e`. -/
theorem chaMid_real {th fl th2 fl2 D A B h e f l : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2)
    (h1' : 1 ≤ th2) (h2' : th2 ≤ 2) (hfl : |fl| ≤ th / 2 ^ 12) (hfl2 : |fl2| ≤ th2 / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB : |th2 + fl2 - B| ≤ 13 * th2 / 2 ^ 65)
    (hD0 : 0 < D) (hD1 : D ≤ 2) (hNth : th2 * D ≤ th)
    (hh : |h - (th + th2 * D)| ≤ 1 / 4503599627370496 * |th + th2 * D| + 1 / 2 ^ 199)
    (he : |e - ((th - h) + th2 * D)| ≤ 1 / 4503599627370496 * |(th - h) + th2 * D| + 1 / 2 ^ 199)
    (hf : |f - (fl2 * D + fl)| ≤ 1 / 4503599627370496 * |fl2 * D + fl| + 1 / 2 ^ 199)
    (hl : |l - (f + e)| ≤ 1 / 4503599627370496 * |f + e| + 1 / 2 ^ 199) :
    |h + l - (A + B * D)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |A + B * D| ∧ |l| ≤ |h| / 4 ∧
      1 / 2 ≤ h ∧ h ≤ 5 ∧ 1 / 2 ≤ A + B * D := by
  have hN0 : 0 ≤ th2 * D := mul_nonneg (by linarith only [h1']) hD0.le
  have hS : |th + th2 * D| ≤ 4 := by
    rw [abs_of_nonneg (by linarith only [h1, hN0])]; linarith only [h2, hNth]
  have dh : |h - (th + th2 * D)| ≤ 1 / 2 ^ 49 := by
    have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hh, this]
  have hh1 := abs_le.1 dh
  have hz : |(th - h) + th2 * D| ≤ 1 / 2 ^ 49 := by
    rw [show (th - h) + th2 * D = -(h - (th + th2 * D)) by ring, abs_neg]; exact dh
  have de : |e - ((th - h) + th2 * D)| ≤ 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [he, this]
  have hfD : |fl2 * D| ≤ th2 / 2 ^ 12 * 2 := by
    rw [abs_mul, abs_of_pos hD0]; exact mul_le_mul hfl2 hD1 hD0.le (by positivity)
  have hfs : |fl2 * D + fl| ≤ 1 / 2 ^ 9 :=
    (abs_add_le _ _).trans (by linarith only [hfD, hfl, h2, h2'])
  have df : |f - (fl2 * D + fl)| ≤ 1 / 2 ^ 60 := by
    have := mul_le_mul_of_nonneg_left hfs (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hf, this]
  have hfe : |f + e| ≤ 1 / 2 ^ 8 := by
    have a1 := abs_le_of_sub df
    have a2 := abs_le_of_sub de
    exact (abs_add_le _ _).trans (by linarith only [a1, a2, hfs, hz])
  have dl : |l - (f + e)| ≤ 1 / 2 ^ 59 := by
    have := mul_le_mul_of_nonneg_left hfe (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hl, this]
  have hla : |l| ≤ 1 / 2 ^ 7 := by have := abs_le_of_sub dl; linarith only [this, hfe]
  have hBD : |D * (th2 + fl2 - B)| ≤ 2 * (13 * 2 / 2 ^ 65) := by
    rw [abs_mul, abs_of_pos hD0]
    exact mul_le_mul hD1 (hB.trans (by linarith only [h2'])) (abs_nonneg _) (by norm_num)
  have hAa := abs_le.1 hA
  have hfla := abs_le.1 hfl
  have hBa := abs_le.1 hB
  have hfl2a := abs_le.1 hfl2
  have hV : 1 / 2 ≤ A + B * D := by
    have : 0 ≤ B * D := mul_nonneg (by linarith only [hBa.2, hfl2a.1, h1']) hD0.le
    linarith only [this, hAa.2, hfla.1, h1, h2]
  have e1 : h + l - (A + B * D) = (l - (f + e)) + (f - (fl2 * D + fl)) +
      (e - ((th - h) + th2 * D)) + (th + fl - A) + D * (th2 + fl2 - B) := by ring
  have hsum : |h + l - (A + B * D)| ≤ 1 / 2 ^ 59 + 1 / 2 ^ 60 + 1 / 2 ^ 100 + 13 * 2 / 2 ^ 65 +
      2 * (13 * 2 / 2 ^ 65) := by
    rw [e1]
    have a1 := abs_add_le ((l - (f + e)) + (f - (fl2 * D + fl)) + (e - ((th - h) + th2 * D)) +
      (th + fl - A)) (D * (th2 + fl2 - B))
    have a2 := abs_add4 (l - (f + e)) (f - (fl2 * D + fl)) (e - ((th - h) + th2 * D))
      (th + fl - A)
    have a3 : |th + fl - A| ≤ 13 * 2 / 2 ^ 65 := hA.trans (by linarith only [h2])
    linarith only [a1, a2, a3, dl, df, de, hBD]
  refine ⟨?_, ?_, by linarith only [hh1.1, h1, hN0], by linarith only [hh1.2, h2, hNth], hV⟩
  · rw [abs_of_pos (a := A + B * D) (by linarith only [hV])]
    have := le_abs_self (h + l - (A + B * D))
    linarith only [hsum, hV]
  · rw [abs_of_pos (a := h) (by linarith only [hh1.1, h1, hN0])]
    linarith only [hla, hh1.1, h1, hN0]

/-- **The big path**: `th + fl` against `A + B` for `0 ≤ B ≤ 2^-63·A`. -/
theorem chaBig_real {th fl A B : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2) (hfl : |fl| ≤ th / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB0 : 0 ≤ B) (hBA : B ≤ A / 2 ^ 63) :
    |th + fl - (A + B)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |A + B| ∧ |fl| ≤ |th| / 4 ∧
      1 / 2 ≤ A + B := by
  have hAa := abs_le.1 hA
  have hfla := abs_le.1 hfl
  have hA1 : 1 / 2 ≤ A := by linarith only [hAa.2, hfla.1, h1, h2]
  refine ⟨?_, ?_, by linarith only [hA1, hB0]⟩
  · rw [abs_of_pos (a := A + B) (by linarith only [hA1, hB0])]
    have e : th + fl - (A + B) = (th + fl - A) - B := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hB0]
    linarith only [hA, hBA, h2, hA1, hB0]
  · rw [abs_of_pos (a := th) (by linarith only [h1])]; linarith only [hfl, h1]

/-- `cosh a` against `1 + a²/2 + a⁴/24`, for `|a| ≤ 1`. -/
theorem cosh_taylor4 {a : ℝ} (ha : |a| ≤ 1) :
    |Real.cosh a - (1 + a ^ 2 / 2 + a ^ 4 / 24)| ≤ |a| ^ 6 / 100 := by
  have hp := Real.exp_bound (x := a) ha (n := 6) (by norm_num)
  have hn := Real.exp_bound (x := -a) (by rwa [abs_neg]) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hp hn
  norm_num at hp hn
  rw [Real.cosh_eq]
  have e : (Real.exp a + Real.exp (-a)) / 2 - (1 + a ^ 2 / 2 + a ^ 4 / 24) =
      ((Real.exp a - (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120)) +
        (Real.exp (-a) - (1 + -a + (-a) ^ 2 / 2 + (-a) ^ 3 / 6 + (-a) ^ 4 / 24 + (-a) ^ 5 / 120))) /
        2 := by ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (Real.exp a - (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120))
    (Real.exp (-a) - (1 + -a + (-a) ^ 2 / 2 + (-a) ^ 3 / 6 + (-a) ^ 4 / 24 + (-a) ^ 5 / 120))
  have h6 : 0 ≤ |a| ^ 6 := by positivity
  have hp' : |Real.exp a - (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120)| ≤
      |a| ^ 6 * (7 / 4320) := by ring_nf at hp ⊢; exact hp
  have hn' : |Real.exp (-a) - (1 + -a + (-a) ^ 2 / 2 + (-a) ^ 3 / 6 + (-a) ^ 4 / 24 +
      (-a) ^ 5 / 120)| ≤ |a| ^ 6 * (7 / 4320) := by ring_nf at hn ⊢; exact hn
  linarith only [this, hp', hn', h6]

set_option maxHeartbeats 1000000 in
/-- **The small path**: `a2 = a·a`, `q = fma(a2, C24, 1/2)`, `l = a2·q`, each rounded, against
`cosh a - 1`, on `2^-26 ≤ a ≤ 2^-11`. -/
theorem chaSmall_real {a a2 q l C : ℝ} (ha1 : 1 / 2 ^ 26 ≤ a) (ha2 : a ≤ 1 / 2 ^ 11)
    (hC : |C - 1 / 24| ≤ 1 / 2 ^ 56)
    (e2 : |a2 - a * a| ≤ 1 / 4503599627370496 * |a * a| + 1 / 2 ^ 199)
    (eq : |q - (a2 * C + 1 / 2)| ≤ 1 / 4503599627370496 * |a2 * C + 1 / 2| + 1 / 2 ^ 199)
    (el : |l - a2 * q| ≤ 1 / 4503599627370496 * |a2 * q| + 1 / 2 ^ 199) :
    |1 + l - Real.cosh a| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.cosh a| ∧ |l| ≤ |(1 : ℝ)| / 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have haa : |a * a| ≤ 1 / 2 ^ 22 := by
    rw [abs_of_pos (mul_pos ha0 ha0)]
    have := mul_le_mul ha2 ha2 ha0.le (by norm_num); linarith only [this]
  have d2 : |a2 - a * a| ≤ 1 / 2 ^ 73 := by
    have := mul_le_mul_of_nonneg_left haa (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [e2, this]
  have ha2' : |a2| ≤ 1 / 2 ^ 21 := by have := abs_le_of_sub d2; linarith only [this, haa]
  have hCa : |C| ≤ 1 / 20 := by have := abs_le_of_sub hC; linarith only [this]
  have hq0 : |a2 * C + 1 / 2| ≤ 1 := (abs_add_le _ _).trans (by
    have := pm ha2' hCa; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [this])
  have dq : |q - (a2 * C + 1 / 2)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hq0 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [eq, this]
  have hq : |q| ≤ 2 := by have := abs_le_of_sub dq; linarith only [this, hq0]
  have haq : |a2 * q| ≤ 1 / 2 ^ 21 * 2 := pm ha2' hq
  have dl : |l - a2 * q| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left haq (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [el, this]
  have hla : |l| ≤ 1 / 2 ^ 19 := by have := abs_le_of_sub dl; linarith only [this, haq]
  -- `1 + a2·q` against `1 + a²/2 + a⁴/24`
  have X1 : |a2 * (q - (a2 * C + 1 / 2))| ≤ 1 / 2 ^ 21 * (1 / 2 ^ 51) := pm ha2' dq
  have X2 : |(a2 - a * a) * (a2 * C + 1 / 2)| ≤ 1 / 2 ^ 73 * 1 := pm d2 hq0
  have X3 : |a * a * ((a2 - a * a) * C)| ≤ 1 / 2 ^ 22 * (1 / 2 ^ 73 * (1 / 20)) :=
    pm haa (pm d2 hCa)
  have X4 : |a * a * (a * a) * (C - 1 / 24)| ≤ 1 / 2 ^ 22 * (1 / 2 ^ 22) * (1 / 2 ^ 56) :=
    pm (pm haa haa) hC
  have hT := cosh_taylor4 (show |a| ≤ 1 by rw [abs_of_pos ha0]; linarith only [ha2])
  have h6 : |a| ^ 6 ≤ (1 / 2 ^ 11) ^ 6 := by
    rw [abs_of_pos ha0]; exact pow_le_pow_left₀ ha0.le ha2 6
  have e : 1 + l - Real.cosh a = (l - a2 * q) + a2 * (q - (a2 * C + 1 / 2)) +
      (a2 - a * a) * (a2 * C + 1 / 2) + a * a * ((a2 - a * a) * C) +
      a * a * (a * a) * (C - 1 / 24) - (Real.cosh a - (1 + a ^ 2 / 2 + a ^ 4 / 24)) := by ring
  have hc1 : 1 ≤ Real.cosh a := Real.one_le_cosh a
  constructor
  · rw [e, abs_of_pos (a := Real.cosh a) (by linarith only [hc1])]
    have a1 := abs_sub ((l - a2 * q) + a2 * (q - (a2 * C + 1 / 2)) +
      (a2 - a * a) * (a2 * C + 1 / 2) + a * a * ((a2 - a * a) * C) +
      a * a * (a * a) * (C - 1 / 24)) (Real.cosh a - (1 + a ^ 2 / 2 + a ^ 4 / 24))
    have a2' := abs_add_le ((l - a2 * q) + a2 * (q - (a2 * C + 1 / 2)) +
      (a2 - a * a) * (a2 * C + 1 / 2) + a * a * ((a2 - a * a) * C))
      (a * a * (a * a) * (C - 1 / 24))
    have a3 := abs_add4 (l - a2 * q) (a2 * (q - (a2 * C + 1 / 2)))
      ((a2 - a * a) * (a2 * C + 1 / 2)) (a * a * ((a2 - a * a) * C))
    linarith only [a1, a2', a3, dl, X1, X2, X3, X4, hT, h6, hc1]
  · rw [abs_one]; linarith only [hla]

end Mathri.Sinh
