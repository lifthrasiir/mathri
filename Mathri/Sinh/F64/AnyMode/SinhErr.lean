/-
The error of the binary64 `sinh` program of every mode (`Mathri.Sinh.shaF`) on real numbers, every
operation within `2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.F64.weakM`), before the
final `fixDD`, which needs `h + l` within `(2^-54 - 2^-60)·|v|` of `v`:

* `shaMid_real`: the middle path, `h + l` within `2^-58` of `A - B·D ≥ 1/10`;
* `shaBig_real`: the big path, `th + fl` against `A - B` for `B ≤ 2^-63·A`.

The small path is in `Mathri.Sinh.F64.AnyMode.SinhSmall`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64

set_option maxHeartbeats 1000000 in
/-- **The middle path**: `h = th - N` rounded, `e = (th - h) - N` with `th - h` exact,
`f = fma(-fl2, D, fl)`, `l = f + e`. -/
theorem shaMid_real {th fl th2 fl2 D A B h e f l : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2)
    (h1' : 1 ≤ th2) (hfl : |fl| ≤ th / 2 ^ 12) (hfl2 : |fl2| ≤ th2 / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB : |th2 + fl2 - B| ≤ 13 * th2 / 2 ^ 65)
    (hD0 : 0 < D) (hNth : th2 * D ≤ th) (hAB : (1 + 1 / 4) * (B * D) ≤ A)
    (hh : |h - (th - th2 * D)| ≤ 1 / 4503599627370496 * |th - th2 * D| + 1 / 2 ^ 199)
    (he : |e - ((th - h) - th2 * D)| ≤ 1 / 4503599627370496 * |(th - h) - th2 * D| + 1 / 2 ^ 199)
    (hf : |f - (-fl2 * D + fl)| ≤ 1 / 4503599627370496 * |-fl2 * D + fl| + 1 / 2 ^ 199)
    (hl : |l - (f + e)| ≤ 1 / 4503599627370496 * |f + e| + 1 / 2 ^ 199) :
    |h + l - (A - B * D)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |A - B * D| ∧ |l| ≤ |h| / 4 ∧
      1 / 16 ≤ h ∧ h ≤ 3 ∧ 1 / 10 ≤ A - B * D ∧ A - B * D ≤ 3 := by
  have hN0 : 0 ≤ th2 * D := mul_nonneg (by linarith only [h1']) hD0.le
  have hS : |th - th2 * D| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hNth])]; linarith only [h2, hN0]
  have dh : |h - (th - th2 * D)| ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hh, this]
  have hh1 := abs_le.1 dh
  have hz : |(th - h) - th2 * D| ≤ 1 / 2 ^ 50 := by
    rw [show (th - h) - th2 * D = -(h - (th - th2 * D)) by ring, abs_neg]; exact dh
  have de : |e - ((th - h) - th2 * D)| ≤ 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [he, this]
  have hfD : |-fl2 * D| ≤ th2 * D / 2 ^ 12 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos hD0]
    have := mul_le_mul_of_nonneg_right hfl2 hD0.le
    linarith only [this]
  have hfs : |-fl2 * D + fl| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans (by linarith only [hfD, hfl, h2, hNth])
  have df : |f - (-fl2 * D + fl)| ≤ 1 / 2 ^ 61 := by
    have := mul_le_mul_of_nonneg_left hfs (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hf, this]
  have hfe : |f + e| ≤ 1 / 2 ^ 9 := by
    have a1 := abs_le_of_sub df
    have a2 := abs_le_of_sub de
    exact (abs_add_le _ _).trans (by linarith only [a1, a2, hfs, hz])
  have dl : |l - (f + e)| ≤ 1 / 2 ^ 60 := by
    have := mul_le_mul_of_nonneg_left hfe (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hl, this]
  have hla : |l| ≤ 1 / 2 ^ 8 := by have := abs_le_of_sub dl; linarith only [this, hfe]
  have hBD : |D * (th2 + fl2 - B)| ≤ 26 / 2 ^ 65 := by
    rw [abs_mul, abs_of_pos hD0]
    have := mul_le_mul_of_nonneg_left hB hD0.le
    have e1 : D * (13 * th2 / 2 ^ 65) = 13 * (th2 * D) / 2 ^ 65 := by ring
    linarith only [this, e1, hNth, h2]
  have hAa := abs_le.1 hA
  have hfla := abs_le.1 hfl
  have hA1 : 1 / 2 ≤ A := by linarith only [hAa.2, hfla.1, h1, h2]
  have hA3 : A ≤ 3 := by linarith only [hAa.1, hfla.2, h1, h2]
  have hBD0 : 0 ≤ B * D := by
    have hBa := abs_le.1 hB
    have hfl2a := abs_le.1 hfl2
    exact mul_nonneg (by linarith only [hBa.2, hfl2a.1, h1']) hD0.le
  have hV : 1 / 10 ≤ A - B * D := by linarith only [hAB, hA1, hBD0]
  have e1 : h + l - (A - B * D) = (l - (f + e)) + (f - (-fl2 * D + fl)) +
      (e - ((th - h) - th2 * D)) + (th + fl - A) - D * (th2 + fl2 - B) := by ring
  have hsum : |h + l - (A - B * D)| ≤ 1 / 2 ^ 60 + 1 / 2 ^ 61 + 1 / 2 ^ 100 + 26 / 2 ^ 65 +
      26 / 2 ^ 65 := by
    rw [e1]
    have a1 := abs_sub ((l - (f + e)) + (f - (-fl2 * D + fl)) + (e - ((th - h) - th2 * D)) +
      (th + fl - A)) (D * (th2 + fl2 - B))
    have a2 := abs_add4 (l - (f + e)) (f - (-fl2 * D + fl)) (e - ((th - h) - th2 * D))
      (th + fl - A)
    have a3 : |th + fl - A| ≤ 26 / 2 ^ 65 := hA.trans (by linarith only [h2])
    linarith only [a1, a2, a3, dl, df, de, hBD]
  -- `th - N ≥ 1/10 - 2^-9`
  have hthN : 1 / 16 + 1 / 2 ^ 49 ≤ th - th2 * D := by
    have := abs_le.1 hBD
    have := abs_le.1 hsum
    have hfD' := abs_le.1 hfD
    have hfs' := abs_le.1 hfs
    linarith only [hV, hAa.1, hBD, hfla.2, (abs_le.1 hBD).2, h2, hfs'.1, hfs'.2, hNth,
      (abs_le.1 hfl).2]
  refine ⟨?_, ?_, by linarith only [hh1.1, hthN], by linarith only [hh1.2, h2, hN0],
    hV, by linarith only [hA3, hBD0]⟩
  · rw [abs_of_pos (a := A - B * D) (by linarith only [hV])]
    linarith only [hsum, hV]
  · rw [abs_of_pos (a := h) (by linarith only [hh1.1, hthN])]
    linarith only [hla, hh1.1, hthN]

/-- **The big path**: `th + fl` against `A - B` for `0 ≤ B ≤ 2^-63·A`. -/
theorem shaBig_real {th fl A B : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2) (hfl : |fl| ≤ th / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB0 : 0 ≤ B) (hBA : B ≤ A / 2 ^ 63) :
    |th + fl - (A - B)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |A - B| ∧ |fl| ≤ |th| / 4 ∧
      1 / 4 ≤ A - B ∧ A - B ≤ 3 := by
  have hAa := abs_le.1 hA
  have hfla := abs_le.1 hfl
  have hA1 : 1 / 2 ≤ A := by linarith only [hAa.2, hfla.1, h1, h2]
  have hA3 : A ≤ 3 := by linarith only [hAa.1, hfla.2, h1, h2]
  refine ⟨?_, ?_, by linarith only [hA1, hBA], by linarith only [hA3, hB0]⟩
  · rw [abs_of_pos (a := A - B) (by linarith only [hA1, hBA])]
    have e : th + fl - (A - B) = (th + fl - A) + B := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hB0]
    linarith only [hA, hBA, h2, hA1, hB0]
  · rw [abs_of_pos (a := th) (by linarith only [h1])]; linarith only [hfl, h1]

end Mathri.Sinh
