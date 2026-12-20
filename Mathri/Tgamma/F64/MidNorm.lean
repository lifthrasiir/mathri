/-
The normalised cell of the binary64 `tgamma`'s middle path: `gh = RN(s + l)`, `gl = (s - gh) + l`,
with `gh + gl = s + l` and `|gl| ≤ 2^-52·|gh|` (`tg_norm`); the last rounding, faithful within
`2^-54` relative (`tg_last`).
-/
module

public import Mathri.Tgamma.F64.Chain
public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The normalised cell.** -/
theorem tg_norm {s l : Binary64} {G : ℝ} (fs : Fin64 s) (fl : Fin64 l)
    (hsl : |val s + val l - G| ≤ 1 / 2 ^ 57 * G) (hl : |val l| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ G)
    (hs : |val s| ≤ 5) :
    DDR (s + l) ((s - (s + l)) + l) G (1 / 2 ^ 57) (1 / 2 ^ 52) ∧
      3 / 8 ≤ |val (s + l)| ∧ |val (s + l)| ≤ 6 ∧ G ≤ 6 := by
  have hG0 : (0 : ℝ) ≤ G := by linarith only [hG]
  have hs1 := abs_le_of_sub hsl
  have hs2 := abs_sub_abs_le_abs_sub G (val s + val l)
  rw [abs_sub_comm] at hs2
  rw [abs_of_nonneg hG0] at hs1 hs2
  have hsl1 := abs_add_le (val s) (val l)
  have hsl2 : |val s| ≥ |val s + val l| - |val l| := by
    have := abs_sub_abs_le_abs_sub (val s + val l) (val l)
    rw [add_sub_cancel_right] at this; linarith only [this]
  have hGb : G ≤ 6 := by linarith only [hs2, hsl1, hs, hl, hG0, hsl]
  have hsb : 1 / 2 - 1 / 2 ^ 6 - 1 / 2 ^ 50 ≤ |val s| := by
    linarith only [hsl2, hs2, hl, hG, hGb, hsl]
  obtain ⟨fh, vh, fe, ve⟩ := tg_f2s fs fl (by linarith only [hs]) (by linarith only [hl, hsb])
    (by linarith only [hsb])
  have herr := rerr (val s + val l)
  rw [← vh] at herr
  have hsum : 2 / 5 ≤ |val s + val l| := by linarith only [hs2, hG, hGb, hsl]
  have hsum2 : |val s + val l| ≤ 5 + 1 / 64 := by linarith only [hsl1, hs, hl]
  have hh1 := abs_le_of_sub herr
  have hh2 := abs_sub_abs_le_abs_sub (val s + val l) (val (s + l))
  rw [abs_sub_comm] at hh2
  refine ⟨⟨fh, fe, ?_, ?_⟩, by linarith only [hh2, herr, hsum, hsum2], by
    linarith only [hh1, hsum2], hGb⟩
  · rw [ve, abs_of_nonneg hG0]
    rw [show val (s + l) + (val s + val l - val (s + l)) - G = val s + val l - G by ring]
    exact hsl
  · rw [ve, abs_sub_comm]
    have : |val s + val l| ≤ |val (s + l)| + (1 / 2 ^ 53 * |val s + val l| + 1 / 2 ^ 1000) := by
      linarith only [hh2, herr]
    linarith only [herr, this, hsum, hsum2]

/-- **The last rounding**: `RN(h + l)` within one ulp of `v` when `h + l` is within `2^-54·|v|`. -/
theorem tg_last {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (he : |val h + val l - v| ≤ 1 / 2 ^ 54 * |v|) (hv : |v| ≤ 2 ^ 100) :
    Fin64 (h + l) ∧ |val (h + l) - v| ≤ ulp v := by
  have hb : |val h + val l| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_le_of_sub he
    have : (2 : ℝ) ^ 101 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, ‹|val h + val l| ≤ |v| + 1 / 2 ^ 54 * |v|›, hv]
  have f := add_fin fh fl hb
  refine ⟨f, ?_⟩
  rw [add_val f]
  apply faithful
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, he]

end Mathri.Tgamma
