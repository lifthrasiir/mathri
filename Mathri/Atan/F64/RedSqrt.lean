/-
The double-double square root `sqdd(wh, wl) ≈ √(wh + wl)` of the binary64 `asin_p0` and `acos_p0`,
without FMA:

    sh = RN(√wh),  (p, e) = prod(sh, sh),  sl = (((wh - p) - e) + wl)/(sh + sh)

`wh - p` is exact (Sterbenz), `p + e` is `sh²` within `2^-73`, and one Newton step from `sh`
leaves `(sh - √w)²/(2sh)`: `sh + sl` is `√(wh + wl)` within about `2^-72` relative (stated
`2^-67`).
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The square of a rounded square root: `Sh = s(1 + δ)`, `|δ| ≤ 2^-53`, so `Sh² = s²(1 + 2δ + δ²)`. -/
private theorem sqdd_sq {s Sh W0 : ℝ} (hs : s ^ 2 = W0) (hs0 : 1 / 2 ^ 27 ≤ s)
    (h : |Sh - s| ≤ s / 2 ^ 53 + 1 / 2 ^ 200) :
    |Sh - s| ≤ s * (1 / 2 ^ 53 + 1 / 2 ^ 173) ∧ |Sh * Sh - W0| ≤ W0 / 2 ^ 52 + W0 / 2 ^ 100 := by
  have h1 : |Sh - s| ≤ s * (1 / 2 ^ 53 + 1 / 2 ^ 173) := by linarith only [h, hs0]
  have h1' := abs_le.1 h1
  have h2 : |Sh + s| ≤ s * (2 + (1 / 2 ^ 53 + 1 / 2 ^ 173)) :=
    abs_le.2 ⟨by linarith only [h1', hs0], by linarith only [h1', hs0]⟩
  have hW : 0 ≤ W0 := by rw [← hs]; positivity
  refine ⟨h1, ?_⟩
  have e : Sh * Sh - W0 = (Sh - s) * (Sh + s) := by rw [← hs]; ring
  rw [e, abs_mul]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith only [hs0])
  have e2 : s * (1 / 2 ^ 53 + 1 / 2 ^ 173) * (s * (2 + (1 / 2 ^ 53 + 1 / 2 ^ 173))) =
      W0 * ((1 / 2 ^ 53 + 1 / 2 ^ 173) * (2 + (1 / 2 ^ 53 + 1 / 2 ^ 173))) := by rw [← hs]; ring
  rw [e2] at h3
  have hk : (1 / 2 ^ 53 + 1 / 2 ^ 173) * (2 + (1 / 2 ^ 53 + 1 / 2 ^ 173) : ℝ) ≤
      1 / 2 ^ 52 + 1 / 2 ^ 100 := by norm_num
  have := mul_le_mul_of_nonneg_left hk hW
  linarith only [h3, this]

/-- The arithmetic of `sqdd`, on reals: `s = √W0`, `t = √(W0 + Wl)`, `Sh ≈ s`, `P + E ≈ Sh²`,
`D2 ≈ W0 - P - E`, `D3 ≈ D2 + Wl`, `2Sh·SL ≈ D3`. -/
private theorem sqdd_real {W0 Wl s t Sh P E D2 D3 SL : ℝ} (hs : s ^ 2 = W0) (ht : t ^ 2 = W0 + Wl)
    (ht0 : 0 ≤ t) (hs0 : 1 / 2 ^ 27 ≤ s) (hs1 : s ≤ 1) (hWl : |Wl| ≤ W0 / 2 ^ 52)
    (hSh : |Sh - s| ≤ s * (1 / 2 ^ 53 + 1 / 2 ^ 173))
    (hSq : |Sh * Sh - W0| ≤ W0 / 2 ^ 52 + W0 / 2 ^ 100)
    (hP : |Sh * Sh - P| ≤ 1 / 2 ^ 23 * (Sh * Sh))
    (hE : |E - (Sh * Sh - P)| ≤ 1 / 2 ^ 73 * (Sh * Sh) + 1 / 2 ^ 190)
    (hD2 : |D2 - (W0 - P - E)| ≤ |W0 - P - E| / 2 ^ 53 + 1 / 2 ^ 200)
    (hD3 : |D3 - (D2 + Wl)| ≤ |D2 + Wl| / 2 ^ 53 + 1 / 2 ^ 200)
    (hSL : |(Sh + Sh) * SL - D3| ≤ |D3| / 2 ^ 53 + (Sh + Sh) / 2 ^ 200) :
    |SL| ≤ Sh / 2 ^ 51 ∧ |Sh + SL - t| ≤ t / 2 ^ 67 := by
  have hW0 : 1 / 2 ^ 54 ≤ W0 := by
    rw [← hs]; nlinarith only [hs0]
  have sh' := abs_le.1 hSh
  have hShp : 0 < Sh := by linarith only [sh'.1, hs0]
  -- `t` against `s`
  have tsp : 0 < t + s := by linarith only [ht0, hs0]
  have e1 : |t - s| * (t + s) = |Wl| := by
    rw [← abs_of_pos tsp, ← abs_mul]
    congr 1; linear_combination ht - hs
  have e2 : s ^ 2 ≤ s * (t + s) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith only [ht0]) (by linarith only [hs0])
  have hts : |t - s| ≤ s / 2 ^ 52 :=
    le_of_mul_le_mul_right (by linarith only [e1, e2, hWl, hs]) tsp
  have ts' := abs_le.1 hts
  have hSt : |Sh - t| ≤ t / 2 ^ 50 :=
    abs_le.2 ⟨by linarith only [sh'.1, ts', hs0], by linarith only [sh'.2, ts', hs0]⟩
  have St' := abs_le.1 hSt
  have hsq : (Sh - t) ^ 2 ≤ (W0 + Wl) / 2 ^ 100 := by
    have := sq_le_sq' St'.1 St'.2
    rw [div_pow, ht] at this; linarith only [this]
  have hSt2 : t * (t - t / 2 ^ 50) ≤ t * Sh :=
    mul_le_mul_of_nonneg_left (by linarith only [St'.1]) ht0
  have htt : t * t = W0 + Wl := by rw [← ht]; ring
  -- the steps
  have q := abs_le.1 hSq
  have p := abs_le.1 hP
  have e := abs_le.1 hE
  have wl := abs_le.1 hWl
  have b1 : |W0 - P - E| ≤ W0 / 2 ^ 52 + W0 / 2 ^ 70 :=
    abs_le.2 ⟨by linarith only [q, p, e, hW0], by linarith only [q, p, e, hW0]⟩
  have b1' := abs_le.1 b1
  have d2 := abs_le.1 hD2
  have b2 : |D2 + Wl| ≤ 2 * W0 / 2 ^ 52 + W0 / 2 ^ 69 :=
    abs_le.2 ⟨by linarith only [b1, b1', d2, wl, hW0], by linarith only [b1, b1', d2, wl, hW0]⟩
  have d3 := abs_le.1 hD3
  have b3 : |D3| ≤ 2 * W0 / 2 ^ 52 + W0 / 2 ^ 68 :=
    abs_le.2 ⟨by linarith only [b2, abs_le.1 b2, d3, hW0], by linarith only [b2, abs_le.1 b2, d3, hW0]⟩
  have tri := abs_sub_abs_le_abs_sub ((Sh + Sh) * SL) D3
  have h2S : 0 < Sh + Sh := by linarith only [hShp]
  have hSh1 : Sh ≤ 2 := by linarith only [sh'.2, hs1]
  have hsl1 : |SL| * (Sh + Sh) ≤ Sh / 2 ^ 51 * (Sh + Sh) := by
    rw [← abs_of_pos h2S, ← abs_mul, abs_of_pos h2S, mul_comm]
    linarith only [tri, hSL, b3, q, hW0, hSh1]
  refine ⟨le_of_mul_le_mul_right hsl1 h2S, ?_⟩
  have key : (Sh + SL - t) * (Sh + Sh) = (Sh - t) ^ 2 + ((Sh + Sh) * SL - D3) +
      (D3 - (D2 + Wl)) + (D2 - (W0 - P - E)) + (Sh * Sh - P - E) := by
    linear_combination (-1 : ℝ) * ht
  have sl := abs_le.1 hSL
  have hsq0 : 0 ≤ (Sh - t) ^ 2 := sq_nonneg _
  have hX : |Sh + SL - t| * (Sh + Sh) ≤ t / 2 ^ 67 * (Sh + Sh) := by
    rw [← abs_of_pos h2S, ← abs_mul, abs_of_pos h2S, key]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [hsq0, sl, d3, d2, e, b1, b2, b3, q, hW0, hSh1, hSt2, htt, wl]
    · linarith only [hsq, sl, d3, d2, e, b1, b2, b3, q, hW0, hSh1, hSt2, htt, wl]
  exact le_of_mul_le_mul_right hX h2S

set_option maxRecDepth 4000 in
theorem a64Sqrt_spec67 {wh wl : Binary64} (fwh : Fin64 wh) (fwl : Fin64 wl)
    (hw0 : 1 / 2 ^ 54 ≤ val wh) (hw1 : val wh ≤ 1) (hwl : |val wl| ≤ val wh / 2 ^ 52) :
    Fin64 (a64Sqrt fm wh wl).1 ∧ Fin64 (a64Sqrt fm wh wl).2 ∧
    val (a64Sqrt fm wh wl).1 = Model.roundAt fmt (Real.sqrt (val wh)) ∧
    1 / 2 ^ 27 ≤ val (a64Sqrt fm wh wl).1 ∧ val (a64Sqrt fm wh wl).1 ≤ 1 ∧
    |val (a64Sqrt fm wh wl).2| ≤ val (a64Sqrt fm wh wl).1 / 2 ^ 51 ∧
    |val (a64Sqrt fm wh wl).1 + val (a64Sqrt fm wh wl).2 - Real.sqrt (val wh + val wl)| ≤
      Real.sqrt (val wh + val wl) / 2 ^ 67 := by
  have hW : 0 ≤ val wh := by linarith only [hw0]
  have fs := sqrt_fin fwh hW
  have vs := sqrt_val fwh hW
  simp only [a64Sqrt]
  generalize ExecFloat.Binary.sqrt wh = sh at fs vs ⊢
  have hs := Real.sq_sqrt hW
  have hs0 : 1 / 2 ^ 27 ≤ Real.sqrt (val wh) := by
    have := Real.sqrt_le_sqrt hw0
    rwa [show (1 / 2 ^ 54 : ℝ) = (1 / 2 ^ 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hs1 : Real.sqrt (val wh) ≤ 1 := by
    have := Real.sqrt_le_sqrt hw1; rwa [Real.sqrt_one] at this
  have hwl' := abs_le.1 hwl
  have hWW : 0 ≤ val wh + val wl := by linarith only [hwl', hw0]
  have ht := Real.sq_sqrt hWW
  have ht0 := Real.sqrt_nonneg (val wh + val wl)
  generalize Real.sqrt (val wh) = s at hs hs0 hs1 vs
  generalize Real.sqrt (val wh + val wl) = t at ht ht0 ⊢
  have hS27 : 1 / 2 ^ 27 ≤ val sh := by rw [vs]; exact rn_ge (onGrid_pow 27 (by norm_num)) hs0
  have hS1 : val sh ≤ 1 := by rw [vs]; exact rn_le onGrid_one hs1
  have hSh := rn_err s
  rw [← vs, abs_of_nonneg (show (0 : ℝ) ≤ s by linarith only [hs0])] at hSh
  obtain ⟨hSh', hSq⟩ := sqdd_sq hs hs0 hSh
  have hSp : 0 < val sh := by linarith only [hS27]
  obtain ⟨fp, fe, hP, hE⟩ := prodF_spec fm fs fs
    (by rw [abs_of_pos hSp]; linarith only [hS27]) (by rw [abs_of_pos hSp]; linarith only [hS1])
    (Or.inr (by rw [abs_of_pos hSp]; linarith only [hS27]))
    (by rw [abs_of_pos hSp]; linarith only [hS1])
  rw [abs_of_pos hSp] at hP hE
  generalize (a64ProdF fm sh sh).2 = e at fe hP hE ⊢
  generalize (a64ProdF fm sh sh).1 = p at fp hP hE ⊢
  have hP' := abs_le.1 hP
  have hE' := abs_le.1 hE
  have q := abs_le.1 hSq
  have hSS0 : 0 ≤ val sh * val sh := (mul_pos hSp hSp).le
  obtain ⟨f1, v1⟩ := sub_sterb fwh fp (by linarith only [hP', q, hw0])
    (by linarith only [hP', q, hw0]) (by linarith only [hw1])
  obtain ⟨f2, v2⟩ := sub_ok f1 fe (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hP', hE', q, hw0, hw1])
  have hD2 := rn_err (val wh - val p - val e)
  rw [show val wh - val p - val e = val (wh - p) - val e by rw [v1], ← v2] at hD2
  rw [v1] at hD2
  have hD2' := abs_le.1 hD2
  have b1 : |val wh - val p - val e| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hP', hE', q, hw0, hw1], by linarith only [hP', hE', q, hw0, hw1]⟩
  have b1' := abs_le.1 b1
  obtain ⟨f3, v3⟩ := add_ok f2 fwl (by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hD2', b1, b1', hwl', hw1])
  have hD3 := rn_err (val (wh - p - e) + val wl)
  rw [← v3] at hD3
  have hD3a := rn_abs (val (wh - p - e) + val wl)
  rw [← v3] at hD3a
  have b2 : |val (wh - p - e) + val wl| ≤ 2 :=
    abs_le.2 ⟨by linarith only [hD2', b1, b1', hwl', hw1], by linarith only [hD2', b1, b1', hwl', hw1]⟩
  obtain ⟨f4, v4⟩ := add_ex fs fs (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fs)) (by
    rw [abs_of_pos (by linarith only [hSp])]; linarith only [hS1])
  have h2S : 0 < val sh + val sh := by linarith only [hSp]
  obtain ⟨f5, v5⟩ := div_ok f3 f4 (by rw [v4]; exact h2S.ne') (by
    rw [v4, abs_div, abs_of_pos h2S, div_le_iff₀ h2S]; linarith only [hD3a, b2, hS27])
  have hSL := div_rn_mul (x := val (wh - p - e + wl)) h2S
  rw [← v4, ← v5, v4] at hSL
  obtain ⟨hsl, herr⟩ := sqdd_real hs ht ht0 hs0 hs1 hwl hSh' hSq hP hE hD2 hD3 hSL
  exact ⟨fs, f5, vs, hS27, hS1, hsl, herr⟩

/-- `a64Sqrt_spec67` with the bound `2^-65` of the `p0` programs. -/
theorem a64Sqrt_spec {wh wl : Binary64} (fwh : Fin64 wh) (fwl : Fin64 wl)
    (hw0 : 1 / 2 ^ 54 ≤ val wh) (hw1 : val wh ≤ 1) (hwl : |val wl| ≤ val wh / 2 ^ 52) :
    Fin64 (a64Sqrt fm wh wl).1 ∧ Fin64 (a64Sqrt fm wh wl).2 ∧
    val (a64Sqrt fm wh wl).1 = Model.roundAt fmt (Real.sqrt (val wh)) ∧
    1 / 2 ^ 27 ≤ val (a64Sqrt fm wh wl).1 ∧ val (a64Sqrt fm wh wl).1 ≤ 1 ∧
    |val (a64Sqrt fm wh wl).2| ≤ val (a64Sqrt fm wh wl).1 / 2 ^ 51 ∧
    |val (a64Sqrt fm wh wl).1 + val (a64Sqrt fm wh wl).2 - Real.sqrt (val wh + val wl)| ≤
      Real.sqrt (val wh + val wl) / 2 ^ 65 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, he⟩ := a64Sqrt_spec67 (fm := fm) fwh fwl hw0 hw1 hwl
  exact ⟨h1, h2, h3, h4, h5, h6, a64_le65 he⟩

end Mathri.Atan
