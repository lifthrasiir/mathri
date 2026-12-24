/-
The fast path of `cbrtf_cr`: a binary64 `y` within `2^-49·|T|` of `T`, whose word is at least 32
words away from the nearest point of the 25-bit grid (28 low zero bits), lies in the same cell as
`T`, so `rnd(y)` rounds `T` in every mode (`fast_round`).

`yword`: such a `y` is normal, has the sign of `T`, and its magnitude word `a` is past `2^-126`.
-/
module

public import Mathri.Cbrt.F32.Word
public import Mathri.Cbrt.F32.CellOf
public import Mathri.F32.CellNeg
public import Mathri.F64.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The word of `y` near `T`**, within `δ·|T|`. -/
theorem ywordE {y : Binary64} (fy : Fin64 y) {T δ : ℝ} (hδ : δ ≤ 1 / 2 ^ 38)
    (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|) (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ δ * |T|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
    922 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 ∧
    ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 ≤ 1124 ∧
    |val y| = wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) ∧
    val y ≠ 0 ∧ (val y < 0 ↔ T < 0) ∧ (ExecFloat.Binary.toNatBits y < 2 ^ 63 ↔ 0 < T) ∧
    |val y| ≤ 2 ^ 101 ∧ |(|T| - |val y|)| ≤ δ * |T| := by
  have hd : |(|T| - |val y|)| ≤ δ * |T| := by
    rw [abs_sub_comm]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans h
  have hm : δ * |T| ≤ 1 / 2 ^ 38 * |T| := mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  obtain ⟨d1, d2⟩ := abs_le.1 (hd.trans hm)
  have hp : (0 : ℝ) < 2 ^ (-100 : ℤ) := two_zpow_pos _
  have hy1 : 2 ^ (-101 : ℤ) ≤ |val y| := by
    have e : (2 : ℝ) ^ (-101 : ℤ) = 2 ^ (-100 : ℤ) / 2 := by
      rw [show (-101 : ℤ) = -100 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]
    rw [e]
    generalize (2 : ℝ) ^ (-100 : ℤ) = p at hT1 hp ⊢
    linarith only [d2, hT1, hp]
  have hy2 : |val y| ≤ 2 ^ 101 := by linarith only [d1, hT2]
  have hyl : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hy1
  set w := ExecFloat.Binary.toNatBits y with hwdef
  have hw := toNatBits_lt64 y
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra hc
    exact absurd (abs_val_lt_of_word (x := y) (by omega)) (not_lt.2 hyl)
  have hv := val_word fy h52
  rw [← hwdef] at hv
  have habs : |val y| = wordAbs (w % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hE : 922 ≤ w % 2 ^ 63 / 2 ^ 52 := by
    have hb := (wordAbs_bounds (w % 2 ^ 63)).2
    rw [← habs] at hb
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt hy1 hb)
    omega
  have hE' : w % 2 ^ 63 / 2 ^ 52 ≤ 1124 := by
    have hb := (wordAbs_bounds (w % 2 ^ 63)).1
    rw [← habs] at hb
    have h44 : |val y| < 2 ^ (102 : ℤ) := lt_of_le_of_lt hy2 (by norm_num)
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt hb h44)
    omega
  have hy0 : val y ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hy1; exact absurd hy1 (not_le.2 (two_zpow_pos _))
  have hT0 : T ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hT1; exact absurd hT1 (not_le.2 hp)
  have hsgn : val y < 0 ↔ T < 0 := by
    obtain ⟨e1, e2⟩ := abs_le.1 (h.trans hm)
    constructor
    · intro hn
      by_contra hc
      have hT : 0 < T := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hT0)
      rw [abs_of_pos hT] at e1
      have : (0 : ℝ) < 1 / 2 ^ 38 := by norm_num
      linarith only [e1, hn, hT]
    · intro hn
      rw [abs_of_neg hn] at e2
      linarith only [e2, hn]
  have hww : w < 2 ^ 63 ↔ 0 < T := by
    obtain ⟨s1, s2⟩ := sign_word fy h52
    constructor
    · intro hl
      have := s1 hl
      rcases lt_or_gt_of_ne hT0 with hn | hn
      · exact absurd (hsgn.2 hn) (not_lt.2 this.le)
      · exact hn
    · intro hT
      by_contra hc
      exact absurd (hsgn.1 (s2 (not_lt.1 hc))) (not_lt.2 hT.le)
  exact ⟨h52, hE, hE', habs, hy0, hsgn, hww, hy2, hd⟩

/-- The same within `2^-49·|T|`. -/
theorem yword {y : Binary64} (fy : Fin64 y) {T : ℝ} (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|)
    (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ 1 / 2 ^ 49 * |T|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
    922 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 ∧
    ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 ≤ 1124 ∧
    |val y| = wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) ∧
    val y ≠ 0 ∧ (val y < 0 ↔ T < 0) ∧ (ExecFloat.Binary.toNatBits y < 2 ^ 63 ↔ 0 < T) ∧
    |val y| ≤ 2 ^ 101 ∧ |(|T| - |val y|)| ≤ 1 / 2 ^ 49 * |T| :=
  ywordE fy (by norm_num) hT1 hT2 h

/-- The bounds of `∛x` (`2^-50 ≤ |T| ≤ 2^43`) are within those of `yword` and `fast_round`. -/
theorem wide_bounds {T : ℝ} (hT1 : (2 : ℝ) ^ (-50 : ℤ) ≤ |T|) (hT2 : |T| ≤ 2 ^ 43) :
    (2 : ℝ) ^ (-100 : ℤ) ≤ |T| ∧ |T| ≤ 2 ^ 100 :=
  ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hT1, hT2.trans (by norm_num)⟩

/-- **The fast path**: `y` and `T` lie strictly inside one cell of the 25-bit grid, when the word of
`y` is `W` words away from the grid and `δ·|T|` is below `W` words. -/
theorem fast_cellE {y : Binary64} (fy : Fin64 y) {T δ : ℝ} {W : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2 ^ 38)
    (hW : δ * (2 ^ 53 + 2 ^ 40) ≤ W) (hW1 : 1 ≤ W) (hW2 : W ≤ 2 ^ 15)
    (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|) (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ δ * |T|)
    (hL1 : W ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28)
    (hL2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 + W + 1 ≤ 2 ^ 28) :
    CellOf T y := by
  obtain ⟨h52, hE, -, habs, hy0, hsgn, -, hy2, hd⟩ := ywordE fy hδ hT1 hT2 h
  set a := ExecFloat.Binary.toNatBits y % 2 ^ 63
  set c := a / 2 ^ 28
  set L := a % 2 ^ 28
  have ha : a = c * 2 ^ 28 + L := by omega
  obtain ⟨hadd, hU⟩ := wordAbs_add (c * 2 ^ 28) L (by omega)
  rw [← ha] at hadd hU
  have hnext := wordAbs_next c
  have hlow : Mathri.F32.g25 (c - 896 * 2 ^ 24) = wordAbs (c * 2 ^ 28) := g25_word (by omega)
  have hup : Mathri.F32.g25 (c - 896 * 2 ^ 24 + 1) = wordAbs ((c + 1) * 2 ^ 28) := by
    rw [show c - 896 * 2 ^ 24 + 1 = (c + 1) - 896 * 2 ^ 24 by omega]; exact g25_word (by omega)
  set U := ulpW (c * 2 ^ 28)
  have hU0 : 0 < U := ulpW_pos _
  have hlt := wordAbs_lt_ulp a
  rw [hU] at hlt
  rw [habs] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hL1' : (W : ℝ) ≤ L := by exact_mod_cast hL1
  have hL2' : (L : ℝ) ≤ 2 ^ 28 - W - 1 := by
    have : ((L + W + 1 : ℕ) : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hL2
    push_cast at this; linarith only [this]
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  -- `δ·|T| < W·U`
  have hTU : δ * |T| < W * U := by
    have h1 : |T| * (1 - 1 / 2 ^ 38) ≤ wordAbs a := by
      have := mul_le_mul_of_nonneg_right hδ (abs_nonneg T)
      linarith only [d2, this]
    have h2 : |T| < (2 ^ 53 + 2 ^ 40) * U := by nlinarith only [h1, hlt, hU0, abs_nonneg T]
    have h3 := mul_lt_mul_of_pos_left h2 hδ0
    have h4 := mul_le_mul_of_nonneg_right hW hU0.le
    linarith only [h3, h4]
  have hmax : |val y| ≤ Mathri.F32.maxR := by
    rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]
    refine hy2.trans ?_
    rw [show (16777215 : ℝ) * 2 ^ (104 : ℤ) = 16777215 * 2 ^ 104 by norm_num]
    norm_num
  have hLU1 : W * U ≤ L * U := mul_le_mul_of_nonneg_right hL1' hU0.le
  have hLU2 : L * U ≤ (2 ^ 28 - W - 1) * U := mul_le_mul_of_nonneg_right hL2' hU0.le
  refine ⟨fy, hy0, hsgn, hmax, c - 896 * 2 ^ 24, ?_, ?_, ?_, ?_⟩
  · rw [hlow, habs, hadd]
    have := mul_le_mul_of_nonneg_right hW1' hU0.le
    linarith only [hLU1, hU0, this]
  · rw [hup, hnext, habs, hadd]
    have := mul_le_mul_of_nonneg_right hW1' hU0.le
    linarith only [hLU2, hU0, this]
  · rw [hlow]; linarith only [hLU1, d1, hTU, hadd, hU0]
  · rw [hup, hnext]; linarith only [hLU2, d2, hTU, hadd, hU0]

/-- The same within `2^-49·|T|` and 32 words. -/
theorem fast_cell {y : Binary64} (fy : Fin64 y) {T : ℝ}
    (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|) (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ 1 / 2 ^ 49 * |T|)
    (hL1 : 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28)
    (hL2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 2 ^ 28 - 33) : CellOf T y :=
  fast_cellE (W := 32) fy (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT1 hT2 h
    hL1 (by omega)

/-- **The fast path rounds `T`.** -/
theorem fast_round (m : Mode) {y : Binary64} (fy : Fin64 y) {T : ℝ}
    (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|) (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ 1 / 2 ^ 49 * |T|)
    (hL1 : 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28)
    (hL2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 2 ^ 28 - 33) :
    Mathri.F32.IsRound m T (rndM m y) :=
  (fast_cell fy hT1 hT2 h hL1 hL2).isRound m

end Mathri.Cbrt.F32
