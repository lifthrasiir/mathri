/-
The branches of `mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Fn`) outside the kernel:

* `acp_tiny`: `0 < |x| < 2^-12`. `y = x·(1 - 2^-26)` is exact in binary64, and it and `arctan x`
  (within `|x|³/2` of `x`, `Mathri.Real.arctan_tiny`) lie in the cell of the 25-bit grid just
  below `|x|`, so they round alike in every mode;
* `acp_zero`: `±0` gives itself;
* `acp_pi2`: `rnd(±RN(π/2))` is the rounding of `±π/2` in every mode.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn
public import Mathri.F32.CellNeg
public import Mathri.F32.Directed
public import Mathri.F32.Special
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.CellReal
import Mathri.F32.Grid
import Mathri.F64.ModeRound
import Mathri.Real.ArcTiny
import Mathri.Atan.F32.AtanKer

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The cell of the 25-bit grid just below a binary32 `0 < t < 2^-12` (by its word `u`): `t` is
its upper end, and the cell is at least `t/2^25` wide. -/
private theorem tiny_cell {x : Binary32} (hx : F32.Fin32 x)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0) :
    ∃ (K : ℤ) (N : ℕ), -150 ≤ K ∧ N < 2 ^ 25 ∧ (K = -150 ∨ 2 ^ 24 ≤ N) ∧
      ((N : ℝ) + 1) * 2 ^ K = |F32.val x| ∧ |F32.val x| ≤ 2 ^ 25 * 2 ^ K := by
  obtain ⟨E, hE⟩ : ∃ E, ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = E := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, ExecFloat.Binary.toNatBits x % 2 ^ 23 = F := ⟨_, rfl⟩
  have hF1 : F < 2 ^ 23 := by omega
  by_cases hE0 : E = 0
  · -- subnormal: `|x| = 2F·2^-150`
    have hv := F32.val_of_word_sub x (by omega)
    have habs : |F32.val x| = (F : ℝ) * 2 ^ (-149 : ℤ) := by
      rw [hv, abs_mul, abs_mul]
      have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
        split_ifs <;> simp
      rw [hs, one_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity), hF]
    have hFp : 1 ≤ F := by omega
    refine ⟨-150, 2 * F - 1, le_rfl, by omega, Or.inl rfl, ?_, ?_⟩
    · rw [habs, show ((2 * F - 1 : ℕ) : ℝ) + 1 = 2 * F by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
      rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num)]; ring
    · rw [habs, show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num)]
      have : (F : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF1.le
      have hp : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
      nlinarith only [this, hp]
  · have hv := Mathri.Atan.abs_of_word hx (by omega)
    rw [hE, hF] at hv
    by_cases hF0 : F = 0 ∧ E = 1
    · -- `2^-126`: the subnormal spacing below it
      obtain ⟨rfl, rfl⟩ := hF0
      refine ⟨-150, 2 ^ 24 - 1, le_rfl, by norm_num, Or.inl rfl, ?_, ?_⟩
      · rw [hv]; norm_num
      · rw [hv]; norm_num
    · by_cases hF0' : F = 0
      · -- `2^(E-127)`, `E ≥ 2`: the spacing of the binade below
        have hE2 : 2 ≤ E := by omega
        refine ⟨(E : ℤ) - 152, 2 ^ 25 - 1, by omega, by norm_num, Or.inr (by norm_num), ?_, ?_⟩
        · rw [hv, hF0', show ((E : ℤ) - 150) = ((E : ℤ) - 152) + 2 by ring,
            zpow_add₀ (by norm_num)]
          norm_num; ring
        · rw [hv, hF0', show ((E : ℤ) - 150) = ((E : ℤ) - 152) + 2 by ring,
            zpow_add₀ (by norm_num)]
          norm_num
          have : (0 : ℝ) < 2 ^ ((E : ℤ) - 152) := by positivity
          nlinarith only [this]
      · refine ⟨(E : ℤ) - 151, 2 ^ 24 + 2 * F - 1, by omega, by omega, Or.inr (by omega), ?_, ?_⟩
        · rw [hv, show ((2 ^ 24 + 2 * F - 1 : ℕ) : ℝ) + 1 = 2 * (2 ^ 23 + F) by
            rw [Nat.cast_sub (by omega)]; push_cast; ring,
            show ((E : ℤ) - 150) = ((E : ℤ) - 151) + 1 by ring, zpow_add₀ (by norm_num)]
          push_cast; ring
        · rw [hv, show ((E : ℤ) - 150) = ((E : ℤ) - 151) + 1 by ring, zpow_add₀ (by norm_num)]
          have : (F : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF1.le
          have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 151) := by positivity
          push_cast
          nlinarith only [this, hp]

/-- `1 - 2^-26`. -/
theorem acpTiny_val : Fin64 (f64w wACPTiny) ∧ val (f64w wACPTiny) = 1 - 1 / 2 ^ 26 := by
  obtain ⟨f, v⟩ := of_decodes (w := wACPTiny) (q := 1 - 1 / 2 ^ 26) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- `|arctan v| = arctan |v|`. -/
private theorem abs_arctan (v : ℝ) : |arctan v| = arctan |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_neg h, abs_of_neg (arctan_lt_zero.2 h), arctan_neg]

/-- **The tiny branch**: `0 < |x| < 2^-12`. -/
theorem acp_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (arctan (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wACPTiny))) := by
  have hu0 := F32.word_nonzero hx h0
  have hlt : |F32.val x| < 1 / 4096 := by
    have h := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 ht
    have hc : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rwa [hc] at h
  have htp : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨K, N, hK, hN, hKN, hup, hw⟩ := tiny_cell hx hu0
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hKN
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  -- the product, exact
  obtain ⟨fe, ve⟩ := extM_spec m hx
  obtain ⟨fc, vc⟩ := acpTiny_val
  obtain ⟨mm, e, hme, hm, he⟩ := F32.onGrid_val hx
  have hprod : val (extM m x) * val (f64w wACPTiny) = F32.val x * (1 - 1 / 2 ^ 26) := by rw [ve, vc]
  obtain ⟨fy, vy⟩ := mulM_exact m fe fc
    (by
      rw [hprod, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 26)]
      have : (1 : ℝ) / 4096 * (1 - 1 / 2 ^ 26) ≤ 2 ^ (1023 : ℤ) := by norm_num
      nlinarith only [this, hlt, htp])
    (by
      rw [hprod, hme]
      have e1 : (mm : ℝ) * 2 ^ e * (1 - 1 / 2 ^ 26) = ((mm * (2 ^ 26 - 1) : ℤ) : ℝ) * 2 ^ (e - 26) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; ring
      rw [e1]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have : |(2 : ℤ) ^ 26 - 1| = 2 ^ 26 - 1 := by norm_num
      rw [this]
      have : |mm| * (2 ^ 26 - 1) < 2 ^ 24 * 2 ^ 26 := by
        have := hm; nlinarith only [this, abs_nonneg mm]
      omega)
  set y := mul64M m (extM m x) (f64w wACPTiny)
  have hyv : val y = F32.val x * (1 - 1 / 2 ^ 26) := by rw [← hprod]; exact vy
  have hyabs : |val y| = |F32.val x| * (1 - 1 / 2 ^ 26) := by
    rw [hyv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 26)]
  -- `arctan`
  have hat := Mathri.Real.arctan_tiny htp hlt
  have hA : |arctan (F32.val x)| = arctan |F32.val x| := abs_arctan _
  have hcube : |F32.val x| ^ 3 / 2 < 2 ^ K := by
    have h2 : |F32.val x| ^ 2 < 1 / 2 ^ 24 := by
      have := pow_lt_pow_left₀ hlt htp.le (by norm_num : (2 : ℕ) ≠ 0)
      linarith only [this, show ((1 : ℝ) / 4096) ^ 2 = 1 / 2 ^ 24 by norm_num]
    have e3 : |F32.val x| ^ 3 = |F32.val x| * |F32.val x| ^ 2 := by ring
    have := mul_lt_mul_of_pos_left h2 htp
    nlinarith only [this, e3, hw, hpK]
  refine F32.isRound_of_cell_signed m (Mathri.F32.cellIdx K N) fy
    (by rw [hyv]; exact mul_ne_zero h0 (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hyv]
    constructor
    · intro h
      have : F32.val x < 0 := by
        by_contra hc; push Not at hc
        have : 0 ≤ F32.val x * (1 - 1 / 2 ^ 26) := mul_nonneg hc (by norm_num)
        linarith only [this, h]
      exact arctan_lt_zero.2 this
    · intro h
      have hx0 : F32.val x < 0 := arctan_lt_zero.1 h
      exact mul_neg_of_neg_of_pos hx0 (by norm_num)
  · rw [hyabs, F32.maxR, F32.posMax_eq]
    have : (1 : ℝ) / 4096 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    nlinarith only [this, hlt, htp]
  · rw [g1, hyabs]
    have : (N : ℝ) * 2 ^ K = ((N : ℝ) + 1) * 2 ^ K - 2 ^ K := by ring
    rw [this, hup]
    nlinarith only [hw, hpK, htp]
  · rw [g2, hyabs, hup]
    nlinarith only [htp]
  · rw [g1, hA]
    have : (N : ℝ) * 2 ^ K = ((N : ℝ) + 1) * 2 ^ K - 2 ^ K := by ring
    rw [this, hup]
    linarith only [hat.1, hcube]
  · rw [g2, hA, hup]; exact hat.2

/-- `RN(π/2)`. -/
theorem acpPi2_val : Fin64 (f64w wACPPi2) ∧
    val (f64w wACPPi2) = 884279719003555 / 562949953421312 := by
  obtain ⟨f, v⟩ := of_decodes (w := wACPPi2) (q := 884279719003555 / 562949953421312)
    (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- `±RN(π/2)` rounds like `±π/2` in every mode: both lie in the cell `0x7f921fb5`. -/
theorem acp_pi2 (m : Mode) (neg : Bool) :
    F32.IsRound m (if neg then -(π / 2) else π / 2)
      (rndM m (if neg then -f64w wACPPi2 else f64w wACPPi2)) := by
  obtain ⟨f, v⟩ := acpPi2_val
  have g1 : F32.g25 2140282805 = 26353589 / 16777216 := by
    rw [← g25Q_eq]; norm_num [g25Q]
  have g2 : F32.g25 (2140282805 + 1) = 13176795 / 8388608 := by
    rw [← g25Q_eq]; norm_num [g25Q]
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have hab : |if neg then -(π / 2) else π / 2| = π / 2 := by
    split_ifs
    · rw [abs_neg]; exact abs_of_pos (by linarith only [p1])
    · exact abs_of_pos (by linarith only [p1])
  have hc1 : F32.g25 2140282805 < |if neg then -(π / 2) else π / 2| := by
    rw [g1, hab]; linarith only [p1]
  have hc2 : |if neg then -(π / 2) else π / 2| < F32.g25 (2140282805 + 1) := by
    rw [g2, hab]; linarith only [p2]
  have fa : Fin64 (if neg then -f64w wACPPi2 else f64w wACPPi2) := by
    split_ifs
    · exact neg_fin f
    · exact f
  have va : |val (if neg then -f64w wACPPi2 else f64w wACPPi2)| = 884279719003555 / 562949953421312 := by
    split_ifs
    · rw [val_neg f, abs_neg, v]; norm_num
    · rw [v]; norm_num
  refine F32.isRound_of_cell_signed m 2140282805 fa ?_ ?_ ?_ ?_ ?_ hc1 hc2
  · intro h; rw [h, abs_zero] at va; norm_num at va
  · split_ifs
    · rw [val_neg f, v]; constructor <;> intro _ <;> [linarith only [p1]; norm_num]
    · rw [v]; constructor <;> intro h <;> [norm_num at h; linarith only [p1, h]]
  · rw [va, F32.maxR, F32.posMax_eq]; norm_num
  · rw [va, g1]; norm_num
  · rw [va, g2]; norm_num

end Mathri.Atan
