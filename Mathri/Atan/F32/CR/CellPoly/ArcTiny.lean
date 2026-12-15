/-
The branches of the CellPoly `mathri_asinf_cr` and `mathri_acosf_cr`
(`Mathri.Atan.F32.CR.CellPoly.ArcFn`) outside the kernel:

* `asin_tiny`: `0 < |x| < 2^-12`. `y = x·(1 + 2^-26)` is exact in binary64, and it and `arcsin x`
  (within `|x|³/2` above `x`, `Mathri.Real.arcsin_tiny`) lie in the cell of the 25-bit grid just
  above `|x|`, so they round alike in every mode;
* `acos_pi`: `rnd(RN(π))` is the rounding of `π` in every mode;
* `abs_arcsin`, `arcAbs`, `arc_abs_bounds`: `|arcsin v| = arcsin |v|`, the binary32 `|x|` of the
  word `ax`, and `|x|` against `2^-12` and `1` by its word.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcFn
public import Mathri.F32.CellNeg
public import Mathri.F32.Directed
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.CellReal
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Real.ArcTiny
import Mathri.Atan.F32.AtanKer

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The binary32 of the word `ax = |ux|`: `|x|`. -/
theorem arcAbs {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
        |F32.val x| := by
  have e : (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [F32.ax_toNat, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  exact ⟨F32.abs_fin hx, F32.val_abs hx⟩

/-- `|arcsin v| = arcsin |v|`. -/
theorem abs_arcsin (v : ℝ) : |arcsin v| = arcsin |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.2 h)]
  · have : arcsin v < 0 := by
      by_contra hc; exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 h)
    rw [abs_of_neg h, abs_of_neg this, arcsin_neg]

/-- `|x|` from its word: at least `2^-12` from `0x39800000` on, below `1` under `0x3f800000`. -/
theorem arc_abs_bounds {x : Binary32} (hx : F32.Fin32 x) :
    (0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → 1 / 2 ^ 12 ≤ |F32.val x|) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 → |F32.val x| < 1) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 → |F32.val x| = 1) ∧
      (0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 → 1 < |F32.val x|) := by
  have c1 := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have c2 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  have w1 : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
  have w2 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  rw [w1] at c1
  rw [w2] at c2
  refine ⟨fun h => ?_, c2.1, c2.2.1, c2.2.2⟩
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x39800000 ∨
    0x39800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with e | e
  · exact (c1.2.1 e).ge
  · exact (c1.2.2 e).le

/-- The cell of the 25-bit grid just above a binary32 `|x|`: `|x|` is its lower end, and
the cell is at least `|x|/2^25` wide. -/
private theorem tiny_cell_up {x : Binary32} (hx : F32.Fin32 x) :
    ∃ (K : ℤ) (N : ℕ), -150 ≤ K ∧ N < 2 ^ 25 ∧ (K = -150 ∨ 2 ^ 24 ≤ N) ∧
      (N : ℝ) * 2 ^ K = |F32.val x| ∧ |F32.val x| ≤ 2 ^ 25 * 2 ^ K := by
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
    refine ⟨-150, 2 * F, le_rfl, by omega, Or.inl rfl, ?_, ?_⟩
    · rw [habs, show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num)]
      push_cast; ring
    · rw [habs, show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num)]
      have : (F : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF1.le
      have hp : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
      nlinarith only [this, hp]
  · have hv := Mathri.Atan.abs_of_word hx (by omega)
    rw [hE, hF] at hv
    refine ⟨(E : ℤ) - 151, 2 ^ 24 + 2 * F, by omega, by omega, Or.inr (by omega), ?_, ?_⟩
    · rw [hv, show ((E : ℤ) - 150) = ((E : ℤ) - 151) + 1 by ring, zpow_add₀ (by norm_num)]
      push_cast; ring
    · rw [hv, show ((E : ℤ) - 150) = ((E : ℤ) - 151) + 1 by ring, zpow_add₀ (by norm_num)]
      have : (F : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF1.le
      have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 151) := by positivity
      push_cast
      nlinarith only [this, hp]

/-- `1 + 2^-26`. -/
theorem arcTiny_val : Fin64 (f64w wArcTiny) ∧ val (f64w wArcTiny) = 1 + 1 / 2 ^ 26 := by
  obtain ⟨f, v⟩ := of_decodes (w := wArcTiny) (q := 1 + 1 / 2 ^ 26) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- **The tiny branch of `asinf`**: `0 < |x| < 2^-12`. -/
theorem asin_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (arcsin (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wArcTiny))) := by
  have hlt : |F32.val x| < 1 / 4096 := by
    have h := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 ht
    have hc : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rwa [hc] at h
  have htp : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨K, N, hK, hN, hKN, hlo, hw⟩ := tiny_cell_up hx
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hKN
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  have hup : ((N : ℝ) + 1) * 2 ^ K = |F32.val x| + 2 ^ K := by rw [← hlo]; ring
  -- the product, exact
  obtain ⟨fe, ve⟩ := extM_spec m hx
  obtain ⟨fc, vc⟩ := arcTiny_val
  obtain ⟨mm, e, hme, hm, he⟩ := F32.onGrid_val hx
  have hprod : val (extM m x) * val (f64w wArcTiny) = F32.val x * (1 + 1 / 2 ^ 26) := by rw [ve, vc]
  obtain ⟨fy, vy⟩ := mulM_exact m fe fc
    (by
      rw [hprod, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 26)]
      have : (1 : ℝ) / 4096 * (1 + 1 / 2 ^ 26) ≤ 2 ^ (1023 : ℤ) := by norm_num
      nlinarith only [this, hlt, htp])
    (by
      rw [hprod, hme]
      have e1 : (mm : ℝ) * 2 ^ e * (1 + 1 / 2 ^ 26) = ((mm * (2 ^ 26 + 1) : ℤ) : ℝ) * 2 ^ (e - 26) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; ring
      rw [e1]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have : |(2 : ℤ) ^ 26 + 1| = 2 ^ 26 + 1 := by norm_num
      rw [this]
      have : |mm| * (2 ^ 26 + 1) < 2 ^ 24 * 2 ^ 27 := by
        have := hm; nlinarith only [this, abs_nonneg mm]
      omega)
  set y := mul64M m (extM m x) (f64w wArcTiny)
  have hyv : val y = F32.val x * (1 + 1 / 2 ^ 26) := by rw [← hprod]; exact vy
  have hyabs : |val y| = |F32.val x| * (1 + 1 / 2 ^ 26) := by
    rw [hyv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 26)]
  -- `arcsin`
  have hat := Mathri.Real.arcsin_tiny htp hlt
  have hA : |arcsin (F32.val x)| = arcsin |F32.val x| := abs_arcsin _
  have hcube : |F32.val x| ^ 3 / 2 < 2 ^ K := by
    have h2 : |F32.val x| ^ 2 < 1 / 2 ^ 24 := by
      have := pow_lt_pow_left₀ hlt htp.le (by norm_num : (2 : ℕ) ≠ 0)
      linarith only [this, show ((1 : ℝ) / 4096) ^ 2 = 1 / 2 ^ 24 by norm_num]
    have e3 : |F32.val x| ^ 3 = |F32.val x| * |F32.val x| ^ 2 := by ring
    have := mul_lt_mul_of_pos_left h2 htp
    nlinarith only [this, e3, hw, hpK]
  have hneg : arcsin (F32.val x) < 0 ↔ F32.val x < 0 := by
    constructor
    · intro h; by_contra hc; exact absurd (arcsin_nonneg.2 (not_lt.1 hc)) (not_le.2 h)
    · intro h; by_contra hc; exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 h)
  refine F32.isRound_of_cell_signed m (Mathri.F32.cellIdx K N) fy
    (by rw [hyv]; exact mul_ne_zero h0 (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hyv, hneg]
    constructor
    · intro h
      by_contra hc; replace hc := not_lt.1 hc
      have : 0 ≤ F32.val x * (1 + 1 / 2 ^ 26) := mul_nonneg hc (by norm_num)
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h (by norm_num)
  · rw [hyabs, F32.maxR, F32.posMax_eq]
    have : (1 : ℝ) / 4096 * (1 + 1 / 2 ^ 26) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    nlinarith only [this, hlt, htp]
  · rw [g1, hyabs, hlo]
    nlinarith only [htp]
  · rw [g2, hyabs, hup]
    nlinarith only [hw, hpK, htp]
  · rw [g1, hA, hlo]; exact hat.1
  · rw [g2, hA, hup]; linarith only [hat.2, hcube]

/-- `RN(π)`. -/
theorem arcPi_val : Fin64 (f64w wArcPi) ∧
    val (f64w wArcPi) = 884279719003555 / 281474976710656 := by
  obtain ⟨f, v⟩ := of_decodes (w := wArcPi) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- `RN(π)` rounds like `π` in every mode: both lie in the cell `2157060021`. -/
theorem acos_pi (m : Mode) : F32.IsRound m π (rndM m (f64w wArcPi)) := by
  obtain ⟨f, v⟩ := arcPi_val
  have g1 : F32.g25 2157060021 = 26353589 / 8388608 := by
    rw [← g25Q_eq]; norm_num [g25Q]
  have g2 : F32.g25 (2157060021 + 1) = 13176795 / 4194304 := by
    rw [← g25Q_eq]; norm_num [g25Q]
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have hab : |π| = π := abs_of_pos pi_pos
  refine F32.isRound_of_cell_signed m 2157060021 f ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [v]; norm_num
  · rw [v]; constructor <;> intro h <;> [norm_num at h; linarith only [p1, h]]
  · rw [v, F32.maxR, F32.posMax_eq]; norm_num
  · rw [v, g1]; norm_num
  · rw [v, g2]; norm_num
  · rw [g1, hab]; linarith only [p1]
  · rw [g2, hab]; linarith only [p2]

end Mathri.Atan
