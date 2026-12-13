/-
**Correct rounding of `hypotf`.** The kernel `hkF` returns a binary64 that rounds to binary32 as
`h = √(x² + y²)` does (`hk_round`); converted to binary32 it is `RN(h)` below the overflow threshold
and `+∞` from it up (`crKer_spec`), and the whole function keeps `HypotSpec32CR` (`hypotfCR_spec`).
-/
module

public import Mathri.Hypot.F32.CR.Near

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 zero32)

/-- The binary32 kernel: `|x|`, `|y|` to binary64, `hkF`, and back. -/
def crKer (x y : Binary32) : Binary32 := rndF (hkF (X64 x) (X64 y))

/-- `hypotf`, correctly rounded. -/
def hypotfCR : Binary32 → Binary32 → Binary32 := hShell crKer

set_option maxRecDepth 8000 in
/-- `r` is positive and normal. -/
private theorem r_ge {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (rF x y) := by
  obtain ⟨-, vs⟩ := sF_spec hx hy
  obtain ⟨-, vr, -⟩ := rF_spec hx hy
  have g1 : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
    simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
    simpa using onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
  have hs : (2 : ℝ) ^ (-298 : ℤ) ≤ val (sF x y) := by
    rw [vs, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt (norm2_ge hx hy h0)
  have hq : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sqrt (val (sF x y)) := by
    rw [show (2 : ℝ) ^ (-149 : ℤ) = Real.sqrt (((2 : ℝ) ^ (-149 : ℤ)) ^ 2) from
      (Real.sqrt_sq (two_zpow_pos _).le).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact hs
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ val (rF x y) := by
    rw [vr, ← roundAt_of_onGrid g2]; exact Model.roundAt_mono fmt hq
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this

set_option maxRecDepth 8000 in
/-- **The kernel rounds as `h`.** -/
private theorem hk_round {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    Fin64 (hkF (X64 x) (X64 y)) ∧ 0 ≤ val (hkF (X64 x) (X64 y)) ∧
      Model.roundAt F32.fmt (norm (F32.val x) (F32.val y)) =
        Model.roundAt F32.fmt (val (hkF (X64 x) (X64 y))) := by
  obtain ⟨fr, -, r0⟩ := rF_spec hx hy
  obtain ⟨hw63, hw52, hwv⟩ := pos_word fr (r_ge hx hy h0)
  have e : hkF (X64 x) (X64 y) =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y)) + wNear) &&&
          0x1fffffff#64).toNat < (5#64).toNat then
        hkSlow (sqF x) (sqF y) (sF x y) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y)))
      else rF x y := by
    unfold hkF
    dsimp only
    rw [toNat_ofNat_bits, ExecFloat.Binary.ofNatBits_toNatBits]; rfl
  rw [e]
  simp only [near_iff, toNat_ofNat_bits]
  by_cases hr : (2 : ℝ) ^ (-126 : ℤ) ≤ val (rF x y)
  · split_ifs with hn
    · obtain ⟨f1, p1, v1⟩ := slow_round hx hy h0 hr hn
      exact ⟨f1, p1.le, v1⟩
    · exact ⟨fr, r0, round_fast fr hr (rel_flip (Real.sqrt_nonneg _) (rF_err hx hy h0)) hn⟩
  · have ht := round_tiny hx hy h0 (not_le.1 hr)
    split_ifs
    · -- the slow path returns `r` below `2^-126`
      have hW : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y))).toNat < wSub.toNat := by
        rw [toNat_ofNat_bits, show wSub.toNat = 0x3810000000000000 from rfl]
        by_contra hc
        have hb := (wordAbs_bounds 0x3810000000000000).1
        have hle : wordAbs 0x3810000000000000 ≤ val (rF x y) := by
          rw [hwv]
          rcases eq_or_lt_of_le (not_lt.1 hc) with h | h
          · rw [h]
          · exact (wordAbs_lt (by norm_num) h).le
        refine hr (le_trans ?_ (hb.trans hle))
        norm_num
      unfold hkSlow
      rw [ite_eq_left hW, toNat_ofNat_bits, ExecFloat.Binary.ofNatBits_toNatBits]
      exact ⟨fr, r0, ht⟩
    · exact ⟨fr, r0, ht⟩

/-- The overflow threshold as a numeral. -/
private theorem ovf32_eq : ovf32 = 340282356779733661637539395458142568448 := by
  rw [ovf32_def]; norm_num

/-- **The binary32 kernel** on finite inputs not both zero. -/
private theorem crKer_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    (norm (F32.val x) (F32.val y) < ovf32 →
      F32.Fin32 (crKer x y) ∧
        F32.val (crKer x y) = Model.roundAt F32.fmt (norm (F32.val x) (F32.val y))) ∧
    (ovf32 ≤ norm (F32.val x) (F32.val y) → crKer x y = inf32) := by
  obtain ⟨fz, z0, hz⟩ := hk_round hx hy h0
  have hh0 : 0 ≤ norm (F32.val x) (F32.val y) := Real.sqrt_nonneg _
  rw [ovf32_eq]
  unfold crKer
  generalize hkF (X64 x) (X64 y) = z at fz z0 hz
  generalize norm (F32.val x) (F32.val y) = h at hz hh0
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · by_cases hzl : val z < 340282356779733661637539395458142568448
    · obtain ⟨f1, v1⟩ := rnd_spec_ovf fz z0 hzl
      exact ⟨f1, v1.trans hz.symm⟩
    · exfalso
      have h1 := round32_le_max hh0 hl
      rw [hz] at h1
      exact round32_gt_max (not_lt.1 hzl) ((le_abs_self _).trans h1)
  · by_cases hzl : val z < 340282356779733661637539395458142568448
    · exfalso
      have h1 := round32_le_max z0 hzl
      rw [← hz] at h1
      exact round32_gt_max hl ((le_abs_self _).trans h1)
    · exact rnd_inf fz (not_lt.1 hzl)

set_option maxRecDepth 8000 in
/-- The kernel at two zeros. -/
private theorem crKer_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x = 0)
    (hy0 : F32.val y = 0) : crKer x y = zero32 := by
  unfold crKer X64
  rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
  decide

/-- **`hypotf` is correctly rounded.** -/
theorem hypotfCR_spec : HypotSpec32CR hypotfCR := by
  refine ⟨fun x y hx hy hl => ?_, fun x y hx hy hl => ?_, hShell_ends fun _ _ => crKer_zero⟩
  · rw [hypotfCR, hShell_fin _ hx hy]
    by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2
    · exact (crKer_spec hx hy h0).1 hl
    · have hx0 : F32.val x = 0 := by nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      have hy0 : F32.val y = 0 := by nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      rw [crKer_zero hx hy hx0 hy0, Mathri.Hypot.norm, hx0, hy0]
      have h' : ExecFloat.Binary.toRat? (zero32 : Binary32) = some 0 := by decide +kernel
      have hz := ExecFloat.Binary.toReal_of_toRat?_eq_some h'
      refine ⟨by decide, ?_⟩
      norm_num
      simpa using hz
  · rw [hypotfCR, hShell_fin _ hx hy]
    by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2
    · exact (crKer_spec hx hy h0).2 hl
    · exfalso
      have : F32.val x ^ 2 + F32.val y ^ 2 = 0 := by
        nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      rw [Mathri.Hypot.norm, this, Real.sqrt_zero, ovf32_eq] at hl
      norm_num at hl

end Mathri.Hypot.F32
