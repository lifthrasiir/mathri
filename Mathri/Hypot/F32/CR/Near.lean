/-
The slow path of the `hypotf` kernel, assembled: near a binary32 midpoint above `2^-126`, `hkSlow`
returns a positive binary64 that rounds to binary32 as `h = √(x² + y²)` does.
-/
module

public import Mathri.Hypot.F32.CR.Mid

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000 in
/-- `s` is positive, and the midpoint is within an eighth of `√s`. -/
private theorem mid_sqrt {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ val (rF x y)) {m : ℝ}
    (hmr : |m - val (rF x y)| ≤ 2 * 2 ^ (-52 : ℤ) * val (rF x y)) :
    0 < val (sF x y) ∧ |m - Real.sqrt (val (sF x y))| ≤ Real.sqrt (val (sF x y)) / 8 := by
  obtain ⟨-, vr, -⟩ := rF_spec hx hy
  have hp := two_zpow_pos (-126)
  refine ⟨?_, ?_⟩
  · by_contra hs
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hs), roundAt_of_onGrid onGrid_zero] at vr
    linarith only [hr, vr, hp]
  · have hq := round_err (Real.sqrt (val (sF x y)))
    rw [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    refine mid_close (Real.sqrt_nonneg _) (hp.le.trans hr) ?_ hq ?_ ?_ hmr
    · rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-126 : ℤ) / 2 ^ 40 := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    · rw [one_div, ← zpow_natCast, ← zpow_neg,
        show (2 : ℝ) * 2 ^ (-52 : ℤ) = 2 ^ (-51 : ℤ) by
          rw [show (-51 : ℤ) = -52 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The slow path.** -/
theorem slow_round {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ val (rF x y))
    (ht : 2 ^ 28 - 2 ≤ ExecFloat.Binary.toNatBits (rF x y) % 2 ^ 29 ∧
      ExecFloat.Binary.toNatBits (rF x y) % 2 ^ 29 ≤ 2 ^ 28 + 2) :
    Fin64 (hkSlow (sqF x) (sqF y) (sF x y) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y)))) ∧
      0 < val (hkSlow (sqF x) (sqF y) (sF x y)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y)))) ∧
      Model.roundAt F32.fmt (norm (F32.val x) (F32.val y)) =
        Model.roundAt F32.fmt (val (hkSlow (sqF x) (sqF y) (sF x y)
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y))))) := by
  obtain ⟨fr, -, -⟩ := rF_spec hx hy
  have hh := rel_flip (Real.sqrt_nonneg _) (rF_err hx hy h0)
  obtain ⟨hs63, hE, -⟩ := word_normal fr hr
  obtain ⟨fm, fp, fn, ⟨j, f, hm, hj0, hj, hf⟩, pp, pn, hmr, hup, hdn⟩ := round_mid fr hr hh ht
  obtain ⟨hs0, hms⟩ := mid_sqrt hx hy hr hmr
  obtain ⟨b1, b2, b3⟩ := mb_toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y)))
    (by rw [toNat_ofNat_bits]; exact hs63)
  rw [toNat_ofNat_bits] at b1 b2 b3
  unfold hkSlow
  have hW : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rF x y))).toNat < wSub.toNat := by
    rw [toNat_ofNat_bits, show wSub.toNat = 0x3810000000000000 from rfl]; omega
  rw [ite_eq_right hW]
  dsimp only
  rw [b1, b2, b3, toNat_ofNat_bits, toNat_ofNat_bits]
  generalize hcc : decide (ExecFloat.Binary.toNatBits (sqF x) <
    ExecFloat.Binary.toNatBits (sqF y)) = cc
  obtain ⟨fsl, vsl⟩ := sl_spec hx hy cc (by rw [← hcc]; exact decide_eq_true_iff)
  have hm0 : 0 < val (ExecFloat.Binary.ofNatBits (midWord (rF x y)) : Binary64) := by
    rw [hm]; exact mul_pos (by exact_mod_cast hj0) (two_zpow_pos _)
  unfold midWord at fm fp fn pp pn hup hdn hm0
  obtain ⟨fe, ve, gap⟩ := e_spec hx hy fsl vsl fm hm hj0 hj hf hs0 hms
  have st := sign_test fe ve gap
  set v := F32.val x ^ 2 + F32.val y ^ 2 - val (ExecFloat.Binary.ofNatBits
    (ExecFloat.Binary.toNatBits (rF x y) / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) : Binary64) ^ 2 with hv
  rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
  · rw [ite_eq_right (fun h => hv0.ne (st.1.1 h)),
      ite_eq_right (fun h => absurd ((st.2 hv0.ne).1 h) (not_lt.2 hv0.le))]
    refine ⟨fn, pn, hdn ?_⟩
    rw [Real.sqrt_lt' hm0]; linarith only [hv0, hv]
  · rw [ite_eq_left (st.1.2 hv0)]
    refine ⟨fm, hm0, ?_⟩
    rw [Mathri.Hypot.norm, show F32.val x ^ 2 + F32.val y ^ 2 = val (ExecFloat.Binary.ofNatBits
      (ExecFloat.Binary.toNatBits (rF x y) / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) : Binary64) ^ 2 by
        linarith only [hv0, hv], Real.sqrt_sq hm0.le]
  · rw [ite_eq_right (fun h => hv0.ne' (st.1.1 h)), ite_eq_left ((st.2 hv0.ne').2 hv0)]
    refine ⟨fp, pp, hup ?_⟩
    rw [Real.lt_sqrt hm0.le]; linarith only [hv0, hv]

end Mathri.Hypot.F32
