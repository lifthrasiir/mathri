/-
**Ziv's test of `atan2f_cr`**: with `r` within `12·2^-53·G` of `G ∈ [2^-60, 4]`, the binary64
products `r·(1 - 2^-47)` and `r·(1 + 2^-47)` lie below and above `G`, so their binary32 roundings
`lo`, `hi` enclose `RN(G)`: when they agree, `hi` is `RN(G)`.
-/
import Mathri.Atan2.F32.CR.Fn
import Mathri.Atan2.F32.Kernel
import Mathri.Atan.F32.Spec

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (f64w atB)

set_option exponentiation.threshold 2000

theorem wZlo_spec : Fin64 (f64w wZlo) ∧ val (f64w wZlo) = 1 - 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := wZlo) (q := 140737488355327 / 140737488355328) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem wZhi_spec : Fin64 (f64w wZhi) ∧ val (f64w wZhi) = 1 + 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := wZhi) (q := 140737488355329 / 140737488355328) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `r·c` for `c = 1 ± 2^-47`: finite, and within `u` (relative) and `η` of `val r · c`. -/
theorem zmul {r c : Binary64} (hr : Fin64 r) (hc : Fin64 c) {cv : ℝ} (hcv : val c = cv)
    (hc0 : 0 < cv) (hc2 : cv ≤ 2) (hr0 : 0 ≤ val r) (hr5 : val r ≤ 5) :
    Fin64 (r * c) ∧ val r * cv - (u * (val r * cv) + η) ≤ val (r * c) ∧
      val (r * c) ≤ val r * cv + (u * (val r * cv) + η) := by
  have hp0 : 0 ≤ val r * cv := mul_nonneg hr0 hc0.le
  have hf : Fin64 (r * c) := mul_fin hr hc (by
    rw [hcv, abs_of_nonneg hp0]
    have : val r * cv ≤ 5 * 2 := mul_le_mul hr5 hc2 hc0.le (by norm_num)
    linarith only [this, show (10 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have he := roundAt_err (val r * cv)
  rw [← hcv, ← mul_val hf, hcv, abs_of_nonneg hp0] at he
  rw [abs_le] at he
  exact ⟨hf, by linarith only [he.1], by linarith only [he.2]⟩

/-- **The sandwich**: `RN(lo) ≤ RN(G) ≤ RN(hi)`. -/
theorem ziv_sand {r : Binary64} (hr : Fin64 r) {G : ℝ} (hG0 : 1 / 2 ^ 60 ≤ G) (hG4 : G ≤ 4)
    (he : |val r - G| ≤ atB G) :
    F32.Fin32 (rndF (r * f64w wZlo)) ∧ F32.Fin32 (rndF (r * f64w wZhi)) ∧
      F32.val (rndF (r * f64w wZlo)) ≤ Model.roundAt F32.fmt G ∧
      Model.roundAt F32.fmt G ≤ F32.val (rndF (r * f64w wZhi)) := by
  obtain ⟨fL, vL⟩ := wZlo_spec
  obtain ⟨fH, vH⟩ := wZhi_spec
  have he' := abs_le.1 he
  unfold atB at he'
  have hr0 : 0 ≤ val r := by linarith only [he'.1, hG0]
  have hr5 : val r ≤ 5 := by linarith only [he'.2, hG4]
  obtain ⟨mL, lL, uL⟩ := zmul hr fL vL (by norm_num) (by norm_num) hr0 hr5
  obtain ⟨mH, lH, uH⟩ := zmul hr fH vH (by norm_num) (by norm_num) hr0 hr5
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at lL uL lH uH
  -- below and above `G`
  have hlo : val (r * f64w wZlo) ≤ G := by
    linarith only [uL, he'.2, hη, hG0]
  have hhi : G ≤ val (r * f64w wZhi) := by
    linarith only [lH, he'.1, hη, hG0]
  have hlo0 : 0 ≤ val (r * f64w wZlo) := by linarith only [lL, he'.1, hG0, hη]
  have hhi5 : val (r * f64w wZhi) ≤ 6 := by linarith only [uH, hr5, hη]
  obtain ⟨zL, zLv⟩ := rnd_spec mL (by
    rw [abs_of_nonneg hlo0]; linarith only [hlo, hG4, show (4 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  obtain ⟨zH, zHv⟩ := rnd_spec mH (by
    rw [abs_of_nonneg (by linarith only [hhi, hG0])]
    linarith only [hhi5, show (6 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  exact ⟨zL, zH, zLv ▸ Model.roundAt_mono _ hlo, zHv ▸ Model.roundAt_mono _ hhi⟩

/-- Equal words, equal values. -/
theorem val_of_word_eq {p q : Binary32}
    (h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits p)) ^^^
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q))).toNat < (1#32).toNat) : p = q := by
  have hp := Mathri.Atan.bits32_lt p
  have hq := Mathri.Atan.bits32_lt q
  have h0 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits p)) ^^^
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q)) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat] at h ⊢; omega
  have hw : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits p) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q) := by
    rwa [BitVec.xor_eq_zero_iff] at h0
  have hn := congrArg BitVec.toNat hw
  simp only [BitVec.toNat_ofNat] at hn
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hn
  rw [← ExecFloat.Binary.ofNatBits_toNatBits p, ← ExecFloat.Binary.ofNatBits_toNatBits q]
  exact congrArg _ hn

/-- **Ziv's test passes**: `hi` is `RN(G)`. -/
theorem ziv_pass {r : Binary64} (hr : Fin64 r) {G : ℝ} (hG0 : 1 / 2 ^ 60 ≤ G) (hG4 : G ≤ 4)
    (he : |val r - G| ≤ atB G)
    (h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZhi)))) ^^^
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZlo))))).toNat < (1#32).toNat) :
    F32.Fin32 (rndF (r * f64w wZhi)) ∧
      F32.val (rndF (r * f64w wZhi)) = Model.roundAt F32.fmt G := by
  obtain ⟨-, zH, l, u'⟩ := ziv_sand hr hG0 hG4 he
  have e := val_of_word_eq h
  rw [← e] at l
  exact ⟨zH, le_antisymm l u'⟩

end Mathri.Atan2
