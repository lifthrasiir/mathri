/-
The ends of the binary32 `atan2pi` programs (`atan2pif_in`) from a binary64 `z` that represents
`v > 0`: `z = v` on the grid of binary32 (`tailM_exact`), or `z` in the same open cell of the
25-bit grid as `v` (`sameCell_enclX`). Below `2^-150`, where `RN32(z) = 0`, `tailF` gives
`[+0, 2^-149]` (`tailF_zero`).
-/
module

public import Mathri.Atanpi.F32.Atan2Cell
public import Mathri.F32.EndsX
public import Mathri.F32.EndsM
import Mathri.F32.CellIn
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Cvt
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem tailF_nearest (v : Binary64) : F32.tailF v = F32.tailFM .nearest v := rfl

set_option maxRecDepth 8000 in
/-- **Below `2^-150`**: a positive `v` that rounds to binary32 zero has the ends `[+0, 2^-149]`. -/
theorem tailF_zero {v : Binary64} (hv : Fin64 v) (h0 : 0 < val v) (hc : F32.Fin32 (rndF v))
    (hcv : F32.val (rndF v) = Model.roundAt F32.fmt (val v)) (hc0 : F32.val (rndF v) = 0) :
    F32.tailF v = (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 1, ()) := by
  have hws := rnd_bits_pos hv h0
  have hw0 : ExecFloat.Binary.toNatBits (rndF v) = 0 := by
    by_contra h
    exact (F32.val_word_sign _ hc).2.2.1 (by omega) hc0
  unfold F32.tailF
  dsimp only
  obtain ⟨fe, ve⟩ := F32.sub_rn_exact hv hc hcv
  obtain ⟨s0, -, sn⟩ := F32.signW_word fe
  rw [ve, hc0, sub_zero] at s0 sn
  set c := rndF v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF c)) with hwe
  obtain ⟨-, tp, -⟩ := F64.steps we _ (F64.and_mask we)
  have hz : ¬ we &&& 0x7fffffffffffffff#64 = 0 := fun h => by linarith only [s0 h, h0]
  have hlt : we < 0x8000000000000000#64 := by
    by_contra h; linarith only [sn hz h, h0]
  have hw := F32.bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, -⟩ := F32.neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, -⟩ := F32.neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 p0
  obtain ⟨d0, u1⟩ := tp hz hlt
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  rw [u1, d0, e0, e1, n0 (by omega), p0 (by omega), sub_zero, hw0]
  rfl

/-- A positive binary32 is at least `2^-149`. -/
theorem pos_ge149 {z : ℝ} (hz : F32.OnGrid z) (h0 : 0 < z) : (2 : ℝ) ^ (-149 : ℤ) ≤ z := by
  obtain ⟨m, e, rfl, -, he⟩ := hz
  have hm0 : (0 : ℝ) < m := by
    by_contra h; push Not at h
    have : (m : ℝ) * 2 ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith only [this, h0]
  have hm1 : (1 : ℝ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    exact_mod_cast this
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right hm1 (by positivity)

set_option maxRecDepth 8000 in
/-- `[+0, 2^-149]` encloses `f ∈ (0, 2^-149)` strictly. -/
theorem enclX_zero1 {f : ℝ} (hf0 : 0 < f) (hf1 : f < 2 ^ (-149 : ℤ)) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) f := by
  have f0 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) := F32.fin_of_word (by norm_num)
  have f1 : F32.Fin32 (ExecFloat.Binary.ofNatBits 1 : Binary32) := F32.fin_of_word (by norm_num)
  have v0 : F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
    have := (F32.val_word_sign _ f0).2.2.2
    rw [F32.bits_lt32 0 (by norm_num)] at this; exact this (by norm_num)
  have v1 : F32.val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
    rw [F32.val_eq_wordVal f1 (by rw [F32.bits_lt32 _ (by norm_num)]; norm_num),
      F32.bits_lt32 _ (by norm_num)]
    unfold F32.wordVal F32.wordAbs32
    norm_num
  have he : F32.Encl (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) f := by
    refine ⟨.inr ⟨f0, by rw [v0]; exact hf0.le⟩, .inr ⟨f1, by rw [v1]; exact hf1.le⟩,
      fun z hz hlo hhi => ?_⟩
    rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ f0) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ f1) (by decide)
    rw [v0] at hlo; rw [v1] at hhi
    exact absurd (pos_ge149 (F32.onGrid_val hz) hlo) (not_le.2 hhi)
  exact F32.enclX_of he (F32.encl_ne he (.inr ⟨f0, by rw [v0]; exact hf0⟩)
    (.inr ⟨f1, by rw [v1]; exact hf1⟩)) (fun _ _ _ => by decide) (fun h => absurd h (not_lt.2 hf0.le))

/-- `g25 1 = 2^-150`. -/
theorem g25_one : F32.g25 1 = 2 ^ (-150 : ℤ) := by unfold F32.g25; norm_num

/-- **The ends from a representative in the cell of `v`.** -/
theorem sameCell_enclX {z : Binary64} (hz : Fin64 z) {v : ℝ} (hv0 : 0 < v) (hz2 : val z ≤ 2)
    (h : SameCell v (val z)) : F32.EnclX (F32.tailF z).1 (F32.tailF z).2.1 v := by
  obtain ⟨n, a1, a2, b1, b2⟩ := h
  have hz0 : 0 < val z := by
    have : 0 ≤ F32.g25 n := by rw [← g25_zero]; exact g25_mono.monotone (Nat.zero_le _)
    linarith only [this, b1]
  obtain ⟨hc, hcv⟩ := rnd_spec hz (by
    rw [abs_of_pos hz0]; exact hz2.trans (by norm_num))
  by_cases hc0 : F32.val (rndF z) = 0
  · -- `z ≤ 2^-150`: the cell `(0, 2^-150)`
    have hz150 : val z ≤ 2 ^ (-150 : ℤ) := by
      by_contra h; push Not at h
      exact F32.rn_ne_zero (by rwa [abs_of_pos hz0]) (hcv ▸ hc0)
    have hn : n = 0 := by
      by_contra hn
      have : F32.g25 1 ≤ F32.g25 n := g25_mono.monotone (by omega)
      rw [g25_one] at this; linarith only [this, b1, hz150]
    subst hn
    rw [tailF_zero hz hz0 hc hcv hc0]
    refine enclX_zero1 hv0 (lt_trans a2 ?_)
    rw [zero_add, g25_one]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  · rw [tailF_nearest]
    refine F32.tailM_enclX_gap .nearest hz hc hcv hc0 ?_ (F32.gap_of_cell a1 a2 b1 b2)
    have g2 : F32.OnGrid 2 := ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
    have g0 : F32.OnGrid 0 := F32.onGrid_zero
    have r1 : Model.roundAt F32.fmt (val z) ≤ 2 := by
      rw [← F32.roundAt_of_onGrid g2]; exact Model.roundAt_mono _ hz2
    have r0 : 0 ≤ Model.roundAt F32.fmt (val z) := by
      rw [← F32.roundAt_of_onGrid g0]; exact Model.roundAt_mono _ hz0.le
    show |val z - F32.val (rndF z)| ≤ _
    rw [hcv, abs_le]
    constructor <;> linarith only [r0, r1, hz0, hz2, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]

/-- **The ends of an exact `v`** on the binary32 grid. -/
theorem exact_enclX {z : Binary64} (hz : Fin64 z) (hz0 : 0 < val z) (hz2 : val z ≤ 2)
    (hg : F32.OnGrid (val z)) : F32.EnclX (F32.tailF z).1 (F32.tailF z).2.1 (val z) := by
  obtain ⟨hc, hcv⟩ := rnd_spec hz (by rw [abs_of_pos hz0]; exact hz2.trans (by norm_num))
  rw [tailF_nearest]
  refine F32.tailM_exact .nearest hz hc hcv hg ?_
  have hr : Model.roundAt F32.fmt (val z) = val z := F32.roundAt_of_onGrid hg
  show |val z - F32.val (rndF z)| ≤ _
  rw [hcv, hr, sub_self, abs_zero]; positivity

end Mathri.Atanpi
