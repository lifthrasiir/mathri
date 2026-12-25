/-
A binary64 value within `2·2^-53·|F|` of `F`, rounded once to binary32, under the statements of
`Mathri.Special.F32.WideTMD`: it is `RN(F)` (`rnd_cr`), and it has the facts that the interval shell
`Mathri.F32.absInShell` needs (`wideMain`). With them, `RN` near 1 (`round_one`), the enclosures by two
neighbours (`enclX_open`) and past the largest finite value (`enclX_big`).
-/
module

public import Mathri.Special.F32.WideTMD
public import Mathri.F32.InShellSpec
public import Mathri.F64.Cvt
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.EndsX

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.F32

open Mathri.F64 (Fin64 rndF rnd_spec_ovf rnd_spec_max)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1` in binary32. -/
theorem one_spec : Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩

/-- `RN` of a value just above 1. -/
theorem round_one {z : ℝ} (h0 : 1 ≤ z) (h1 : z ≤ 1 + 1 / 2 ^ 26) : Model.roundAt fmt z = 1 := by
  obtain ⟨o1, o2⟩ := one_spec
  have g1 := onGrid_val o1
  rw [o2] at g1
  obtain ⟨n1, n2⟩ := of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by decide +kernel)
  push_cast at n2
  have hN := next_spec o1 (by rw [o2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  have h2 := Model.roundAt_mono fmt h0
  rw [roundAt_of_onGrid g1] at h2
  have h3 := round_nearest g1 z
  rw [abs_sub_comm 1 z, abs_of_nonneg (by linarith only [h0] : 0 ≤ z - 1)] at h3
  have h4 := (abs_le.1 h3).2
  obtain ⟨y, fy, vy⟩ := exists_of_grid (onGrid_roundAt z) (by
    rw [abs_of_nonneg (by linarith only [h2])]
    refine le_trans (by linarith only [h4, h1] : _ ≤ (2 : ℝ)) ?_
    rw [maxR, posMax_eq]; norm_num)
  by_contra hne
  have h5 : 1 < Model.roundAt fmt z := lt_of_le_of_ne h2 (Ne.symm hne)
  have h6 := (hN.2 y fy (by rw [o2, vy]; exact h5)).2
  change val (ExecFloat.Binary.ofNatBits 0x3f800001 : Binary32) ≤ _ at h6
  rw [n2, vy] at h6
  linarith only [h6, h4, h1]

/-- The binary32 just below 1. -/
theorem below_one : Fin32 (ExecFloat.Binary.ofNatBits 0x3f7fffff : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f7fffff : Binary32) = 1 - 1 / 2 ^ 24 ∧
    ∀ z : Binary32, Fin32 z → 1 - 1 / 2 ^ 24 < val z → 1 ≤ val z := by
  obtain ⟨n1, n2⟩ := of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24) (by decide +kernel)
  push_cast at n2
  have hN := next_spec n1 (by rw [n2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  refine ⟨n1, n2, fun z hz h => ?_⟩
  have h6 := (hN.2 z hz (by rw [n2]; exact h)).2
  change val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ≤ _ at h6
  rwa [one_spec.2] at h6

/-- `RN` of a value just below 1. -/
theorem round_one_lo {z : ℝ} (h0 : 1 - 1 / 2 ^ 26 ≤ z) (h1 : z ≤ 1) : Model.roundAt fmt z = 1 := by
  obtain ⟨o1, o2⟩ := one_spec
  have g1 := onGrid_val o1
  rw [o2] at g1
  have h2 := Model.roundAt_mono fmt h1
  rw [roundAt_of_onGrid g1] at h2
  have h3 := round_nearest g1 z
  rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 - z)] at h3
  have h4 := (abs_le.1 h3).1
  obtain ⟨y, fy, vy⟩ := exists_of_grid (onGrid_roundAt z) (by
    rw [abs_of_nonneg (by linarith only [h4, h0])]
    refine le_trans h2 ?_
    rw [maxR, posMax_eq]; norm_num)
  refine le_antisymm h2 ?_
  rw [← vy]
  exact below_one.2.2 y fy (by rw [vy]; linarith only [h4, h0])

/-- `rnd_cr` for `|F| ≤ 1`, of either sign. -/
theorem rnd_cr1 {y : Binary64} {F : ℝ} (fy : Fin64 y) (hF : |F| ≤ 1)
    (h : |F64.val y - F| ≤ 2 / 2 ^ 53 * |F|)
    (ht : Model.roundAt fmt (F - 2 / 2 ^ 53 * |F|) = Model.roundAt fmt (F + 2 / 2 ^ 53 * |F|)) :
    Fin32 (rndF y) ∧ val (rndF y) = Model.roundAt fmt F := by
  have h1 := abs_le.1 h
  have hb : 0 ≤ 2 / 2 ^ 53 * |F| := by positivity
  have h2 := abs_sub_abs_le_abs_sub (F64.val y) F
  obtain ⟨f, e⟩ := Mathri.F64.rnd_spec fy (by
    refine le_trans (by linarith only [h2, h, hF] : _ ≤ (4 : ℝ)) (by norm_num))
  refine ⟨f, ?_⟩
  rw [e]
  have k1 := Model.roundAt_mono fmt (show F - 2 / 2 ^ 53 * |F| ≤ F64.val y by linarith only [h1.1])
  have k2 := Model.roundAt_mono fmt (show F64.val y ≤ F + 2 / 2 ^ 53 * |F| by linarith only [h1.2])
  have k3 := Model.roundAt_mono fmt (show F - 2 / 2 ^ 53 * |F| ≤ F by linarith only [hb])
  have k4 := Model.roundAt_mono fmt (show F ≤ F + 2 / 2 ^ 53 * |F| by linarith only [hb])
  rw [← ht] at k2 k4
  exact (le_antisymm k2 k1).trans (le_antisymm k3 k4)

/-- **Correct rounding**: the binary64 `y` within `2·2^-53·F` of `F ≥ 0` rounds to `RN(F)` when `RN` is the
same at the two ends. -/
theorem rnd_cr {y : Binary64} {F : ℝ} (fy : Fin64 y) (hF0 : 0 ≤ F)
    (hF : F ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19)) (h : |F64.val y - F| ≤ 2 / 2 ^ 53 * |F|)
    (ht : Model.roundAt fmt (F - 2 / 2 ^ 53 * |F|) = Model.roundAt fmt (F + 2 / 2 ^ 53 * |F|)) :
    Fin32 (rndF y) ∧ val (rndF y) = Model.roundAt fmt F := by
  have h1 := abs_le.1 h
  have hb := abs_nonneg F
  have hb' : 0 ≤ 2 / 2 ^ 53 * |F| := by positivity
  rw [abs_of_nonneg hF0] at h1 ht hb'
  obtain ⟨f, e⟩ := rnd_spec_ovf fy (by linarith only [h1.1, hF0]) (by
    have := h1.2
    norm_num at this hF ⊢
    linarith only [this, hF, hF0])
  refine ⟨f, ?_⟩
  rw [e]
  have k1 := Model.roundAt_mono fmt (show F - 2 / 2 ^ 53 * F ≤ F64.val y by linarith only [h1.1])
  have k2 := Model.roundAt_mono fmt (show F64.val y ≤ F + 2 / 2 ^ 53 * F by linarith only [h1.2])
  have k3 := Model.roundAt_mono fmt (show F - 2 / 2 ^ 53 * F ≤ F by linarith only [hb'])
  have k4 := Model.roundAt_mono fmt (show F ≤ F + 2 / 2 ^ 53 * F by linarith only [hb'])
  rw [← ht] at k2 k4
  exact (le_antisymm k2 k1).trans (le_antisymm k3 k4)

/-- The facts on a binary64 `v` within `2·2^-53·|F|` of `F ≠ 0` that `absTail_enclX` needs. -/
theorem wideMain {v : Binary64} {F : ℝ} (kf : Fin64 v) (kb : |F64.val v - F| ≤ 2 / 2 ^ 53 * |F|)
    (hF : |F| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19)) (hF0 : F ≠ 0)
    (hp : ∀ y : Binary32, Fin32 y → |val y - F| ≤ Mathri.TMD.wideInB F → val y = F) :
    Fin64 v ∧ Fin32 (rndF v) ∧ val (rndF v) = Model.roundAt fmt (F64.val v) ∧
      |F64.val v - F| ≤ Mathri.TMD.wideInB F ∧ (F64.val v = 0 ∨ val (rndF v) ≠ 0) := by
  have h1 := abs_sub_abs_le_abs_sub (F64.val v) F
  obtain ⟨rf, rv⟩ := rnd_spec_max kf (by
    rw [posMax_eq]
    norm_num at h1 kb hF ⊢
    linarith only [h1, kb, hF])
  have hB : 2 / 2 ^ 53 * |F| ≤ Mathri.TMD.wideInB F := by
    unfold Mathri.TMD.wideInB; have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
    linarith only [this]
  refine ⟨kf, rf, rv, kb.trans hB, .inr (rv ▸ rn_ne_zero ?_)⟩
  by_contra hz
  rw [not_lt] at hz
  obtain ⟨h0f, h0v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  apply hF0
  have := hp _ h0f (by
    rw [h0v, Rat.cast_zero, zero_sub, abs_neg]
    have e : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    have := abs_sub_abs_le_abs_sub F (F64.val v)
    rw [abs_sub_comm] at this
    rw [e] at hz
    unfold Mathri.TMD.wideInB
    linarith only [this, hz, kb])
  rw [h0v, Rat.cast_zero] at this
  exact this.symm

/-- **A strict enclosure by two nonzero neighbours**: `v` strictly between `lo` and `hi`, with no
binary32 strictly between them. -/
theorem enclX_open {lo hi : Binary32} {v : ℝ} (fl : Fin32 lo) (fh : Fin32 hi)
    (h1 : val lo < v) (h2 : v < val hi)
    (hgap : ∀ z : Binary32, Fin32 z → val lo < val z → val hi ≤ val z)
    (hl0 : val lo ≠ 0) (hh0 : val hi ≠ 0) : EnclX lo hi v := by
  refine enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z hz hlo hhi => ?_⟩
    (fun z hz e => ?_) (fun _ _ e => absurd e hl0) (fun _ _ e => absurd e hh0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fl) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fh) (by decide)
    have := hgap z hz hlo; linarith only [this, hhi]
  · have := hgap z hz (e ▸ h1); linarith only [this, e, h2]

/-- `[M, +∞]`, `M` the largest finite binary32, encloses strictly every value from `2^128` up. -/
theorem enclX_big {f : ℝ} (h : 2 ^ 128 ≤ f) :
    EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hE := encl_max (f := f) (by rw [hMv]; push_cast; linarith only [h])
  refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h]))
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_pos (by positivity)] at this
    have : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith
  · rw [hMv] at e; norm_num at e

/-- `[1, 1⁺]` encloses strictly a value just above 1. -/
theorem enclX_one {f : ℝ} (h0 : 1 < f) (h1 : f ≤ 1 + 1 / 2 ^ 26) :
    EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800001) f := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨n1, n2⟩ := of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by decide +kernel)
  push_cast at n2
  have hN := next_spec o1 (by rw [o2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  exact enclX_open o1 n1 (by rw [o2]; exact h0) (by rw [n2]; linarith only [h1])
    (fun z hz hzl => (hN.2 z hz hzl).2) (by rw [o2]; norm_num) (by rw [n2]; norm_num)

/-- `[1⁻, 1]` encloses strictly a value just below 1. -/
theorem enclX_one_lo {f : ℝ} (h0 : 1 - 1 / 2 ^ 26 ≤ f) (h1 : f < 1) :
    EnclX (ExecFloat.Binary.ofNatBits 0x3f7fffff) (ExecFloat.Binary.ofNatBits 0x3f800000) f := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨n1, n2, n3⟩ := below_one
  exact enclX_open n1 o1 (by rw [n2]; linarith only [h0]) (by rw [o2]; exact h1)
    (fun z hz hzl => by rw [o2]; rw [n2] at hzl; exact n3 z hz hzl) (by rw [n2]; norm_num)
    (by rw [o2]; norm_num)

end Mathri.F32
