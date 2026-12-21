/-
**`mathri_rsqrtf_in` encloses `1/√x` strictly in every mode**, with no axiom (`inFn_spec`): the
kernel of `rsqrtf_cr` is within `2^-49·(1/√x)` (`ker_err`); on the fast path `y` and `1/√x` lie
strictly inside one cell of the 25-bit grid (`Mathri.Cbrt.F32.fast_cell`), on the cold path the
binary64 `z` lies strictly inside the cell of `1/√x` or is `1/√x`, a binary32 (`hard_cell`), so the
ends of `y` (`tail2FM`) or of `z` (`tail3FM`) are the strict enclosure. The other inputs give the
result of the cr program at both ends.
-/
module

public import Mathri.Rsqrt.F32.IN.Fn
public import Mathri.Rsqrt.F32.CR.Spec
import Mathri.Rsqrt.F32.CR.HardRound
import Mathri.Rsqrt.F32.CR.Ker
import Mathri.Cbrt.F32.CR.Round
import Mathri.Cbrt.F32.CellOf

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Cbrt.F32 (fast_cell CellOf ExactAt)

set_option exponentiation.threshold 2000

/-- `2^-100 ≤ |1/√x|` gives `2^-149 ≤ |1/√x|`. -/
private theorem ge149 {T : ℝ} (h : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|) : (2 : ℝ) ^ (-149 : ℤ) ≤ |T| :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h

/-- **The kernel's ends enclose `1/√x` strictly** on every finite `x > 0`, in every mode. -/
theorem rsInKer_enclX (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (hpos : 0 < Mathri.F32.val x) :
    Mathri.F32.EnclX (rsInKer m x).1 (rsInKer m x).2.1 (rsqrtR (Mathri.F32.val x)) := by
  obtain ⟨fy, hy⟩ := ker_err m hx hpos
  obtain ⟨hT1, hT2⟩ := rsqrt_range hx hpos
  have hT0 : 0 ≤ rsqrtR (Mathri.F32.val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have hy' : |val (rsY m (extM m x)) - rsqrtR (Mathri.F32.val x)| ≤
      1 / 2 ^ 49 * |rsqrtR (Mathri.F32.val x)| := by rw [abs_of_nonneg hT0]; exact hy
  unfold rsInKer
  simp only
  set y := rsY m (extM m x)
  by_cases ht : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 32#64) &&& 0xfffffff#64).toNat <
      (64#64).toNat
  · rw [ite_eq_left ht]
    rcases hard_cell m hx hpos fy hT1 hT2 hy' ((test_iff _ (toNatBits_lt64 y)).1 ht) with c | e
    · exact c.enclX3 m (ge149 hT1)
    · exact e.enclX3 m
  · rw [ite_eq_right ht]
    rw [test_iff _ (toNatBits_lt64 y)] at ht
    exact (fast_cell fy hT1 hT2 hy' (by omega) (by omega)).enclX2 m (ge149 hT1)

/-- **`rsqrtf_in` on finite positive inputs.** -/
theorem rsInF_enclX (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (hpos : 0 < Mathri.F32.val x) :
    Mathri.F32.EnclX (rsInF m x).1 (rsInF m x).2.1 (rsqrtR (Mathri.F32.val x)) := by
  have hw := Mathri.F32.bits32_lt x
  obtain ⟨-, h2, -, h4⟩ := Mathri.F32.val_word_sign x hx
  have hfw := (Mathri.F32.fin_iff_word x).1 hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  unfold rsInF
  rw [ite_eq_left hc]
  exact rsInKer_enclX m hx hpos

/-- Off the kernel's inputs the ends are the cr program's result. -/
theorem rsInF_shell (m : Mode) (x : Binary32)
    (h : ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000)) :
    rsInF m x = (rsF m x, rsF m x, ()) := by
  unfold rsInF
  rw [ite_eq_right fun h' => h ((test_pos _ (Mathri.F32.bits32_lt x)).1 h')]

/-- **`mathri_rsqrtf_in` in every mode.** -/
theorem inFn_spec (m : Mode) : RsqrtSpec32In (inFn.runM m) := by
  rw [show inFn.runM m = fun x => ((rsInF m x).1, (rsInF m x).2.1) from funext (inFn_runM m)]
  obtain ⟨z0, nz0, i0, neg, ninf, nan⟩ := rsF_ends m
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := Mathri.F32.bits32_lt
  refine ⟨fun x hx hpos => rsInF_enclX m hx hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [rsInF_shell m zero32 (by unfold Mathri.F32.zero32; decide), z0]
  · dsimp only
    rw [rsInF_shell m nzero32 (by unfold nzero32; decide), nz0]
  · dsimp only
    rw [rsInF_shell m inf32 (by unfold Mathri.F32.inf32; decide), i0]
  · intro x hx hneg
    obtain ⟨h1, -, -, h4⟩ := Mathri.F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [h1 (not_le.1 h), hneg]
    have := hw x
    dsimp only
    rw [rsInF_shell m x (by omega)]
    exact ⟨neg x hx hneg, neg x hx hneg⟩
  · dsimp only
    rw [rsInF_shell m ninf32 (by unfold Mathri.F32.ninf32; decide)]
    exact ⟨ninf, ninf⟩
  · intro x hx
    have hnf : ¬ Mathri.F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((Mathri.F32.fin_iff_word x).2 h)
    have := hw x
    dsimp only
    rw [rsInF_shell m x (by omega)]
    exact ⟨nan x hx, nan x hx⟩

end Mathri.Rsqrt.F32
