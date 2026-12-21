/-
**`mathri_cbrtf_in` encloses `∛x` strictly in every mode**, with no axiom (`inFn_spec`): the kernel
of `cbrtf_cr` is within `2^-49·|∛x|` (`ker_err`); on the fast path `y` and `∛x` lie strictly inside
one cell of the 25-bit grid (`fast_cell`), on the cold path the binary64 `z` lies strictly inside
the cell of `∛x` or is `∛x`, a binary32 (`hard_cell`), so the ends of `y` (`tail2FM`) or of `z`
(`tail3FM`) are the strict enclosure (`CellOf.enclX2`, `CellOf.enclX3`, `ExactAt.enclX3`).
-/
module

public import Mathri.Cbrt.F32.IN.Fn
public import Mathri.Cbrt.F32.CR.Spec
import Mathri.Cbrt.F32.CR.HardRound
import Mathri.Cbrt.F32.CR.Round
import Mathri.Cbrt.F32.Ker

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.F32 (inf32 ninf32 tail2FM tail3FM)

set_option exponentiation.threshold 2000

/-- `2^-50 ≤ |∛x|` gives `2^-149 ≤ |∛x|`. -/
private theorem ge149 {T : ℝ} (h : (2 : ℝ) ^ (-50 : ℤ) ≤ |T|) : (2 : ℝ) ^ (-149 : ℤ) ≤ |T| :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h

/-- **The kernel's ends enclose `∛x` strictly** on every finite nonzero `x`, in every mode. -/
theorem cbInKer_enclX (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x ≠ 0) :
    Mathri.F32.EnclX (cbInKer m x).1 (cbInKer m x).2.1 (cbrt (Mathri.F32.val x)) := by
  obtain ⟨fy, hy⟩ := ker_err m hx h0
  obtain ⟨hT1, hT2⟩ := cbrt_range hx h0
  unfold cbInKer
  simp only
  set y := cbY m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))
  by_cases ht : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 32#64) &&& 0xfffffff#64).toNat <
      (64#64).toNat
  · rw [ite_eq_left ht]
    rcases hard_cell m hx h0 fy hT1 hT2 hy ((test_iff _ (toNatBits_lt64 y)).1 ht) with c | e
    · exact c.enclX3 m (ge149 hT1)
    · exact e.enclX3 m
  · rw [ite_eq_right ht]
    rw [test_iff _ (toNatBits_lt64 y)] at ht
    exact (fast_cell fy (wide_bounds hT1 hT2).1 (wide_bounds hT1 hT2).2 hy (by omega)
      (by omega)).enclX2 m (ge149 hT1)

/-- **`cbrtf_in` on finite nonzero inputs.** -/
theorem cbInF_enclX (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x ≠ 0) :
    Mathri.F32.EnclX (cbInF m x).1 (cbInF m x).2.1 (cbrt (Mathri.F32.val x)) := by
  unfold cbInF
  simp only
  rw [ite_eq_left (cb_test hx h0)]
  exact cbInKer_enclX m hx h0

/-- `±∞`. -/
theorem cbInF_inf (m : Mode) :
    cbInF m inf32 = (inf32, inf32, ()) ∧ cbInF m ninf32 = (ninf32, ninf32, ()) := by
  constructor <;>
  · unfold cbInF
    simp +decide only [Mathri.F32.inf32, Mathri.F32.ninf32, ite_false]
    cases m <;> decide

/-- NaN. -/
theorem cbInF_nan (m : Mode) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (cbInF m x).1 = true ∧
      ExecFloat.Binary.isNaN (cbInF m x).2.1 = true := by
  unfold cbInF
  simp only
  rw [ite_eq_right (cb_test_nan hx)]
  exact ⟨add_nan hx m, add_nan hx m⟩

/-- `±0`. -/
theorem cbInF_zero (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x = 0) : cbInF m x = (x, x, ()) := by
  have hw := Mathri.F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (Mathri.F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold cbInF
    simp +decide only [ite_false]
    cases m <;> decide

/-- **`mathri_cbrtf_in` in every mode.** -/
theorem inFn_spec (m : Mode) : CbrtSpec32In (inFn.runM m) := by
  rw [show inFn.runM m = fun x => ((cbInF m x).1, (cbInF m x).2.1) from funext (inFn_runM m)]
  obtain ⟨i1, i2⟩ := cbInF_inf m
  refine ⟨fun x hx h0 => cbInF_enclX m hx h0, ?_, ?_, fun x hx => cbInF_nan m hx,
    fun x hx h0 => ?_⟩
  · simp only [i1]
  · simp only [i2]
  · simp only [cbInF_zero m hx h0]

end Mathri.Cbrt.F32
