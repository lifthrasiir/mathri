/-
The exponent of the binary32 logarithms by the magic number (`Mathri.Log2.F32.PnMagic`) in any rounding
mode: `(2^23 + kk) - (2^23 + 128)` is exact, so it is `kk - 128` in every mode (`lm32KfM_spec`; a zero may be
`-0`).
-/
module

public import Mathri.Log2.F32.PnMagic
public import Mathri.IR.Mode
import Mathri.F32.ModeErr
import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `kk - 128` by the magic number. -/
def lm32KfM (m : IR.Mode) (kk : BitVec 32) : Binary32 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (kk + 0x4b000000#32).toNat) (d32 0x4b000080) m

set_option maxRecDepth 8000 in
private theorem magic_dec :
    ∀ q : Fin 257, F32.decodes (q.val + 0x4b000000) ((q.val + 8388608 : ℕ) : ℚ) = true := by
  decide +kernel

/-- **The conversion is exact** in every mode. -/
theorem lm32KfM_spec (m : IR.Mode) {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (h : q ≤ 256) :
    Fin32 (lm32KfM m kk) ∧ val (lm32KfM m kk) = q - 128 := by
  have e : (kk + 0x4b000000#32).toNat = q + 0x4b000000 := by
    rw [BitVec.toNat_add, hq, show (0x4b000000#32).toNat = 0x4b000000 from rfl]; omega
  obtain ⟨f1, v1⟩ := F32.of_decodes (magic_dec ⟨q, by omega⟩)
  obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0x4b000080) (q := 8388736) (by decide +kernel)
  have h1 : (q : ℝ) ≤ 256 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  push_cast at v1 v2
  unfold lm32KfM
  rw [e]
  have ed : (q : ℝ) + 8388608 - 8388736 = q - 128 := by ring
  obtain ⟨f, -, v⟩ := subM_step m f1 f2 (by
    rw [v1, v2, ed, abs_le]; constructor <;> linarith only [h0, h1])
  refine ⟨f, ?_⟩
  rw [v1, v2, ed] at v
  refine v ?_
  rw [show (q : ℝ) - 128 = (((q : ℤ) - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) by push_cast; ring]
  exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)

end Mathri.Log2
