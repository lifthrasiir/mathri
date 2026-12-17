/-
Words of the exp path of the binary64 `expm1`: `2^-ie` from the word `K = ie·2^52` of the kernel
(`mWord_spec`), the scaling of a positive result by `K` with the sign of `x` put back (`emFin_val`),
and the rounding identities that carry `RN` and `ulp` through it.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-ie` from the word `K = ie·2^52`, for `-1023 ≤ ie ≤ 1022`. -/
theorem mWord_spec {ie : ℤ} (h1 : -1023 ≤ ie) (h2 : ie ≤ 1022) :
    Fin64 (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52)).toNat :
      Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52)).toNat :
      Binary64) = 2 ^ (-ie) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e : (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) + BitVec.ofInt 64 (-ie * 2 ^ 52) := by
    rw [toNatBits_ofNatBits_lt _ (by unfold wOne64; norm_num), neg_mul, BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]
    rfl
  rw [e]
  have hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-ie) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hz2 : (2 : ℝ) ^ (-ie) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  obtain ⟨f, v⟩ := scale_word f1 (-ie) (by rw [v1]; exact h0) (by rw [v1, one_mul]; exact hz)
    (by rw [v1, one_mul]; exact hz2)
  exact ⟨f, by rw [v, v1, one_mul]⟩

/-- The end of the exp path on a positive normal `y`: `±y·2^ie`, with the sign of `x`. -/
theorem emFin_val {x y : Binary64} {ie : ℤ} (fy : Fin64 y) (h1 : 2 ^ (-1022 : ℤ) ≤ val y)
    (h2 : 2 ^ (-1022 : ℤ) ≤ val y * 2 ^ ie) (h3 : val y * 2 ^ ie < 2 ^ (1024 : ℤ)) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y) ∧
      val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y) =
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * (val y * 2 ^ ie) := by
  obtain ⟨f, v⟩ := scale_word fy ie h1 h2 h3
  unfold emFin
  simp only [word64_toNat, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs
  · exact ⟨f, by rw [v, one_mul]⟩
  · exact ⟨neg_fin f, by rw [val_neg f, v]; ring⟩

end Mathri.Expm1
