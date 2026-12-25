/-
A binary32 function that rounds a binary64 program (`Mathri.IR.via64`): a binary64 result within `8`
ulp of a real of ordinary size rounds to a faithful binary32 (`via64_ok`), a NaN stays a NaN through
both conversions, and the classes of a binary32 (`cases32`).
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.Special.F64.NearU
import Mathri.F32.LastRnd
import Mathri.F32.Class
import Mathri.F64.Class
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Within `8` binary64 ulp before the rounding to binary32: faithful. -/
theorem via64_ok {K : Binary64} {F : ℝ} (hK : F64.Fin64 K) (h : |F64.val K - F| ≤ 8 * F64.ulp F)
    (h0 : 1 / 2 ^ 200 ≤ |F|) (h1 : |F| ≤ 2 ^ 100) :
    Fin32 (F64.rndF K) ∧ |val (F64.rndF K) - F| ≤ 2 ^ (0 : ℤ) * ulp F := by
  have hu := F64.ulp_le_rel (v := F) (le_trans (by
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have hd := abs_sub_abs_le_abs_sub (F64.val K) F
  have hF := abs_nonneg F
  rw [zpow_zero, one_mul]
  refine rndF_near.faithful hK ?_ ?_
  · have : (2 : ℝ) ^ 101 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    refine le_trans ?_ this
    linarith only [hd, h, hu, h1, hF]
  · rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    linarith only [h, hu, hF]

theorem extF_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (F64.extF x) = true :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) hx _)

theorem rndF_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (F64.rndF x) = true :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) hx _)

/-- Finite, `±∞` or a NaN. -/
theorem cases32 (x : Binary32) :
    Fin32 x ∨ x = inf32 ∨ x = ninf32 ∨ ExecFloat.Binary.isNaN x = true := by
  cases hf : ExecFloat.Binary.isFinite x
  · cases hn : ExecFloat.Binary.isNaN x
    · have h := word_inf hf hn
      have := bits32_lt x
      rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
      · right; left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
      · right; right; left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
    · right; right; right; rfl
  · left; exact hf

/-- A zero is `+0` or `-0`. -/
theorem zero_cases32 {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    x = zero32 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have h := word_zero hx h0
  have := bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
    ExecFloat.Binary.toNatBits x = 0x80000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- The size of a nonzero finite binary32. -/
theorem abs_bounds32 {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) :
    1 / 2 ^ 149 ≤ |val x| ∧ |val x| ≤ 2 ^ 128 := by
  constructor
  · obtain ⟨m, e, hv, -, he⟩ := onGrid_val hx
    have hm : m ≠ 0 := fun h => h0 (by rw [hv, h]; simp)
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e),
      show (1 : ℝ) / 2 ^ 149 = 1 * 2 ^ (-149 : ℤ) by norm_num]
    exact mul_le_mul h1 (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) (abs_nonneg _)
  · have := (abs_val_lt x hx).le; exact_mod_cast this

end Mathri.F32

namespace Mathri.F64

open FloatLib.Floats

/-- Finite, `±∞` or a NaN. -/
theorem cases64 (x : Binary64) :
    Fin64 x ∨ x = inf64 ∨ x = ninf64 ∨ ExecFloat.Binary.isNaN x = true := by
  cases hf : ExecFloat.Binary.isFinite x
  · cases hn : ExecFloat.Binary.isNaN x
    · have h := word_inf hf hn
      have := toNatBits_lt64 x
      rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
      · right; left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
      · right; right; left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
    · right; right; right; rfl
  · left; exact hf

/-- A zero is `+0` or `-0`. -/
theorem zero_cases64 {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    x = zero64 ∨ x = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  have h := word_zero hx h0
  have := toNatBits_lt64 x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
    ExecFloat.Binary.toNatBits x = 0x8000000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

end Mathri.F64
