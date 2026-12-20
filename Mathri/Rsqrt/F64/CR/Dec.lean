/-
The words of the binary64 `rsqrt_cr` reduction (`Mathri.Rsqrt.F64.Fn`): a positive finite `x` of
word `W`, scaled by `2^54` when subnormal (`Mathri.F64.xs54_spec`, exactly), has a normal word `ws` with
exponent field `E ∈ [1, 2046]` and fraction `fr`; `m = (2^52 + fr)·2^odd·2^-52 ∈ [1, 4)` for
`odd = (E + 1) mod 2` is the binary64 `md` (`md_spec`); and `r0 ∈ [1/4, 2)` gives the integer
`R0 = r0·2^54` (`r0_word`).
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.F64.Scale
public import Mathri.F64.Normal
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **`m`**: the word `fr + (1023 + odd)·2^52` is `(2^52 + fr)·2^odd·2^-52`. -/
theorem md_spec {fr odd : ℕ} (hfr : fr < 2 ^ 52) (hodd : odd ≤ 1) :
    Fin64 (ExecFloat.Binary.ofNatBits (fr + (1023 + odd) * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (fr + (1023 + odd) * 2 ^ 52) : Binary64) =
        ((2 ^ 52 + fr) * 2 ^ odd : ℕ) / 2 ^ 52 := by
  have h := val_ofNatBits_normal false (1023 + odd) fr (by omega) (by omega) hfr
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul] at h
  rw [show fr + (1023 + odd) * 2 ^ 52 = (1023 + odd) * 2 ^ 52 + fr by ring]
  refine ⟨h.1, ?_⟩
  rw [h.2, show ((1023 + odd : ℕ) : ℤ) - 1075 = (odd : ℤ) - 52 by push_cast; ring, zpow_sub₀ (by norm_num),
    zpow_natCast]
  push_cast
  ring

/-- **`R0 = r0·2^54`** from the word of `r0 ∈ [1/4, 2)`: the exponent field is `1021 + k`,
`k ≤ 2`. -/
theorem r0_word {r : Binary64} (hr : Fin64 r) (h1 : 1 / 4 ≤ val r) (h2 : val r < 2) :
    1021 ≤ ExecFloat.Binary.toNatBits r / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits r / 2 ^ 52 ≤ 1023 ∧
      ((ExecFloat.Binary.toNatBits r % 2 ^ 52 + 2 ^ 52) * 2 ^ (ExecFloat.Binary.toNatBits r / 2 ^ 52 - 1021) : ℕ) =
        val r * 2 ^ 54 := by
  have hpos : 0 < val r := lt_of_lt_of_le (by norm_num) h1
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r := le_trans (by norm_num) h1
  obtain ⟨n1, n2⟩ := normal_word hr hpos hn
  have hv := val_ws hr n1 n2
  have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits r)
  have hwa : val r = wordAbs (ExecFloat.Binary.toNatBits r) := hv
  rw [← hwa] at hb
  generalize hE : ExecFloat.Binary.toNatBits r / 2 ^ 52 = E at hb hv ⊢
  have hE1 : 1021 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.2, h1]
  have hE2 : E ≤ 1023 := by
    by_contra hc
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.1, h2]
  refine ⟨hE1, hE2, ?_⟩
  rw [hv]; push_cast
  rw [show ((E : ℤ) - 1075) = ((E - 1021 : ℕ) : ℤ) - 54 by push_cast [hE1]; ring, zpow_sub₀ (by norm_num),
    zpow_natCast]
  field_simp
  ring

end Mathri.Rsqrt.F64
