/-
The words of the binary64 `rsqrt_cr` reduction (`Mathri.Rsqrt.F64.Fn`): a positive finite `x` of
word `W`, scaled by `2^54` when subnormal (`xs_spec`, exactly), has a normal word `ws` with
exponent field `E ∈ [1, 2046]` and fraction `fr`; `m = (2^52 + fr)·2^odd·2^-52 ∈ [1, 4)` for
`odd = (E + 1) mod 2` is the binary64 `md` (`md_spec`); and `r0 ∈ [1/4, 2)` gives the integer
`R0 = r0·2^54` (`r0_word`).
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The input scaled into the normal range. -/
noncomputable def rsXs (m : Mode) (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 52 then
    mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000) else x

/-- `2^54`. -/
private theorem two54 : Fin64 (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) = 2 ^ 54 := by
  have h := val_ofNatBits_normal false 1077 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h.2]; exact ⟨h.1, by norm_num⟩

/-- A positive finite binary64 has a word below `2^63`, not zero, below `2047·2^52`. -/
private theorem pos_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 := by
  obtain ⟨-, hs2, -, hs4⟩ := val_word_sign x hx
  have hf := sp64_fin_lt hx
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; have := hs2 (by omega); linarith only [this, hpos]
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => by
    have := hs4 h; linarith only [this, hpos]
  omega

/-- A positive finite binary64 of at least `2^-1022` has a normal word below `2^63`. -/
private theorem normal_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 := by
  obtain ⟨-, hw⟩ := pos_word hx hpos
  refine ⟨?_, hw⟩
  by_contra hc
  have := abs_lt_of_word hx (T := 1) le_rfl (by omega)
  rw [abs_of_pos hpos] at this
  norm_num at this h
  linarith only [this, h]

/-- **The scaled input**: exactly `x·2^adj`, with a normal word. -/
theorem xs_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (rsXs m x) ∧
      val (rsXs m x) = val x * 2 ^ (if ExecFloat.Binary.toNatBits x < 2 ^ 52 then 54 else 0 : ℕ) ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits (rsXs m x) ∧
      ExecFloat.Binary.toNatBits (rsXs m x) < 2047 * 2 ^ 52 := by
  obtain ⟨hW0, hW⟩ := pos_word hx hpos
  unfold rsXs
  split_ifs with hs
  · -- subnormal: `x = W·2^-1074`
    have hv : val x = (ExecFloat.Binary.toNatBits x : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [val_of_word_sub x (by omega), ite_eq_right (by omega), one_mul,
        Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 52)]
    obtain ⟨f2, v2⟩ := two54
    have hprod : val x * val (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) =
        ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) := by
      rw [v2, hv]; push_cast
      rw [show (-1020 : ℤ) = -1074 + 54 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
    have hW' : ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) < 2 ^ 52 := by exact_mod_cast hs
    have hW1 : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) := by exact_mod_cast hW0
    obtain ⟨fy, vy⟩ := mulM_spec m hx f2 (by
      rw [hprod, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      calc ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) ≤ 2 ^ 52 * 2 ^ (-1020 : ℤ) :=
            mul_le_mul_of_nonneg_right hW'.le (by positivity)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    have hg := onGrid_of_int (ExecFloat.Binary.toNatBits x : ℤ) (-1020)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 53))
      (by norm_num)
    rw [hprod, roundAtM_of_onGrid m hg] at vy
    have hval : val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) =
        ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) := vy
    have hp : 0 < val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) := by
      rw [hval]; positivity
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) := by
      rw [hval]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 * 2 ^ (-1020 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hW1 (by positivity)
    obtain ⟨n1, n2⟩ := normal_word fy hp hn
    refine ⟨fy, ?_, n1, n2⟩
    rw [hval, hv]; push_cast
    rw [show (-1020 : ℤ) = -1074 + 54 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
  · exact ⟨hx, by norm_num, by omega, hW⟩

/-- The value of a normal word below `2^63`. -/
theorem val_ws {y : Binary64} (hy : Fin64 y) (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y)
    (h2 : ExecFloat.Binary.toNatBits y < 2047 * 2 ^ 52) :
    val y = ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  rw [val_word hy (by omega), ite_eq_left (by omega), one_mul,
    Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits y < 2 ^ 63)]
  rfl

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
