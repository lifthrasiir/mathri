/-
The words of the binary64 `cbrt_cr` reduction (`Mathri.Cbrt.F64.Fn`): with `ws` the normal word of
`|x|` (scaled by `2^54` when subnormal, `Mathri.Rsqrt.F64.xs_spec`), exponent field `E` and fraction
`fr`, `N = E + 2277 - adj = 3q + i` (`wN`, `wQ`, `wI`), `M = (2^52 + fr)·2^i` (`wM`), and
`r0 ∈ [1/2, 4)` gives the integer `R0 = r0·2^53` (`r0_word`, `wR0`). `|x| = 2^i·s·2^(3(q - 1100))`
for the significand `s`, so `∛|x| = ∛(2^i·s)·2^(q - 1100)` (`cbrt_val`).
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.Real.Cbrt
public import Mathri.Cbrt.F64.CR.Newton
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ops
import Mathri.Rsqrt.F64.CR.Dec

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Real (cbrt)

set_option exponentiation.threshold 2000

/-- A positive finite binary64 of at least `2^-1022` has a normal word below `2^63`. -/
private theorem normal_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 := by
  obtain ⟨-, hs2, -, hs4⟩ := val_word_sign x hx
  have hf := sp64_fin_lt hx
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; have := hs2 (by omega); linarith only [this, hpos]
  refine ⟨?_, by omega⟩
  by_contra hc
  have := abs_lt_of_word hx (T := 1) le_rfl (by omega)
  rw [abs_of_pos hpos] at this
  norm_num at this h
  linarith only [this, h]

/-- **`R0 = r0·2^53`** from the word of `r0 ∈ [1/2, 4)`: the exponent field is `1022 + k`, `k ≤ 2`. -/
theorem r0_word {r : Binary64} (hr : Fin64 r) (h1 : 1 / 2 ≤ val r) (h2 : val r < 4) :
    1022 ≤ ExecFloat.Binary.toNatBits r / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits r / 2 ^ 52 ≤ 1024 ∧
      (((ExecFloat.Binary.toNatBits r % 2 ^ 52 + 2 ^ 52) *
        2 ^ (ExecFloat.Binary.toNatBits r / 2 ^ 52 - 1022) : ℕ) : ℝ) = val r * 2 ^ 53 := by
  have hpos : 0 < val r := lt_of_lt_of_le (by norm_num) h1
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r := le_trans (by norm_num) h1
  obtain ⟨n1, n2⟩ := normal_word hr hpos hn
  have hv := Mathri.Rsqrt.F64.val_ws hr n1 n2
  have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits r)
  have hwa : val r = wordAbs (ExecFloat.Binary.toNatBits r) := hv
  rw [← hwa] at hb
  generalize hE : ExecFloat.Binary.toNatBits r / 2 ^ 52 = E at hb hv ⊢
  have hE1 : 1022 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.2, h1]
  have hE2 : E ≤ 1024 := by
    by_contra hc
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.1, h2]
  refine ⟨hE1, hE2, ?_⟩
  rw [hv]; push_cast
  rw [show ((E : ℤ) - 1075) = ((E - 1022 : ℕ) : ℤ) - 53 by push_cast [hE1]; ring, zpow_sub₀ (by norm_num),
    zpow_natCast]
  field_simp
  ring

/-! ## The words -/

theorem wN {ws adj : ℕ} (hws : ws < 2047 * 2 ^ 52) (hadj : adj ≤ 54) :
    (BitVec.ofNat 64 ws >>> 52) + 2277#64 - BitVec.ofNat 64 adj =
      BitVec.ofNat 64 (ws / 2 ^ 52 + 2277 - adj) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem wQ {N : ℕ} (hN : N < 4400) :
    (BitVec.ofNat 64 N * 0x5556#64) >>> 16 = BitVec.ofNat 64 (N / 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
    Nat.mod_eq_of_lt (by norm_num : 0x5556 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : N * 0x5556 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : N / 3 < 2 ^ 64)]
  omega

theorem wI (N : ℕ) :
    BitVec.ofNat 64 N - BitVec.ofNat 64 (N / 3) * 3#64 = BitVec.ofNat 64 (N % 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem wM {ws i : ℕ} (hws : ws < 2 ^ 64) (hi : i < 3) :
    ((BitVec.ofNat 64 ws &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< ((BitVec.ofNat 64 i).toNat % 64) =
      BitVec.ofNat 64 ((2 ^ 52 + ws % 2 ^ 52) * 2 ^ i) := by
  have hs : (BitVec.ofNat 64 i).toNat % 64 = i := by rw [BitVec.toNat_ofNat]; omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show 4503599627370495 % 2 ^ 64 = 2 ^ 52 - 1 by norm_num, Nat.mod_eq_of_lt hws,
    Nat.and_two_pow_sub_one_eq_mod]
  have hf : ws % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  generalize ws % 2 ^ 52 = f at hf ⊢
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [pow_zero, mul_one, mul_one]; omega
  · rw [pow_one, mul_comm _ 2, mul_comm _ 2]; omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm _ 4, mul_comm _ 4]; omega

theorem wR0 {Wr : ℕ} (hW : Wr < 2 ^ 64) (h1 : 1022 ≤ Wr / 2 ^ 52) (h2 : Wr / 2 ^ 52 ≤ 1024) :
    ((BitVec.ofNat 64 Wr &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<<
        (((BitVec.ofNat 64 Wr >>> 52) - 1022#64).toNat % 64) =
      BitVec.ofNat 64 ((Wr % 2 ^ 52 + 2 ^ 52) * 2 ^ (Wr / 2 ^ 52 - 1022)) := by
  have hs : ((BitVec.ofNat 64 Wr >>> 52) - 1022#64).toNat % 64 = Wr / 2 ^ 52 - 1022 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show 4503599627370495 % 2 ^ 64 = 2 ^ 52 - 1 by norm_num, Nat.mod_eq_of_lt hW,
    Nat.and_two_pow_sub_one_eq_mod]
  have hf : Wr % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hk : Wr / 2 ^ 52 - 1022 ≤ 2 := by omega
  generalize Wr / 2 ^ 52 - 1022 = k at hk ⊢
  generalize Wr % 2 ^ 52 = f at hf ⊢
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [pow_zero, mul_one, mul_one]; omega
  · rw [pow_one, mul_comm _ 2, mul_comm _ 2]; omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm _ 4, mul_comm _ 4]; omega

theorem wEb {q : ℕ} (hq : 77 ≤ q) (hq2 : q < 2 ^ 60) :
    BitVec.ofNat 64 q - 77#64 = BitVec.ofNat 64 (q - 77) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The value -/

/-- **`∛|x| = ∛(2^i·s)·2^(q - 1100)`** from `|x|·2^adj = (2^52 + fr)·2^(E - 1075)` and
`E + 2277 - adj = 3q + i`. -/
theorem cbrt_val {v : ℝ} {fr E adj q i : ℕ}
    (hv : v * 2 ^ adj = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075))
    (hN : E + 2277 - adj = 3 * q + i) (hadj : adj ≤ 54) (hE : 1 ≤ E) :
    cbrt v = cbrt (2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52)) * 2 ^ ((q : ℤ) - 1100) := by
  have ha : (0 : ℝ) < 2 ^ adj := by positivity
  have e : v = 2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52) * (2 : ℝ) ^ (3 * ((q : ℤ) - 1100)) := by
    have e1 : v = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) / 2 ^ adj := by rw [← hv]; field_simp
    rw [e1, ← zpow_natCast (2 : ℝ) adj, ← zpow_natCast (2 : ℝ) i, div_eq_mul_inv, ← zpow_neg,
      show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, div_eq_mul_inv, ← zpow_neg]
    have hz : ((E : ℤ) - 1075) + -(adj : ℤ) = (i : ℤ) + -52 + 3 * ((q : ℤ) - 1100) := by omega
    calc ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ (-(adj : ℤ))
        = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ (((E : ℤ) - 1075) + -(adj : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ two_ne_zero]
      _ = ((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ ((i : ℤ) + -52 + 3 * ((q : ℤ) - 1100)) := by rw [hz]
      _ = 2 ^ (i : ℤ) * (((2 ^ 52 + fr : ℕ) : ℝ) * 2 ^ (-52 : ℤ)) * 2 ^ (3 * ((q : ℤ) - 1100)) := by
          rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; ring
  rw [e, Mathri.Real.cbrt_mul, Mathri.Real.cbrt_two_zpow_three]

/-- **The word of `qd ∈ [1/16, 1/2)`**: the exponent field is in `[1019, 1021]`. -/
theorem qd_word {r : Binary64} (hr : Fin64 r) (h1 : 1 / 16 ≤ val r) (h2 : val r < 1 / 2) :
    1019 ≤ ExecFloat.Binary.toNatBits r / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits r / 2 ^ 52 ≤ 1021 ∧
      val r = ((ExecFloat.Binary.toNatBits r % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits r / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  have hpos : 0 < val r := lt_of_lt_of_le (by norm_num) h1
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r := le_trans (by norm_num) h1
  obtain ⟨n1, n2⟩ := normal_word hr hpos hn
  have hv := Mathri.Rsqrt.F64.val_ws hr n1 n2
  have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits r)
  have hwa : val r = wordAbs (ExecFloat.Binary.toNatBits r) := hv
  rw [← hwa] at hb
  rw [hv]
  generalize hE : ExecFloat.Binary.toNatBits r / 2 ^ 52 = E at hb ⊢
  have hE1 : 1019 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.2, h1]
  have hE2 : E ≤ 1021 := by
    by_contra hc
    have : (2 : ℝ) ^ (-1 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hb.1, h2]
  refine ⟨hE1, hE2, ?_⟩
  push_cast; ring

/-- **`Qs` and `sh` from the word of `qd`**: `Qs = ⌊X/2^23⌋` for the significand `X`, `sh = 1046 - E`. -/
theorem qs_bounds {X E : ℕ} (hE1 : 1019 ≤ E) (hE2 : E ≤ 1021) (hX : 2 ^ 52 ≤ X) :
    ((X / 2 ^ 23 : ℕ) : ℝ) / 2 ^ (1046 - E) ≤ (X : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ 6 ∧
      (X : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ 6 <
        ((X / 2 ^ 23 : ℕ) : ℝ) / 2 ^ (1046 - E) + 1 / 2 ^ (1046 - E) ∧
      (1 : ℝ) / 2 ^ (1046 - E) ≤ (X : ℝ) * 2 ^ ((E : ℤ) - 1075) / 2 ^ 23 := by
  have hk : (2 : ℝ) ^ (1046 - E) = 2 ^ ((1046 : ℤ) - E) := by
    rw [← zpow_natCast]; congr 1; push_cast [show E ≤ 1046 by omega]; ring
  have hid : (X : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ 6 = (X : ℝ) / 2 ^ 23 / 2 ^ (1046 - E) := by
    rw [hk, div_div, ← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ two_ne_zero, div_eq_mul_inv, ← zpow_neg,
      ← zpow_natCast (2 : ℝ) 6, mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2; push_cast; ring
  have f1 : (((X / 2 ^ 23 : ℕ) : ℝ)) ≤ (X : ℝ) / 2 ^ 23 := by
    rw [le_div_iff₀ (by positivity)]
    have : X / 2 ^ 23 * 2 ^ 23 ≤ X := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have f2 : (X : ℝ) / 2 ^ 23 < ((X / 2 ^ 23 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have : X < (X / 2 ^ 23 + 1) * 2 ^ 23 := by omega
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ (1046 - E) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hid]; exact div_le_div_of_nonneg_right f1 hp.le
  · rw [hid, ← add_div]; exact div_lt_div_of_pos_right f2 hp
  · rw [hk, one_div, ← zpow_neg]
    have hX' : (2 : ℝ) ^ (52 : ℤ) ≤ X := by norm_num; exact_mod_cast hX
    have e : (X : ℝ) * 2 ^ ((E : ℤ) - 1075) / 2 ^ 23 = X * 2 ^ ((E : ℤ) - 1098) := by
      have : (2 : ℝ) ^ ((E : ℤ) - 1075) = 2 ^ ((E : ℤ) - 1098) * 2 ^ (23 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; ring_nf
      rw [this, zpow_ofNat]; field_simp
    rw [e]
    calc (2 : ℝ) ^ (-((1046 : ℤ) - E)) = 2 ^ (52 : ℤ) * 2 ^ ((E : ℤ) - 1098) := by
          rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      _ ≤ X * 2 ^ ((E : ℤ) - 1098) := mul_le_mul_of_nonneg_right hX' (by positivity)

/-- `B = ∛(2^i·s)·2^53` for `M = (2^52 + fr)·2^i`. -/
theorem bigB_eq (fr i : ℕ) :
    bigB ((2 ^ 52 + fr) * 2 ^ i) = cbrt (2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52)) * 2 ^ 53 := by
  unfold bigB
  have : (((2 ^ 52 + fr) * 2 ^ i : ℕ) : ℝ) * 2 ^ 107 =
      2 ^ i * (((2 ^ 52 + fr : ℕ) : ℝ) / 2 ^ 52) * (2 : ℝ) ^ (3 * (53 : ℤ)) := by
    push_cast; norm_num; ring
  rw [this, Mathri.Real.cbrt_mul, Mathri.Real.cbrt_two_zpow_three]; norm_num

end Mathri.Cbrt.F64
