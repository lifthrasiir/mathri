/-
What the program of `Mathri.Pi.F32.Mod1.Fn` does with the kernel's value: `flip` negates by the
parity bit, `+ 0` keeps a nonzero value; the period identities of `sin` and `cos`; and the step
from an error `ε·|v| + η` to ulps.
-/
module

public import Mathri.Pi.F32.Mod1.Kernel
public import Mathri.Pi.F32.Spec

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the program needs of its kernel `K = kK nf c cs`. -/
structure KOK (nf : Bool) (c : Binary32) (cs : List Binary32) (ε : ℝ) : Prop where
  k : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
    Fin32 (kK nf c cs r) ∧
      |val (kK nf c cs r) - Real.sin (Real.pi * val r)| ≤ ε * |Real.sin (Real.pi * val r)| + η
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 2 ^ (-12 : ℤ)

/-- The sign `(-1)^n` as an `if` on the parity. -/
noncomputable def sgn (n : ℤ) : ℝ := if n % 2 = 1 then -1 else 1

theorem sgn_abs (n : ℤ) : |sgn n| = 1 := by unfold sgn; split_ifs <;> simp

theorem neg_one_zpow_sgn (n : ℤ) : (-1 : ℝ) ^ n = sgn n := by
  unfold sgn
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, ite_eq_right (by obtain ⟨k, hk⟩ := h; omega)]
  · rw [h.neg_one_zpow, ite_eq_left (by obtain ⟨k, hk⟩ := h; omega)]

/-- `sin(π(4M + n + r)) = (-1)^n·sin(πr)`. -/
theorem sin_shift (M n : ℤ) (r : ℝ) :
    Real.sin (Real.pi * (4 * M + (n + r))) = sgn n * Real.sin (Real.pi * r) := by
  have e : Real.pi * (4 * M + (n + r)) = Real.pi * r + ((4 * M + n : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [e, Real.sin_add_int_mul_pi, neg_one_zpow_sgn]
  unfold sgn; congr 2; apply propext; omega

/-- `cos(π(4M + n + r)) = (-1)^n·cos(πr)`. -/
theorem cos_shift (M n : ℤ) (r : ℝ) :
    Real.cos (Real.pi * (4 * M + (n + r))) = sgn n * Real.cos (Real.pi * r) := by
  have e : Real.pi * (4 * M + (n + r)) = Real.pi * r + ((4 * M + n : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [e, Real.cos_add_int_mul_pi, neg_one_zpow_sgn]
  unfold sgn; congr 2; apply propext; omega

/-! ## Words -/

theorem shl31 (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w <<< 31) = if w % 2 = 1 then 0x80000000#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftLeft_eq]
  split_ifs with h
  · show w * 2 ^ 31 % 2 ^ 32 = 2 ^ 31; omega
  · show w * 2 ^ 31 % 2 ^ 32 = 0; omega

/-- **`flip`**: `y`, negated when the low bit of `t`'s word is set. -/
theorem flip_eq (y t : Binary32) :
    flip y t = if ExecFloat.Binary.toNatBits t % 2 = 1 then -y else y := by
  unfold flip
  rw [shl31 _ (bits32_lt t)]
  split_ifs
  · exact ofNatBits_xor_sign y
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt y),
      ExecFloat.Binary.ofNatBits_toNatBits]

theorem flip_spec {y : Binary32} (hy : Fin32 y) (t : Binary32) {n : ℤ}
    (hn : (ExecFloat.Binary.toNatBits t : ℤ) % 2 = n % 2) :
    Fin32 (flip y t) ∧ val (flip y t) = sgn n * val y := by
  rw [flip_eq]
  unfold sgn
  by_cases h : ExecFloat.Binary.toNatBits t % 2 = 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    exact ⟨neg_fin hy, by rw [val_neg hy]; ring⟩
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    exact ⟨hy, by ring⟩

theorem zero_dec : Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits 0 : Binary32) = ((0 : ℚ) : ℝ) :=
  F32.of_decodes (by decide +kernel)

/-- `x + (+0)` keeps the value. -/
theorem add_zero_val {x : Binary32} (hx : Fin32 x) (hx2 : |val x| ≤ 2) :
    Fin32 (x + ExecFloat.Binary.ofNatBits 0) ∧ val (x + ExecFloat.Binary.ofNatBits 0) = val x := by
  obtain ⟨zf, zv⟩ := zero_dec
  push_cast at zv
  have hf : Fin32 (x + ExecFloat.Binary.ofNatBits 0) := add_fin hx zf (by
    rw [zv, add_zero]; exact hx2.trans (by norm_num))
  exact ⟨hf, by rw [add_val hf, zv, add_zero, roundAt_of_onGrid (onGrid_val hx)]⟩

/-! ## Ulps -/

/-- An error `ε·|v| + η` is within `ε·2^24 + 1/2` ulp of a nonzero `v`. -/
theorem acc_of_err {y : Binary32} (hy : Fin32 y) {v ε : ℝ} {p : ℤ} (hv : v ≠ 0) (hε : 0 ≤ ε)
    (h : |val y - v| ≤ ε * |v| + η) (hp : ε * 2 ^ 24 + 1 / 2 ≤ 2 ^ p) : Acc32 (some p) y v := by
  refine ⟨hy, h.trans ?_⟩
  have hU1 := ulp_ge v
  have hU2 := ulp_ge_min hv
  have hU0 : 0 ≤ ulp v := le_trans (by positivity) hU2
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 2 * η by rw [η_eq]; norm_num] at hU2
  have h1 : ε * |v| ≤ ε * 2 ^ 24 * ulp v := by
    have := mul_le_mul_of_nonneg_left hU1 hε
    nlinarith only [this]
  have h2 := mul_le_mul_of_nonneg_right hp hU0
  nlinarith only [h1, h2, hU2]

end Mathri.Pi.Mod1
