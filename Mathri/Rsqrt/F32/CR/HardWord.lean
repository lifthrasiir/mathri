/-
The words of `rsqrtf_cr`'s cold path (`rsHard`): with `cb` the index of the nearest point of the
25-bit grid, `B = 2^24 + cb mod 2^24`, `X` the 24-bit significand of `x` and `X·B²` within `2^63`
of a multiple `P` of `2^64` (the power `2^K` of the exact relation), the program rounds `z`, the
word `cb·2^28` nudged by one toward the side of `P` against `X·B²` (`rsHard_eq`).
-/
module

public import Mathri.Rsqrt.F32.CR.Fn

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option maxRecDepth 8000 in
/-- **The cold path's binary64 on words.** -/
theorem rsHardZ_eq {wyn wdn : ℕ} (hwy : wyn < 2 ^ 63) (hwd : wdn < 2 ^ 64)
    {cb X B P : ℕ} (hcb : cb = (wyn + 2 ^ 27) / 2 ^ 28)
    (hX : X = (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29) (hB : B = 2 ^ 24 + cb % 2 ^ 24)
    (hcb1 : 1 ≤ cb) (hP : P % 2 ^ 64 = 0)
    (hδ1 : X * B * B < P + 2 ^ 63) (hδ2 : P < X * B * B + 2 ^ 63) :
    rsHardZ (BitVec.ofNat 64 wyn) (BitVec.ofNat 64 wdn) = ExecFloat.Binary.ofNatBits
      (if X * B * B = P then cb * 2 ^ 28
        else if P < X * B * B then cb * 2 ^ 28 - 1 else cb * 2 ^ 28 + 1) := by
  unfold rsHardZ
  simp only
  set wy := BitVec.ofNat 64 wyn
  set wd := BitVec.ofNat 64 wdn
  have hwyn : wy.toNat = wyn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwdn : wd.toNat = wdn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwd]
  have hcbv : ((wy + 0x8000000#64) >>> 28).toNat = cb := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hwyn,
      show (0x8000000#64).toNat = 2 ^ 27 from rfl, Nat.shiftRight_eq_div_pow, hcb,
      Nat.mod_eq_of_lt (show wyn + 2 ^ 27 < 2 ^ 64 by omega)]
  generalize (wy + 0x8000000#64) >>> 28 = cbv at hcbv ⊢
  have hBv : ((cbv &&& 0xffffff#64) ||| 0x1000000#64).toNat = B := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hcbv, show (0xffffff#64).toNat = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x1000000#64).toNat = 2 ^ 24 from rfl,
      Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by norm_num)), hB]
    omega
  generalize (cbv &&& 0xffffff#64) ||| 0x1000000#64 = Bv at hBv ⊢
  have hXv : (((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29).toNat = X := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_and, hwdn,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
      Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftRight_eq_div_pow, hX]
    omega
  generalize ((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29 = Xv at hXv ⊢
  have hD : (Xv * Bv * Bv).toNat = X * B * B % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hXv, hBv, Nat.mod_mul_mod]
  generalize Xv * Bv * Bv = Dv at hD ⊢
  have hwb : (cbv <<< 28).toNat = cb * 2 ^ 28 := by
    rw [BitVec.toNat_shiftLeft, hcbv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hwb1 : (cbv <<< 28 + 1#64).toNat = cb * 2 ^ 28 + 1 := by
    rw [BitVec.toNat_add, hwb, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hwb2 : (cbv <<< 28 - 1#64).toNat = cb * 2 ^ 28 - 1 := by
    rw [BitVec.toNat_sub, hwb, show (1#64).toNat = 1 from rfl]; omega
  generalize X * B * B = N at hD hδ1 hδ2 ⊢
  have hD0 : Dv = 0#64 ↔ N = P := by
    rw [← BitVec.toNat_inj, hD, show (0#64).toNat = 0 from rfl]; omega
  have hD1 : Dv.toNat < (0x8000000000000000#64).toNat ↔ P < N ∨ N = P := by
    rw [hD, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
  have key : (if Dv = 0#64 then cbv <<< 28 else if Dv.toNat < (0x8000000000000000#64).toNat then
      cbv <<< 28 - 1#64 else cbv <<< 28 + 1#64).toNat =
      if N = P then cb * 2 ^ 28 else if P < N then cb * 2 ^ 28 - 1 else cb * 2 ^ 28 + 1 := by
    by_cases e0 : N = P
    · rw [ite_eq_left (hD0.2 e0), ite_eq_left e0, hwb]
    · rw [ite_eq_right (fun h => e0 (hD0.1 h)), ite_eq_right e0]
      by_cases e1 : P < N
      · rw [ite_eq_left (hD1.2 (.inl e1)), ite_eq_left e1, hwb2]
      · rw [ite_eq_right (fun h => (hD1.1 h).elim e1 e0), ite_eq_right e1, hwb1]
  rw [key]

/-- **The cold path on words.** -/
theorem rsHard_eq (m : Mode) {wyn wdn : ℕ} (hwy : wyn < 2 ^ 63) (hwd : wdn < 2 ^ 64)
    {cb X B P : ℕ} (hcb : cb = (wyn + 2 ^ 27) / 2 ^ 28)
    (hX : X = (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29) (hB : B = 2 ^ 24 + cb % 2 ^ 24)
    (hcb1 : 1 ≤ cb) (hP : P % 2 ^ 64 = 0)
    (hδ1 : X * B * B < P + 2 ^ 63) (hδ2 : P < X * B * B + 2 ^ 63) :
    rsHard m (BitVec.ofNat 64 wyn) (BitVec.ofNat 64 wdn) = rndM m (ExecFloat.Binary.ofNatBits
      (if X * B * B = P then cb * 2 ^ 28
        else if P < X * B * B then cb * 2 ^ 28 - 1 else cb * 2 ^ 28 + 1)) := by
  unfold rsHard
  rw [rsHardZ_eq hwy hwd hcb hX hB hcb1 hP hδ1 hδ2]

end Mathri.Rsqrt.F32
