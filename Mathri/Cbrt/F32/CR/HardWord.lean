/-
The words of `cbrtf_cr`'s cold path (`cbHard`): with `cb` the index of the nearest point of the
25-bit grid, `B = 2^24 + cb mod 2^24`, `X` the 24-bit significand of `x` and `X·2^s` within `2^62`
of `B³`, the program rounds `±z`, `z` the word `cb·2^28` nudged by one toward the side of `X·2^s`
against `B³` (`cbHard_eq`).
-/
module

public import Mathri.Cbrt.F32.Fn
public import Mathri.Cbrt.F32.Dec
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option maxRecDepth 8000 in
/-- **The cold path's binary64 on words.** -/
theorem cbHardZ_eq {wyn wdn : ℕ} (hwy : wyn < 2 ^ 64) (hwd : wdn < 2 ^ 64)
    {cb X B s : ℕ} (hcb : cb = (wyn % 2 ^ 63 + 2 ^ 27) / 2 ^ 28)
    (hX : X = (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29) (hB : B = 2 ^ 24 + cb % 2 ^ 24)
    (hs : wdn % 2 ^ 63 / 2 ^ 52 + 2095 = 3 * (cb / 2 ^ 24) + s) (hs2 : s < 64)
    (hcb1 : 1 ≤ cb) (hcb2 : cb < 2 ^ 35)
    (hδ1 : X * 2 ^ s < B * B * B + 2 ^ 62) (hδ2 : B * B * B < X * 2 ^ s + 2 ^ 62) :
    cbHardZ (BitVec.ofNat 64 wyn) (BitVec.ofNat 64 wdn) = ExecFloat.Binary.ofNatBits
      ((if X * 2 ^ s = B * B * B then cb * 2 ^ 28
        else if B * B * B < X * 2 ^ s then cb * 2 ^ 28 + 1 else cb * 2 ^ 28 - 1) +
        if wdn < 2 ^ 63 then 0 else 2 ^ 63) := by
  unfold cbHardZ
  simp only
  set wy := BitVec.ofNat 64 wyn
  set wd := BitVec.ofNat 64 wdn
  have hwyn : wy.toNat = wyn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwy]
  have hwdn : wd.toNat = wdn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwd]
  have hcbv : (((wy &&& 0x7fffffffffffffff#64) + 0x8000000#64) >>> 28).toNat = cb := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_and_mag64, hwyn,
      show (0x8000000#64).toNat = 2 ^ 27 from rfl, Nat.shiftRight_eq_div_pow, hcb,
      Nat.mod_eq_of_lt (show wyn % 2 ^ 63 + 2 ^ 27 < 2 ^ 64 by omega)]
  generalize ((wy &&& 0x7fffffffffffffff#64) + 0x8000000#64) >>> 28 = cbv at hcbv ⊢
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
  have hsv : (((wd >>> 52) &&& 0x7ff#64) - (cbv >>> 24) * 3#64 + 2095#64).toNat % 64 = s := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, hwdn, hcbv, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (3#64).toNat = 3 from rfl,
      show (2095#64).toNat = 2095 from rfl]
    omega
  rw [hsv]
  have hX24 : X < 2 ^ 24 := by omega
  have hB25 : B < 2 ^ 25 := by omega
  have hP : (Xv <<< s).toNat = X * 2 ^ s % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, hXv, Nat.shiftLeft_eq]
  have hC : (Bv * Bv * Bv).toNat = B * B * B % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hBv, Nat.mod_mul_mod]
  have hD : (Xv <<< s - Bv * Bv * Bv).toNat =
      (2 ^ 64 - B * B * B % 2 ^ 64 + X * 2 ^ s % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, hP, hC]
  generalize Xv <<< s - Bv * Bv * Bv = Dv at hD ⊢
  have hwb : (cbv <<< 28).toNat = cb * 2 ^ 28 := by
    rw [BitVec.toNat_shiftLeft, hcbv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hwb1 : (cbv <<< 28 + 1#64).toNat = cb * 2 ^ 28 + 1 := by
    rw [BitVec.toNat_add, hwb, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hwb2 : (cbv <<< 28 - 1#64).toNat = cb * 2 ^ 28 - 1 := by
    rw [BitVec.toNat_sub, hwb, show (1#64).toNat = 1 from rfl]; omega
  generalize X * 2 ^ s = P at hD hδ1 hδ2 ⊢
  generalize B * B * B = C at hD hδ1 hδ2 ⊢
  have hsg := signW hwd
  have hD0 : Dv = 0#64 ↔ P = C := by
    rw [← BitVec.toNat_inj, hD, show (0#64).toNat = 0 from rfl]; omega
  have hD1 : Dv.toNat < (0x8000000000000000#64).toNat ↔ C < P ∨ P = C := by
    rw [hD, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
  have hor : ∀ z : ℕ, z < 2 ^ 63 →
      z ||| (if wdn < 2 ^ 63 then 0 else 2 ^ 63) = z + if wdn < 2 ^ 63 then 0 else 2 ^ 63 := by
    intro z hz
    split_ifs
    · rw [Nat.or_zero, add_zero]
    · rw [Nat.or_two_pow_eq_add_of_lt hz]
  have key : ((if Dv = 0#64 then cbv <<< 28 else if Dv.toNat < (0x8000000000000000#64).toNat then
      cbv <<< 28 + 1#64 else cbv <<< 28 - 1#64) ||| (wd &&& 0x8000000000000000#64)).toNat =
      (if P = C then cb * 2 ^ 28 else if C < P then cb * 2 ^ 28 + 1 else cb * 2 ^ 28 - 1) +
        if wdn < 2 ^ 63 then 0 else 2 ^ 63 := by
    rw [BitVec.toNat_or, hsg]
    by_cases e0 : P = C
    · rw [ite_eq_left (hD0.2 e0), ite_eq_left e0, hwb]; exact hor _ (by omega)
    · rw [ite_eq_right (fun h => e0 (hD0.1 h)), ite_eq_right e0]
      by_cases e1 : C < P
      · rw [ite_eq_left (hD1.2 (.inl e1)), ite_eq_left e1, hwb1]; exact hor _ (by omega)
      · rw [ite_eq_right (fun h => (hD1.1 h).elim e1 e0), ite_eq_right e1, hwb2]
        exact hor _ (by omega)
  rw [key]

/-- **The cold path on words.** -/
theorem cbHard_eq (m : Mode) {wyn wdn : ℕ} (hwy : wyn < 2 ^ 64) (hwd : wdn < 2 ^ 64)
    {cb X B s : ℕ} (hcb : cb = (wyn % 2 ^ 63 + 2 ^ 27) / 2 ^ 28)
    (hX : X = (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29) (hB : B = 2 ^ 24 + cb % 2 ^ 24)
    (hs : wdn % 2 ^ 63 / 2 ^ 52 + 2095 = 3 * (cb / 2 ^ 24) + s) (hs2 : s < 64)
    (hcb1 : 1 ≤ cb) (hcb2 : cb < 2 ^ 35)
    (hδ1 : X * 2 ^ s < B * B * B + 2 ^ 62) (hδ2 : B * B * B < X * 2 ^ s + 2 ^ 62) :
    cbHard m (BitVec.ofNat 64 wyn) (BitVec.ofNat 64 wdn) = rndM m (ExecFloat.Binary.ofNatBits
      ((if X * 2 ^ s = B * B * B then cb * 2 ^ 28
        else if B * B * B < X * 2 ^ s then cb * 2 ^ 28 + 1 else cb * 2 ^ 28 - 1) +
        if wdn < 2 ^ 63 then 0 else 2 ^ 63)) := by
  unfold cbHard
  rw [cbHardZ_eq hwy hwd hcb hX hB hs hs2 hcb1 hcb2 hδ1 hδ2]

end Mathri.Cbrt.F32
