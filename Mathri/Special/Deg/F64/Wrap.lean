/-
A binary64 `a ≥ 2^55` brought below `2^67` modulo 360 on its word, as `Mathri.Special.Deg.F32.Wrap` does in
binary32: the exponent field `E` loses `12j`, `j = ⌊(E - 1078)/12⌋ = ((E - 1078)·21846) >> 18`, which
leaves `1078 ≤ E < 1090`: the result is a multiple of 8 in `[2^55, 2^67)`, equal to `a` modulo 360,
as `2^12 ≡ 1 (mod 45)` (`dhW_spec`).
-/
module

public import Mathri.F64.Bits
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of a positive finite binary64 (`ax`), brought below `2^67` modulo 360. -/
def dhW (ax : BitVec 64) : BitVec 64 :=
  if ax.toNat < (0x4360000000000000#64).toNat then ax
  else ax - ((((ax >>> 52) - 1078#64) * 21846#64) >>> 18) * 0x00c0000000000000#64

private theorem step12 : ∀ m < 969, 12 * (21846 * m / 2 ^ 18) ≤ m ∧ m < 12 * (21846 * m / 2 ^ 18) + 12 := by
  decide +kernel

private theorem dhW_nat {n : ℕ} (h1 : 0x4360000000000000 ≤ n) (h2 : n < 0x7ff0000000000000) :
    ∃ j : ℕ, (dhW (BitVec.ofNat 64 n)).toNat + 12 * j * 2 ^ 52 = n ∧
      1078 * 2 ^ 52 ≤ (dhW (BitVec.ofNat 64 n)).toNat ∧
      (dhW (BitVec.ofNat 64 n)).toNat < 1090 * 2 ^ 52 := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s1, s2⟩ := step12 (n / 2 ^ 52 - 1078) (by omega)
  refine ⟨21846 * (n / 2 ^ 52 - 1078) / 2 ^ 18, ?_⟩
  unfold dhW
  have hc : ¬ (BitVec.ofNat 64 n).toNat < (0x4360000000000000#64).toNat := by
    rw [hn, show (0x4360000000000000#64).toNat = 0x4360000000000000 from rfl]; omega
  rw [ite_eq_right hc]
  have e1 : ((BitVec.ofNat 64 n) >>> 52 - 1078#64).toNat = n / 2 ^ 52 - 1078 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hn,
      show (1078#64).toNat = 1078 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  have e2 : ((((BitVec.ofNat 64 n) >>> 52 - 1078#64) * 21846#64) >>> 18).toNat =
      21846 * (n / 2 ^ 52 - 1078) / 2 ^ 18 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, e1, show (21846#64).toNat = 21846 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mul_comm _ 21846, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, BitVec.toNat_mul, e2, hn,
    show (0x00c0000000000000#64).toNat = 12 * 2 ^ 52 from rfl]
  generalize 21846 * (n / 2 ^ 52 - 1078) / 2 ^ 18 = j at s1 s2
  omega

/-- `2^e·(2^(12j) - 1)` is a multiple of 360 for `e ≥ 3`. -/
theorem dvd360 (e j : ℕ) : ∃ q : ℤ, (2 : ℤ) ^ (e + 3) * (2 ^ (12 * j) - 1) = 360 * q := by
  obtain ⟨s, hs⟩ : (4096 - 1 : ℤ) ∣ 4096 ^ j - 1 ^ j := sub_dvd_pow_sub_pow _ _ j
  refine ⟨2 ^ e * 91 * s, ?_⟩
  rw [pow_mul, show (2 : ℤ) ^ 12 = 4096 by norm_num]
  rw [one_pow] at hs
  rw [hs, pow_add]; ring

set_option maxRecDepth 8000 in
/-- **The wrap**: a finite positive word goes to itself below `2^55`, and else to one of a multiple
of 8 in `[2^55, 2^67)`, the same modulo 360. -/
theorem dhW_spec {a : Binary64} (ha : Fin64 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (h0 : 0 ≤ val a) {b : Binary64}
    (hb : b = ExecFloat.Binary.ofNatBits (dhW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))).toNat) :
    dhW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) ∧
      Fin64 b ∧ ExecFloat.Binary.toNatBits b < 2 ^ 63 ∧
      ((ExecFloat.Binary.toNatBits b < 0x4360000000000000 ∧ b = a) ∨
        (0x4360000000000000 ≤ ExecFloat.Binary.toNatBits b ∧ 2 ^ 55 ≤ val b ∧ val b < 2 ^ 67 ∧
          ∃ q : ℤ, val a = val b + 360 * q)) := by
  set n := ExecFloat.Binary.toNatBits a with hn
  have hE := (fin_iff_word64 a).1 ha
  rw [← hn] at hE
  have hnlt : n < 0x7ff0000000000000 := by omega
  by_cases hs : n < 0x4360000000000000
  · have e : dhW (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
      unfold dhW; rw [ite_eq_left]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hs
    have hba : b = a := by
      rw [hb, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hn,
        ExecFloat.Binary.ofNatBits_toNatBits]
    subst hba
    exact ⟨e, ha, hw, .inl ⟨hs, rfl⟩⟩
  · obtain ⟨j, j1, j2, j3⟩ := dhW_nat (not_lt.1 hs) hnlt
    set w := (dhW (BitVec.ofNat 64 n)).toNat with hwd
    have hbw : ExecFloat.Binary.toNatBits b = w := by
      rw [hb]; exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change w < 2 ^ 64; omega)
    have hbf : Fin64 b := (fin_iff_word64 b).2 (by rw [hbw]; omega)
    have vb := val_of_word b hbf (by rw [hbw]; omega)
    have va := val_of_word a ha (by rw [← hn]; omega)
    rw [hbw] at vb
    rw [← hn] at va
    rw [ite_eq_right (by omega), one_mul] at vb va
    have hb0 : 0 ≤ val b := by rw [vb]; positivity
    refine ⟨?_, hbf, by rw [hbw]; omega, .inr ⟨by rw [hbw]; omega, ?_, ?_, ?_⟩⟩
    · rw [hbw, hwd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have := (le_abs_of_word hbf (T := 1078) (by norm_num) (by rw [hbw]; omega)).1
      rw [abs_of_nonneg hb0, show (2 : ℝ) ^ ((1078 : ℕ) - 1023 : ℤ) = 2 ^ 55 by norm_num] at this
      exact this
    · have := abs_lt_of_word hbf (T := 1090) (by norm_num) (by rw [hbw]; omega)
      rw [abs_of_nonneg hb0, show (2 : ℝ) ^ ((1090 : ℕ) - 1023 : ℤ) = 2 ^ 67 by norm_num] at this
      exact this
    · obtain ⟨e, he⟩ : ∃ e : ℕ, w / 2 ^ 52 % 2048 = e + 3 + 1075 := ⟨w / 2 ^ 52 - 1078, by omega⟩
      obtain ⟨q, hq⟩ := dvd360 e j
      have he' : n / 2 ^ 52 % 2048 = e + 3 + 12 * j + 1075 := by omega
      have hf : n % 2 ^ 52 = w % 2 ^ 52 := by omega
      refine ⟨(2 ^ 52 + w % 2 ^ 52 : ℕ) * q, ?_⟩
      rw [va, vb, he, he', hf]
      have hq' : (2 : ℝ) ^ (e + 3) * (2 ^ (12 * j) - 1) = 360 * q := by exact_mod_cast hq
      have z1 : (2 : ℝ) ^ (((e + 3 + 1075 : ℕ) : ℤ) - 1075) = 2 ^ (e + 3) := by
        rw [← zpow_natCast]; congr 1; push_cast; ring
      have z2 : (2 : ℝ) ^ (((e + 3 + 12 * j + 1075 : ℕ) : ℤ) - 1075) = 2 ^ (e + 3) * 2 ^ (12 * j) := by
        rw [← pow_add, ← zpow_natCast]; congr 1; push_cast; ring
      rw [z1, z2, Int.cast_mul, Int.cast_natCast]
      linear_combination ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * hq'

end Mathri.Special.Deg
