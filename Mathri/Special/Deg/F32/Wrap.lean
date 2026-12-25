/-
A binary32 `a ≥ 2^39` brought below `2^39` modulo 360 on its word: `2^12 ≡ 1 (mod 45)`, so scaling
`a = M·2^e` down by `2^(12j)` keeps it modulo 360 while `e - 12j ≥ 3`. The word loses `12j` in its
exponent field `E`, with `j = ⌊(E - 154)/12⌋ = ((E - 154)·43) >> 9`, which leaves `154 ≤ E < 166`:
the result is again a binary32, in `[2^27, 2^39)` (`dgW_spec`).
-/
module

public import Mathri.F32.Cmp
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Special.Deg

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of a positive finite binary32 (`ax`), brought below `2^39` modulo 360. -/
def dgW (ax : BitVec 32) : BitVec 32 :=
  if ax.toNat < (0x53000000#32).toNat then ax
  else ax - ((((ax >>> 23) - 154#32) * 43#32) >>> 9) * 0x06000000#32

private theorem step12 : ∀ m < 101, 12 * (43 * m / 512) ≤ m ∧ m < 12 * (43 * m / 512) + 12 := by
  decide

private theorem dgW_nat {n : ℕ} (h1 : 0x53000000 ≤ n) (h2 : n < 0x7f800000) :
    ∃ j : ℕ, (dgW (BitVec.ofNat 32 n)).toNat + 12 * j * 2 ^ 23 = n ∧
      154 * 2 ^ 23 ≤ (dgW (BitVec.ofNat 32 n)).toNat ∧
      (dgW (BitVec.ofNat 32 n)).toNat < 166 * 2 ^ 23 := by
  have hn : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s1, s2⟩ := step12 (n / 2 ^ 23 - 154) (by omega)
  refine ⟨43 * (n / 2 ^ 23 - 154) / 512, ?_⟩
  unfold dgW
  have hc : ¬ (BitVec.ofNat 32 n).toNat < (0x53000000#32).toNat := by
    rw [hn, show (0x53000000#32).toNat = 0x53000000 from rfl]; omega
  rw [ite_eq_right hc]
  have e1 : ((BitVec.ofNat 32 n) >>> 23 - 154#32).toNat = n / 2 ^ 23 - 154 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hn,
      show (154#32).toNat = 154 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  have e2 : ((((BitVec.ofNat 32 n) >>> 23 - 154#32) * 43#32) >>> 9).toNat =
      43 * (n / 2 ^ 23 - 154) / 512 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, e1, show (43#32).toNat = 43 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mul_comm _ 43, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, BitVec.toNat_mul, e2, hn,
    show (0x06000000#32).toNat = 12 * 2 ^ 23 from rfl]
  generalize 43 * (n / 2 ^ 23 - 154) / 512 = j at s1 s2
  omega

/-- `2^e·(2^(12j) - 1)` is a multiple of 360 for `e ≥ 3`. -/
private theorem dvd360 (e j : ℕ) : ∃ q : ℤ, (2 : ℤ) ^ (e + 3) * (2 ^ (12 * j) - 1) = 360 * q := by
  obtain ⟨s, hs⟩ : (4096 - 1 : ℤ) ∣ 4096 ^ j - 1 ^ j := sub_dvd_pow_sub_pow _ _ j
  refine ⟨2 ^ e * 91 * s, ?_⟩
  rw [pow_mul, show (2 : ℤ) ^ 12 = 4096 by norm_num]
  rw [one_pow] at hs
  rw [hs, pow_add]; ring

private theorem wordAbs_39 : F32.wordAbs32 0x53000000 = 2 ^ 39 := by
  unfold F32.wordAbs32; norm_num

set_option maxRecDepth 8000 in
/-- **The wrap**: a finite positive word goes to a finite one below `2^39`, the same modulo 360, and
to itself below `2^39`. -/
theorem dgW_spec {a : Binary32} (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h0 : 0 ≤ F32.val a) {b : Binary32}
    (hb : b = ExecFloat.Binary.ofNatBits (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))).toNat) :
    F32.Fin32 b ∧ ExecFloat.Binary.toNatBits b < 2 ^ 31 ∧
      dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits b) ∧
      0 ≤ F32.val b ∧ F32.val b < 2 ^ 39 ∧ (∃ q : ℤ, F32.val a = F32.val b + 360 * q) ∧
      (F32.val a < 2 ^ 39 → b = a) ∧ (2 ^ 39 ≤ F32.val a → 1 ≤ F32.val b ∧
        0x4d000000 ≤ ExecFloat.Binary.toNatBits b) := by
  set n := ExecFloat.Binary.toNatBits a with hn
  have hm : n % 2 ^ 31 = n := Nat.mod_eq_of_lt hw
  have hE := (F32.fin_iff_word a).1 ha
  rw [← hn] at hE
  have hnlt : n < 0x7f800000 := by omega
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 ha (c := 0x53000000) (by norm_num)
  rw [← hn, hm, abs_of_nonneg h0, wordAbs_39] at c1 c2 c3
  by_cases hs : n < 0x53000000
  · have e : dgW (BitVec.ofNat 32 n) = BitVec.ofNat 32 n := by
      unfold dgW; rw [ite_eq_left]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hs
    have hba : b = a := by
      rw [hb, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hn,
        ExecFloat.Binary.ofNatBits_toNatBits]
    subst hba
    exact ⟨ha, hw, e, h0, c1 hs, ⟨0, by simp⟩, fun _ => rfl,
      fun h => absurd (c1 hs) (not_lt.2 h)⟩
  · obtain ⟨j, j1, j2, j3⟩ := dgW_nat (not_lt.1 hs) hnlt
    set w := (dgW (BitVec.ofNat 32 n)).toNat with hwd
    have hbw : ExecFloat.Binary.toNatBits b = w := by
      rw [hb]; exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change w < 2 ^ 32; omega)
    have hbf : F32.Fin32 b := (F32.fin_iff_word b).2 (by rw [hbw]; omega)
    have vb := F32.val_of_word b hbf (by rw [hbw]; omega)
    have va := F32.val_of_word a ha (by rw [← hn]; omega)
    rw [hbw] at vb
    rw [← hn] at va
    rw [ite_eq_right (by omega), one_mul] at vb va
    have hb0 : 0 ≤ F32.val b := by rw [vb]; positivity
    have hblt : F32.val b < 2 ^ 39 := by
      obtain ⟨d1, -, -⟩ := F32.word_cmp32 hbf (c := 0x53000000) (by norm_num)
      rw [hbw, abs_of_nonneg hb0, wordAbs_39] at d1
      exact d1 (by omega)
    refine ⟨hbf, by rw [hbw]; omega, ?_, hb0, hblt, ?_, ?_, fun _ => ?_⟩
    · rw [hbw, hwd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · obtain ⟨e, he⟩ : ∃ e : ℕ, w / 2 ^ 23 % 256 = e + 3 + 150 := ⟨w / 2 ^ 23 - 153, by omega⟩
      obtain ⟨q, hq⟩ := dvd360 e j
      have he' : n / 2 ^ 23 % 256 = e + 3 + 12 * j + 150 := by omega
      have hf : n % 2 ^ 23 = w % 2 ^ 23 := by omega
      refine ⟨(2 ^ 23 + w % 2 ^ 23 : ℕ) * q, ?_⟩
      rw [va, vb, he, he', hf]
      have hq' : (2 : ℝ) ^ (e + 3) * (2 ^ (12 * j) - 1) = 360 * q := by exact_mod_cast hq
      have z1 : (2 : ℝ) ^ (((e + 3 + 150 : ℕ) : ℤ) - 150) = 2 ^ (e + 3) := by
        rw [← zpow_natCast]; congr 1; push_cast; ring
      have z2 : (2 : ℝ) ^ (((e + 3 + 12 * j + 150 : ℕ) : ℤ) - 150) = 2 ^ (e + 3) * 2 ^ (12 * j) := by
        rw [← pow_add, ← zpow_natCast]; congr 1; push_cast; ring
      rw [z1, z2, Int.cast_mul, Int.cast_natCast]
      linear_combination ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * hq'
    · intro h
      exfalso
      rcases Nat.lt_or_ge 0x53000000 n with h' | h'
      · linarith only [c3 h', h]
      · linarith only [c2 (by omega), h]
    · refine ⟨?_, by rw [hbw]; omega⟩
      rw [vb]
      have h1 : (1 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : (1 : ℝ) ≤ 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) :=
        one_le_zpow₀ (by norm_num) (by omega)
      exact one_le_mul_of_one_le_of_one_le h1 h2

end Mathri.Special.Deg
