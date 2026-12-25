/-
`z·R - 1` without FMA for a `z` whose last five bits are `0`, `R` with 28 bits after the point
(`Mathri.Compoundn.F32.FastRed`): with `z = zh + zl`, split at 29 bits,

    w = (zh·R - 1) + zl·R

has one rounding, the sum's, and is what the FMA gives (`cnfInN_val`).
-/
module

import Mathri.Pow.F64.Ma
public import Mathri.Compoundn.F32.FastRed
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.EFT
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.Log2.Table
import Mathri.Log2.Red
import Mathri.Real.Log2
import Mathri.Pow.F64.CR.SpecN

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Log2 (wAdd wOff l2_red_word f64_word l64TabOK l2TabP_spec l2EntryG_spec zLo zHi wordAbs_eq)
open Mathri.Pow Mathri.Pow.F32.Fast

set_option exponentiation.threshold 2000

/-- `w` for a binary64 `X`, without FMA. -/
def cnfInN (T : List (BitVec 64)) (X : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)
  let u := ix + wAdd
  let R := tab32 T (((u >>> 45).setWidth 32 &&& 127#32) <<< 1)
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - (u >>> 52) <<< 52 + 0x4000000000000000#64).toNat
  let zh : Binary64 := ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0xffffffffe0000000#64).toNat
  (zh * R + d64 wM1) + (z - zh) * R

/-- A binary64 in `[1/2, 2)` with its last five bits `0`, split at 29 bits. -/
private theorem split_z {zw : ℕ} (h1 : 1022 * 2 ^ 52 ≤ zw) (h2 : zw < 1024 * 2 ^ 52) (h5 : zw % 32 = 0) :
    ∃ (s : ℕ) (Mh Ml : ℕ), (s = 52 ∨ s = 53) ∧ Mh < 2 ^ 24 ∧ Ml < 2 ^ 24 ∧
      Fin64 (ExecFloat.Binary.ofNatBits zw : Binary64) ∧ Fin64 (ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29) : Binary64) = Mh * 2 ^ 29 / 2 ^ s ∧
      val (ExecFloat.Binary.ofNatBits zw : Binary64) = Mh * 2 ^ 29 / 2 ^ s + Ml * 2 ^ 5 / 2 ^ s := by
  obtain ⟨F, hF, e⟩ : ∃ F, F < 2 ^ 52 ∧ zw = zw / 2 ^ 52 * 2 ^ 52 + F := ⟨zw % 2 ^ 52, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E = zw / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hE] at e
  have hE' : E = 1022 ∨ E = 1023 := by omega
  obtain ⟨f1, v1⟩ := val_ofNatBits_normal false E F (by omega) (by omega) hF
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false E (F - F % 2 ^ 29) (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at f1 v1 f2 v2
  have e2 : zw - zw % 2 ^ 29 = E * 2 ^ 52 + (F - F % 2 ^ 29) := by omega
  refine ⟨1075 - E, (2 ^ 52 + F) / 2 ^ 29, F % 2 ^ 29 / 32, by omega, by omega, by omega, by rw [e]; exact f1,
    by rw [e2]; exact f2, ?_, ?_⟩
  · rw [e2, v2]
    have n : 2 ^ 52 + (F - F % 2 ^ 29) = (2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 := by omega
    rw [n]; push_cast
    rcases hE' with h | h <;> rw [h] <;> norm_num <;> ring
  · rw [e, v1]
    have n : 2 ^ 52 + F = (2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 + F % 2 ^ 29 / 32 * 2 ^ 5 := by omega
    rw [show ((2 ^ 52 + F : ℕ) : ℝ) = (((2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 + F % 2 ^ 29 / 32 * 2 ^ 5 : ℕ) : ℝ) from
      congrArg _ n]
    push_cast
    rcases hE' with h | h <;> rw [h] <;> norm_num <;> ring

private theorem grid53 {n : ℤ} {s : ℕ} (hn : |n| < 2 ^ 53) (hs : s ≤ 100) : OnGrid ((n : ℝ) / 2 ^ s) := by
  have := onGrid_of_int n (-(s : ℤ)) hn (by omega)
  rwa [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at this

set_option maxRecDepth 8000 in
/-- **`w` without FMA** for an `X` whose last five bits are `0`. -/
theorem cnfInN_val {R Lh Ll : List (BitVec 64)} (hT : l64TabOK R Lh Ll = true) {X : Binary64} (fX : Fin64 X)
    (h1 : (2 : ℝ) ^ (-30 : ℤ) ≤ val X) (h5 : ExecFloat.Binary.toNatBits X % 32 = 0) :
    Fin64 (cnfInN (fkTab R Lh Ll) X) ∧ val (cnfInN (fkTab R Lh Ll) X) = val (cnfIn (fkTab R Lh Ll) X).1 := by
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hbl, -, hval⟩ := Mathri.F64.pos_word fX (h0.trans h1)
  obtain ⟨b, hb⟩ : ∃ b, b = ExecFloat.Binary.toNatBits X := ⟨_, rfl⟩
  rw [← hb] at hval h5 hbl
  have hbf := word_fin fX
  rw [← hb] at hbf
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, hq, hi, hzw, -⟩ := l2_red_word b (by omega)
  obtain ⟨r, _, _, fR, vR, -, -, -, -, H⟩ := hrow j hj
  obtain ⟨c1, c2, r0, r1, ⟨nr, gr⟩, -, -, -, w1, -, -, -⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  have zz : 4602678819172646912 ≤ zw ∧ zw < 4611686018427387904 := by clear hbf hbl h5; constructor <;> omega
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  have i0 : (((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32).toNat = j := by
    rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hi
  have i1 : ((((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32) <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, i0, Nat.shiftLeft_eq]; omega
  have z5 : zw % 32 = 0 := by
    rw [← hzw, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hq, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show (0x4000000000000000#64).toNat = 0x4000000000000000 from rfl]
    omega
  unfold cnfInN cnfIn
  simp only [← hb, hzw]
  rw [tab32_get hlen i1 (by omega), show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  have hzb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits zw : Binary64) = zw := bits_lt64 _ (by omega)
  have hm : (BitVec.ofNat 64 zw &&& 0xffffffffe0000000#64).toNat = zw - zw % 2 ^ 29 := by
    have e : BitVec.ofNat 64 zw &&& 0xffffffffe0000000#64 = (BitVec.ofNat 64 zw >>> 29) <<< 29 := Mathri.Pow.F64.and_mask (by decide) _
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [hzb, hm]
  obtain ⟨s, Mh, Ml, hs, m1, m2, -, fh, vh, vs⟩ := split_z (le_trans (by norm_num) zz.1) (zz.2.trans_le (by norm_num)) z5
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw
  set zh : Binary64 := ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29)
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  have d1 : (zLo j : ℝ) ≤ val z := by
    rw [vz, zLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val z ≤ (zHi j : ℝ) := by
    rw [vz, zHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hw := w1 _ d1 d2
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (wd R j) + val (d64 wM1) = val z * r - 1 := by rw [fM.2, vR']; ring
  have fw := fma_fin fz fR' fM.1 (by rw [er]; exact hw.trans (by norm_num))
  clear hrow H hzw hq hi i0 i1 hm hzb hval hlen tR w1
  -- the entry
  have n0 : 0 < nr := by
    have : (0 : ℝ) < nr := by rw [gr] at r0; linarith only [r0]
    exact_mod_cast this
  have n1 : nr < 2 ^ 29 := by
    have : (nr : ℝ) < 2 ^ 29 := by rw [gr] at r1; linarith only [r1]
    exact_mod_cast this
  have Mh' : (Mh : ℤ) < 2 ^ 24 := by exact_mod_cast m1
  have Ml' : (Ml : ℤ) < 2 ^ 24 := by exact_mod_cast m2
  have ph : |(Mh : ℤ) * nr| < 2 ^ 53 := by
    rw [abs_of_nonneg (by positivity)]
    calc (Mh : ℤ) * nr < 2 ^ 24 * 2 ^ 29 := by
          exact mul_lt_mul'' Mh' n1 (by positivity) n0.le
      _ = 2 ^ 53 := by norm_num
  have pl : |(Ml : ℤ) * nr| < 2 ^ 53 := by
    rw [abs_of_nonneg (by positivity)]
    calc (Ml : ℤ) * nr < 2 ^ 24 * 2 ^ 29 := by
          exact mul_lt_mul'' Ml' n1 (by positivity) n0.le
      _ = 2 ^ 53 := by norm_num
  have s1 : 1 ≤ s := by omega
  -- `z - zh`
  have dl : val z - val zh = Ml * 2 ^ 5 / 2 ^ s := by rw [vs, vh]; ring
  have l24 : (Ml : ℝ) * 2 ^ 5 / 2 ^ s ≤ 1 / 2 ^ 23 := by
    have a : (Ml : ℝ) ≤ 2 ^ 24 := by exact_mod_cast m2.le
    rcases hs with h | h <;> rw [h] <;> linarith only [a]
  have l0 : (0 : ℝ) ≤ (Ml : ℝ) * 2 ^ 5 / 2 ^ s := by positivity
  have fl := sub_fin fz fh (by rw [dl, abs_of_nonneg l0]; exact l24.trans (by norm_num))
  have vl : val (z - zh) = Ml * 2 ^ 5 / 2 ^ s := by
    rw [sub_exact fl ?_, dl]
    rw [dl]
    have := grid53 (n := (Ml : ℤ) * 2 ^ 5) (s := s) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega)
    push_cast at this
    rw [show (2 : ℝ) ^ 5 = 32 by norm_num]; exact this
  -- the products
  have zh2 : |val zh * val (wd R j)| ≤ 4 := by
    have a : (Mh : ℝ) ≤ 2 ^ 24 := by exact_mod_cast m1.le
    have b0 : 0 ≤ val zh := by rw [vh]; positivity
    have b : val zh ≤ 2 := by rw [vh]; rcases hs with h | h <;> rw [h] <;> linarith only [a]
    rw [vR', abs_of_nonneg (mul_nonneg b0 r0.le)]
    exact (mul_le_mul b r1 r0.le (by norm_num)).trans (by norm_num)
  have gh : val zh * val (wd R j) = (((Mh : ℤ) * nr : ℤ) : ℝ) / 2 ^ (s - 1) := by
    rw [vh, vR', gr]; push_cast
    rcases hs with h | h <;> rw [h] <;> norm_num <;> ring
  have f1 := mul_fin fh fR' (zh2.trans (by norm_num))
  have v1 : val (zh * wd R j) = val zh * val (wd R j) := by
    rw [mul_val f1, roundAt_of_onGrid (by rw [gh]; exact grid53 ph (by omega))]
  have gl : val (z - zh) * val (wd R j) = (((Ml : ℤ) * nr : ℤ) : ℝ) / 2 ^ (s + 23) := by
    rw [vl, vR', gr]; push_cast
    rcases hs with h | h <;> rw [h] <;> norm_num <;> ring
  have bl : |val (z - zh) * val (wd R j)| ≤ 1 / 2 ^ 22 := by
    rw [vl, vR', abs_of_nonneg (mul_nonneg l0 r0.le)]
    exact (mul_le_mul l24 r1 r0.le (by norm_num)).trans (by norm_num)
  have f2 := mul_fin fl fR' (bl.trans (by norm_num))
  have v2 : val ((z - zh) * wd R j) = val (z - zh) * val (wd R j) := by
    rw [mul_val f2, roundAt_of_onGrid (by rw [gl]; exact grid53 pl (by omega))]
  -- `zh·R - 1`
  have sum : val (zh * wd R j) + val (d64 wM1) + val ((z - zh) * wd R j) = val z * r - 1 := by
    rw [v1, v2, fM.2, vR', vl, show val z = val zh + Ml * 2 ^ 5 / 2 ^ s by rw [← dl]; ring]; ring
  have ba : |val (zh * wd R j) + val (d64 wM1)| ≤ 1 / 128 := by
    have := abs_sub (val (zh * wd R j) + val (d64 wM1) + val ((z - zh) * wd R j)) (val ((z - zh) * wd R j))
    rw [add_sub_cancel_right, sum, v2] at this
    linarith only [this, hw, bl]
  have f3 := add_fin f1 fM.1 (ba.trans (by norm_num))
  have v3 : val (zh * wd R j + d64 wM1) = val (zh * wd R j) + val (d64 wM1) := by
    have g : val (zh * wd R j) + val (d64 wM1) = (((Mh : ℤ) * nr - 2 ^ (s - 1) : ℤ) : ℝ) / 2 ^ (s - 1) := by
      rw [v1, gh, fM.2, eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]; push_cast; ring
    refine add_exact f3 ?_
    rw [g]
    refine grid53 ?_ (by omega)
    rw [g, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s - 1)), div_le_iff₀ (by positivity)] at ba
    have : |(((Mh : ℤ) * nr - 2 ^ (s - 1) : ℤ) : ℝ)| < 2 ^ 53 := by
      refine ba.trans_lt ?_
      rcases hs with h | h <;> rw [h] <;> norm_num
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have f4 := add_fin f3 f2 (by rw [v3, sum]; exact hw.trans (by norm_num))
  exact ⟨f4, by rw [add_val f4, v3, sum, fma_val fw, er]⟩

end Mathri.Compoundn.F32
