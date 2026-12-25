/-
The scaling of `1/√x` by words, for every positive normal `x`: `y = x·4^-i` in `[1/2, 2)` is made from the
word of `x` (`yW`), and `-i`, added to the exponent field (`kW`, `addExp`), takes a result near `1/√y` to one
near `1/√x` (`range_spec`, `addExp_rn`). Four steps on words, beside the first operations on `y`.
-/
module

public import Mathri.Rsqrt.Spec
public import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `y`, from the word of `x`. -/
def yW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits
  ((w &&& 0x001fffffffffffff#64) ||| 0x3fe0000000000000#64).toNat

/-- `-i` in the exponent field. -/
def kW (w : BitVec 64) : BitVec 64 := 0x1ff0000000000000#64 - ((w &&& 0x7fe0000000000000#64) >>> 1)

/-- `z` with `k` added to its word. -/
def addExp (z : Binary64) (k : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (bits64 z + k).toNat

/-- The positive normal `x`, by the word. -/
def nRange (w : BitVec 64) : Prop :=
  (w - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat

instance (w : BitVec 64) : Decidable (nRange w) := inferInstanceAs (Decidable (_ < _))

/-! ## Words -/

theorem val_nw {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = wordAbs n := by
  have f := fin_of_word (n := n) (by omega)
  have b := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [b]; omega), b, wordVal, ite_eq_right (by omega)]

theorem wordAbs_shift {a b : ℕ} {k : ℤ} (h1 : a % 2 ^ 52 = b % 2 ^ 52)
    (h2 : ((b / 2 ^ 52 : ℕ) : ℤ) = ((a / 2 ^ 52 : ℕ) : ℤ) + k) :
    wordAbs b = wordAbs a * 2 ^ k := by
  unfold wordAbs
  rw [h1, h2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem yw_toNat (w : BitVec 64) :
    ((w &&& 0x001fffffffffffff#64) ||| 0x3fe0000000000000#64).toNat =
      1022 * 2 ^ 52 + w.toNat % 2 ^ 53 := by
  rw [BitVec.toNat_or, BitVec.toNat_and,
    show (0x001fffffffffffff#64).toNat = 2 ^ 53 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x3fe0000000000000#64).toNat = 2 ^ 53 * 511 from rfl, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), show 2 ^ 53 * 511 = 1022 * 2 ^ 52 by norm_num]

private theorem kw_toNat {w : BitVec 64} (h : w.toNat < 2 ^ 63) :
    (kW w).toNat = (2 ^ 64 + 511 * 2 ^ 52 - w.toNat / 2 ^ 53 * 2 ^ 52) % 2 ^ 64 := by
  have e : w.toNat &&& ((2 ^ 10 - 1) <<< 53) = ((w.toNat >>> 53) &&& (2 ^ 10 - 1)) <<< 53 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : 53 ≤ i
    · simp only [hi, decide_true, Bool.true_and, Nat.add_sub_cancel' hi]
    · simp only [hi, decide_false, Bool.false_and, Bool.and_false]
  unfold kW
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_and,
    show (0x7fe0000000000000#64).toNat = (2 ^ 10 - 1) <<< 53 from rfl, e,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (0x1ff0000000000000#64).toNat = 511 * 2 ^ 52 from rfl]
  omega

private theorem nRange_iff {w : BitVec 64} (h : nRange w) :
    2 ^ 52 ≤ w.toNat ∧ w.toNat < 2047 * 2 ^ 52 := by
  unfold nRange at h
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x7fe0000000000000#64).toNat = 2046 * 2 ^ 52 from rfl] at h
  have := w.isLt
  omega

/-- In the range `x` is positive and normal, and `y = x·4^(511 - j)`. -/
theorem range_spec {x : Binary64} (h : nRange (bits64 x)) :
    Fin64 x ∧ 0 < val x ∧ ∃ j : ℕ, j ≤ 1023 ∧
      (kW (bits64 x)).toNat = (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64 ∧
      Fin64 (yW (bits64 x)) ∧ 1 / 2 ≤ val (yW (bits64 x)) ∧ val (yW (bits64 x)) < 2 ∧
      rsqrtR (val x) = rsqrtR (val (yW (bits64 x))) * 2 ^ (511 - (j : ℤ)) := by
  obtain ⟨h1, h2⟩ := nRange_iff h
  have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hk := kw_toNat (w := bits64 x) (by omega)
  have hy := yw_toNat (bits64 x)
  rw [hb] at h1 h2 hk hy
  obtain ⟨fx, vx⟩ := val_nw h1 h2
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at fx vx
  obtain ⟨n, hn⟩ : ∃ n, n = ExecFloat.Binary.toNatBits x := ⟨_, rfl⟩
  rw [← hn] at h1 h2 hk hy vx
  obtain ⟨fy, vy⟩ := val_nw (n := 1022 * 2 ^ 52 + n % 2 ^ 53) (by omega) (by omega)
  have ey : yW (bits64 x) = ExecFloat.Binary.ofNatBits (1022 * 2 ^ 52 + n % 2 ^ 53) := by
    unfold yW; rw [hy]
  rw [ey]
  have b := wordAbs_bounds (1022 * 2 ^ 52 + n % 2 ^ 53)
  have p : 0 < wordAbs n := (two_zpow_pos _).trans_le (wordAbs_bounds n).1
  refine ⟨fx, by rw [vx]; exact p, n / 2 ^ 53, by omega, hk, fy, ?_, ?_, ?_⟩
  · rw [vy]
    refine le_trans ?_ b.1
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [vy]
    refine b.2.trans_le ?_
    calc _ ≤ (2 : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 := by norm_num
  · have e : wordAbs (1022 * 2 ^ 52 + n % 2 ^ 53) =
        wordAbs n * 2 ^ (2 * (511 - ((n / 2 ^ 53 : ℕ) : ℤ))) := wordAbs_shift (by omega) (by omega)
    rw [vx, vy, e]
    unfold rsqrtR
    have hp := two_zpow_pos (511 - ((n / 2 ^ 53 : ℕ) : ℤ))
    rw [two_mul, zpow_add₀ (by norm_num), ← sq, Real.sqrt_mul p.le, Real.sqrt_sq hp.le, mul_inv,
      mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

/-- `1/√y` for `y` in `[1/2, 2]`. -/
theorem rsqrtR_unit {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 2) : 2 / 3 ≤ rsqrtR y ∧ rsqrtR y ≤ 3 / 2 := by
  have hy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith only [h1])
  unfold rsqrtR
  constructor
  · rw [le_inv_comm₀ (by norm_num) hy0, Real.sqrt_le_left (by norm_num)]
    norm_num; linarith only [h2]
  · rw [inv_le_comm₀ hy0 (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith only [h1])

/-- **Scaling a correct rounding** to nearest of `v` in `[2/3, 3/2]`. -/
theorem addExp_rn {z : Binary64} {v : ℝ} {k : BitVec 64} {j : ℕ} (hj : j ≤ 1023)
    (hk : k.toNat = (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) (fz : Fin64 z)
    (hz : val z = Model.roundAt fmt v) (v1 : 2 / 3 ≤ v) (v2 : v ≤ 3 / 2) :
    Fin64 (addExp z k) ∧ val (addExp z k) = Model.roundAt fmt (v * 2 ^ (511 - (j : ℤ))) := by
  have z1 : 1 / 2 ≤ val z := by
    rw [hz]; exact rn_ge ⟨1, -1, by norm_num, by norm_num, by norm_num⟩ (by linarith only [v1])
  have z2 : val z ≤ 2 := by
    rw [hz]; exact rn_le ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by linarith only [v2])
  obtain ⟨-, w1⟩ := word_pos fz (by linarith only [z1])
  have vz := val_eq_wordVal fz (by omega)
  have hzt := toNatBits_lt64 z
  have e1 : addExp z k = ExecFloat.Binary.ofNatBits (bits64 z + k).toNat := rfl
  rw [e1, BitVec.toNat_add, bits64, BitVec.toNat_ofNat, hk]
  generalize ExecFloat.Binary.toNatBits z = n at *
  have n1 : 1022 * 2 ^ 52 ≤ n := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [← vz, wordVal, ite_eq_right (by norm_num), show wordAbs (1022 * 2 ^ 52) = 1 / 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, z1]
  have n2 : n ≤ 1024 * 2 ^ 52 := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [← vz, wordVal, ite_eq_right (by norm_num), show wordAbs (1024 * 2 ^ 52) = 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, z2]
  rw [show (n % 2 ^ 64 + (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) % 2 ^ 64 =
      n + 511 * 2 ^ 52 - j * 2 ^ 52 by omega]
  obtain ⟨f, e⟩ := val_nw (n := n + 511 * 2 ^ 52 - j * 2 ^ 52) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [wordVal, ite_eq_right (by omega)] at vz
  have v0 : 0 < v := by linarith only [v1]
  have hp := two_zpow_pos (511 - (j : ℤ))
  have l1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ v := (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 / 3 by norm_num).trans v1
  have l2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ v * 2 ^ (511 - (j : ℤ)) := by
    have a : (2 : ℝ) ^ (-512 : ℤ) ≤ 2 ^ (511 - (j : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 / 3 * 2 ^ (-512 : ℤ) := by norm_num
    exact b.trans (mul_le_mul v1 a (two_zpow_pos _).le v0.le)
  rw [e, wordAbs_shift (a := n) (k := 511 - (j : ℤ)) (by omega) (by omega), ← vz, hz,
    roundAt_mul_two_zpow _ (by rwa [abs_of_pos v0]) (by rwa [abs_of_pos (mul_pos v0 hp)])]

end Mathri.Rsqrt.F64
