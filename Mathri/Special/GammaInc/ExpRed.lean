/-
The reduction of the exponent: `x = xs·2^k` and the row `i` of the logarithm's table from the word of `q = x/a` (`redT`), with the conditions
`ERed` of `ePair_near`. A subnormal `x` comes scaled: `xN = x·2^off`.
-/
module

public import Mathri.Special.GammaInc.ExpE
public import Mathri.F64.Cvt
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.Special.F64.LogCell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `q` from the start of the table. -/
def redT (q : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) - 4604525998707310592#64
/-- The exponent `k`. -/
def redK (q : Binary64) : BitVec 64 := (redT q).sshiftRight 52
/-- The row. -/
def redI (q : Binary64) : BitVec 64 := (redT q) >>> 46 &&& 63#64
/-- `x·2^-k`. -/
def redX (q x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - redK q <<< 52).toNat

private theorem between {y z l h e : ℝ} (d : |z - y| ≤ e) (h1 : l ≤ y) (h2 : y ≤ h) : l - e ≤ z ∧ z ≤ h + e := by
  have := abs_le.1 d; constructor <;> linarith only [this.1, this.2, h1, h2]

/-- The parts of a word `W` from `A`, by its difference `T` as a word. -/
private theorem split_nat {W A T : ℕ} (hA : A < 2 ^ 62) (_h2 : W < 2 ^ 63) (hT : T = (2 ^ 64 - A + W) % 2 ^ 64) :
    ∃ f : ℕ, f < 2 ^ 46 ∧ (W : ℤ) = A + ((W : ℤ) - A) / 2 ^ 52 * 2 ^ 52 + ((T / 2 ^ 46 % 64 : ℕ) : ℤ) * 2 ^ 46 + f :=
  ⟨T % 2 ^ 46, by omega, by omega⟩

private theorem tl_fin {i : ℕ} (h : i < 65) : isFinW (tlC + i * 2 ^ 46) = true := by
  have : ∀ i < 65, isFinW (tlC + i * 2 ^ 46) = true := by decide +kernel
  exact this i h

/-- The word of a normal positive number. -/
private theorem word_pos {q : Binary64} (fq : Fin64 q) (h : 2 ^ (-1022 : ℤ) ≤ val q) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits q ∧ ExecFloat.Binary.toNatBits q < 2 ^ 63 ∧ val q = wordAbs (ExecFloat.Binary.toNatBits q) := by
  have q0 : 0 < val q := (two_zpow_pos _).trans_le h
  have hs : ExecFloat.Binary.toNatBits q < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign q fq).2.1 (not_lt.1 h); linarith only [this, q0]
  have hl : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits q := by
    by_contra hc
    have := (word_cmp fq (c := 2 ^ 52) le_rfl).1 (by rw [Nat.mod_eq_of_lt hs]; omega)
    rw [abs_of_pos q0] at this
    have e : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [e] at this; linarith only [this, h]
  refine ⟨hl, hs, ?_⟩
  have := val_word fq (by rw [Nat.mod_eq_of_lt hs]; exact hl)
  rwa [ite_eq_left hs, one_mul, Nat.mod_eq_of_lt hs] at this

/-- The parts of the word. -/
private theorem word_split {q : Binary64} (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits q) (h2 : ExecFloat.Binary.toNatBits q < 2 ^ 63) :
    (redI q).toNat < 64 ∧ ∃ f : ℕ, f < 2 ^ 46 ∧
      (ExecFloat.Binary.toNatBits q : ℤ) = 4604525998707310592 + (redK q).toInt * 2 ^ 52 + (redI q).toNat * 2 ^ 46 + f := by
  have tN : (redT q).toNat = (2 ^ 64 - 4604525998707310592 + ExecFloat.Binary.toNatBits q) % 2 ^ 64 := by
    unfold redT; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have tI : (redT q).toInt = ExecFloat.Binary.toNatBits q - 4604525998707310592 := by rw [BitVec.toInt_eq_toNat_cond, tN]; split <;> omega
  have kI : (redK q).toInt = (redT q).toInt / 2 ^ 52 := by unfold redK; rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_num
  have iN : (redI q).toNat = (redT q).toNat / 2 ^ 46 % 64 := by
    unfold redI
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [kI, iN, tI]
  generalize (redT q).toNat = T at tN
  generalize ExecFloat.Binary.toNatBits q = W at *
  clear tI kI iN h1
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  generalize hA : 4604525998707310592 = A at tN
  have := split_nat (by omega) h2 tN
  rw [← hA] at this
  exact_mod_cast this

/-- The shift of an exponent as an addition to the word. -/
private theorem shift_word (n : ℕ) (k : BitVec 64) : BitVec.ofNat 64 n - k <<< 52 = BitVec.ofNat 64 n + BitVec.ofInt 64 (-k.toInt * 2 ^ 52) := by
  have h : k <<< 52 = BitVec.ofInt 64 (k.toInt * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, Nat.shiftLeft_eq]
    have := k.isLt
    split <;> omega
  rw [h, neg_mul, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- The rounded quotient. -/
private theorem q_near {a ia x : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (x1 : 1 / 2 ^ 500 ≤ val x) (x2 : val x ≤ 2 ^ 498) :
    Fin64 (x * ia) ∧ |val (x * ia) - val x / val a| ≤ 1 / 2 ^ 51 * (val x / val a) := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) x1
  have I := inv_near fa a1 (a2.trans (by norm_num)) hi
  have D : |val x * val ia - val x / val a| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 400) * (val x / val a) := by
    rw [show val x * val ia - val x / val a = (val ia * val a - 1) * (val x / val a) by field_simp, abs_mul, abs_of_pos (div_pos x0 a0)]
    exact mul_le_mul_of_nonneg_right I (div_pos x0 a0).le
  have L : 1 / 2 ^ 998 ≤ val x / val a := by
    rw [le_div_iff₀ a0]; refine le_trans (mul_le_mul_of_nonneg_left a2 (by positivity)) (le_trans (le_of_eq ?_) x1); norm_num
  have U : val x / val a ≤ 2 ^ 498 := (div_le_self x0.le a1).trans x2
  generalize val x / val a = Q at *
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) L
  have P : |val x * val ia| ≤ (1 + 1 / 2 ^ 52) * Q := by
    have := abs_le_of_sub D; rw [abs_of_pos Q0] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 400 ≤ 1 / 2 ^ 52) Q0.le
    linarith only [this, k]
  obtain ⟨f, v, -⟩ := op_mul fx fi (P.trans ((mul_le_mul_of_nonneg_left U (by positivity)).trans (by norm_num)))
  refine ⟨f, ?_⟩
  have e := roundAt_err (val x * val ia)
  rw [← v] at e
  have t : η ≤ 1 / 2 ^ 60 * Q := by
    have k := mul_le_mul_of_nonneg_left L (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    refine le_trans ?_ k; unfold η; norm_num
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  rw [eu] at e
  have := abs_add_le (val (x * ia) - val x * val ia) (val x * val ia - Q)
  rw [sub_add_sub_cancel] at this
  have k := mul_le_mul_of_nonneg_left P (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 60 + (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 1 / 2 ^ 51) Q0.le
  linarith only [this, e, D, k, t, n]

/-- **The reduction.** -/
theorem red_near {a ia x xN : Binary64} {off : ℕ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fN : Fin64 xN) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (x0 : 0 < val x) (x2 : val x ≤ 2 ^ 498) (hN : val xN = val x * 2 ^ off) (n1 : 1 / 2 ^ 500 ≤ val xN)
    (n2 : val xN ≤ 2 ^ 498) (ho : off ≤ 600) (hl : 1 / 2 ^ 1190 ≤ val x / val a) :
    ERed a ia x (redX (xN * ia) xN) (cvt64F (redK (xN * ia) - BitVec.ofNat 64 off)) (redI (xN * ia)).toNat ((redK (xN * ia)).toInt - off) := by
  have a0 : 0 < val a := by linarith only [a1]
  have N0 : 0 < val xN := lt_of_lt_of_le (by positivity) n1
  obtain ⟨fq, eq⟩ := q_near fa fi fN a1 a2 hi n1 n2
  generalize xN * ia = q at *
  have L : 1 / 2 ^ 998 ≤ val xN / val a := by
    rw [le_div_iff₀ a0]; refine le_trans (mul_le_mul_of_nonneg_left a2 (by positivity)) (le_trans (le_of_eq ?_) n1); norm_num
  obtain ⟨e1, e2⟩ := abs_le.1 eq
  obtain ⟨w1, w2, w3⟩ := word_pos fq (by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - 1 / 2 ^ 51) * (1 / 2 ^ 998) := by norm_num
    have k := mul_le_mul_of_nonneg_left L (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 51)
    exact this.trans (k.trans (by linarith only [e1])))
  obtain ⟨i64, f, hf, W⟩ := word_split w1 w2
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits q)
  rw [← w3] at b1 b2
  set k := (redK q).toInt with hk
  have q0 : 0 < val q := (two_zpow_pos _).trans_le b1
  -- `q·2^-k` is in the table's range
  have s1 : (2 : ℝ) ^ (-1 : ℤ) ≤ val q * 2 ^ (-k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b1 (two_zpow_pos _).le)
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have s2 : val q * 2 ^ (-k) < 2 ^ (1 : ℤ) := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right b2 (two_zpow_pos _)) ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have up : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q := le_trans (zpow_le_zpow_right₀ one_le_two (by omega)) b1
  obtain ⟨g1, g2⟩ := scale_word fq (-k) qn (lo.trans s1) (s2.trans_le up)
  -- its word
  set y : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) + BitVec.ofInt 64 (-k * 2 ^ 52)).toNat with hy
  have yw : ExecFloat.Binary.toNatBits y = tlC + (redI q).toNat * 2 ^ 46 + f := by
    rw [hy, toNatBits_ofNatBits_lt _ (by have := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) + BitVec.ofInt 64 (-k * 2 ^ 52)).isLt; omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    unfold tlC; omega
  have y0 : 0 < val y := by rw [g2]; exact mul_pos q0 (two_zpow_pos _)
  have y1 : (dq (tlC + (redI q).toNat * 2 ^ 46) : ℝ) ≤ val y := by
    have := word_ge g1 (c := tlC + (redI q).toNat * 2 ^ 46) (by unfold tlC; omega) (by rw [yw, Nat.mod_eq_of_lt (by unfold tlC; omega)]; omega)
    rwa [LogRow.wordAbs_dq (tl_fin (by omega)) (by unfold tlC; omega) (by unfold tlC; omega), abs_of_pos y0] at this
  have y2 : val y ≤ dq (tlC + ((redI q).toNat + 1) * 2 ^ 46) := by
    have := (word_cmp g1 (c := tlC + ((redI q).toNat + 1) * 2 ^ 46) (by unfold tlC; omega)).1 (by rw [yw, Nat.mod_eq_of_lt (by unfold tlC; omega)]; omega)
    rw [LogRow.wordAbs_dq (tl_fin (by omega)) (by unfold tlC; omega) (by unfold tlC; omega), abs_of_pos y0] at this
    exact this.le
  -- `xs`
  have c0 : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos _
  have ez : val xN * 2 ^ (-k) / val a = val xN / val a * 2 ^ (-k) := by ring
  have d : |val xN * 2 ^ (-k) / val a - val y| ≤ 1 / 2 ^ 40 := by
    rw [ez, g2, ← sub_mul, abs_mul, abs_of_pos c0, abs_sub_comm]
    have k1 := mul_le_mul_of_nonneg_right eq c0.le
    have k2 : val xN / val a ≤ 2 * val q := by linarith only [e1, div_pos N0 a0]
    have k3 := mul_le_mul_of_nonneg_right k2 c0.le
    rw [zpow_one] at s2
    linarith only [k1, k3, s2]
  have xs1 : 1 / 4 ≤ val xN * 2 ^ (-k) := by
    rw [zpow_neg_one] at s1; rw [← g2] at s1
    have k1 := (abs_le.1 d).1
    have k2 : 1 / 4 ≤ val xN * 2 ^ (-k) / val a := by linarith only [k1, s1]
    rw [le_div_iff₀ a0] at k2; linarith only [k2, a1]
  have xs2 : val xN * 2 ^ (-k) < 2 ^ (1024 : ℤ) := by
    rw [zpow_one] at s2; rw [← g2] at s2
    have k1 := (abs_le.1 d).2
    have k2 : val xN * 2 ^ (-k) / val a ≤ 3 := by linarith only [k1, s2]
    rw [div_le_iff₀ a0] at k2
    refine lt_of_le_of_lt (k2.trans (mul_le_mul_of_nonneg_left a2 (by norm_num))) ?_; norm_num
  obtain ⟨h1, h2⟩ := scale_word fN (-k) (le_trans (by norm_num) n1) (le_trans (by norm_num) xs1) xs2
  rw [← shift_word] at h1 h2
  change Fin64 (redX q xN) at h1
  change val (redX q xN) = _ at h2
  obtain ⟨c1, c2⟩ := between d y1 y2
  rw [← h2] at c1 c2
  have hx : val x = val (redX q xN) * 2 ^ (k - off) := by
    rw [h2, hN, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_add₀ (by norm_num), show (off : ℤ) + (-k + (k - off)) = 0 by ring,
      zpow_zero, mul_one]
  have hK : |k - (off : ℤ)| ≤ 1200 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, cell⟩ := tl_row i64
    obtain ⟨-, r1, r2, -⟩ := cell _ c1 c2
    have ex : val x / val a = val (redX q xN) / val a * 2 ^ (k - off) := by rw [hx]; ring
    have p := two_zpow_pos (k - off)
    rw [ex] at hl
    have u1 : val (redX q xN) / val a * 2 ^ (k - off) ≤ 2 ^ 498 := by rw [← ex]; exact (div_le_self x0.le a1).trans x2
    rw [abs_le]; constructor
    · by_contra c
      have m : (2 : ℝ) ^ (k - off) ≤ 2 ^ (-1201 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have m2 := mul_le_mul r2 m p.le (by norm_num)
      have m3 : (143 / 100 : ℝ) * 2 ^ (-1201 : ℤ) < 1 / 2 ^ 1190 := by norm_num
      linarith only [hl, m2, m3]
    · by_contra c
      have m : (2 : ℝ) ^ (500 : ℤ) ≤ 2 ^ (k - off) := zpow_le_zpow_right₀ one_le_two (by omega)
      have m2 := mul_le_mul r1 m (two_zpow_pos _).le (le_trans (by norm_num) r1)
      have m3 : (2 : ℝ) ^ 498 < 69 / 100 * 2 ^ (500 : ℤ) := by norm_num
      linarith only [u1, m2, m3]
  have kI : (redK q - BitVec.ofNat 64 off).toInt = k - off := by
    have a := abs_le.1 hK
    have o2 : (BitVec.ofNat 64 off).toInt = off := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
    rw [BitVec.toInt_sub, o2, ← hk, Int.bmod_eq_of_le (by omega) (by omega)]
  obtain ⟨j1, j2⟩ := cvt64_spec (redK q - BitVec.ofNat 64 off)
  rw [kI, roundAt_of_onGrid (onGrid_int _ (lt_of_le_of_lt hK (by norm_num)))] at j2
  exact ⟨fa, fi, fx, h1, j1, a1, a2, hi, x0, x2, hx, j2, hK, i64, c1, c2⟩

end Mathri.Special.GammaInc
