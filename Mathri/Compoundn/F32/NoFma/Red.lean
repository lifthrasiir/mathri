/-
The reduction of the binary32 `compoundn` (`Mathri.Compoundn.F32.FastRed`) without FMA. `X = 1 + x` is a binary64 for
`2^-20 ≤ |x| ≤ 2^40`, with its last five bits `0`; for a larger `x` clearing them (`msk`) moves `log2 X ≥ 40` by little
more than its rounding does. Then `w` is what the FMA gives (`cnfInN_val`).
-/
module

import Mathri.Pow.F64.Ma
public import Mathri.Compoundn.F32.NoFma.Split
import Mathri.F32.EFT
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.Real.Log2
import Mathri.Pow.F64.CR.SpecN

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (wAdd l64TabOK)
open Mathri.Pow Mathri.Pow.F32.Fast

set_option exponentiation.threshold 2000

/-! ## The last bits -/

/-- `X` with its last five bits cleared. -/
def msk (X : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) &&& 0xffffffffffffffe0#64).toNat

private theorem msk_spec {X : Binary64} (fX : Fin64 X) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) :
    Fin64 (msk X) ∧ ExecFloat.Binary.toNatBits (msk X) % 32 = 0 ∧ val (msk X) ≤ val X ∧
      val X - val (msk X) ≤ 1 / 2 ^ 47 * val X ∧
      ∀ (N k : ℤ), |N| < 2 ^ 47 → val X = N * 2 ^ k → val (msk X) = val X := by
  obtain ⟨hb1, hb2, -⟩ := Mathri.F64.pos_word fX h1
  have hbf := word_fin fX
  have ex : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits X) : Binary64) = X :=
    ExecFloat.Binary.ofNatBits_toNatBits X
  obtain ⟨b, hb⟩ : ∃ b, b = ExecFloat.Binary.toNatBits X := ⟨_, rfl⟩
  unfold msk
  rw [← hb] at hb1 hb2 hbf ex ⊢
  have hm : (BitVec.ofNat 64 b &&& 0xffffffffffffffe0#64).toNat = b - b % 32 := by
    have e : BitVec.ofNat 64 b &&& 0xffffffffffffffe0#64 = (BitVec.ofNat 64 b >>> 5) <<< 5 := Mathri.Pow.F64.and_mask (by decide) _
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hm]
  obtain ⟨E, F, hE0, hE, hF, e⟩ : ∃ E F, 0 < E ∧ E < 2047 ∧ F < 2 ^ 52 ∧ b = E * 2 ^ 52 + F :=
    ⟨b / 2 ^ 52, b % 2 ^ 52, by omega, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨f1, v1⟩ := val_ofNatBits_normal false E F hE0 hE hF
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false E (F - F % 32) hE0 hE (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at f1 v1 f2 v2
  rw [show b - b % 32 = E * 2 ^ 52 + (F - F % 32) by omega]
  rw [e] at ex
  rw [ex] at v1
  have p := two_zpow_pos ((E : ℤ) - 1075)
  have c : ((F % 32 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (by omega : F % 32 ≤ 31)
  have c0 : (0 : ℝ) ≤ ((F % 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have n : ((2 ^ 52 + F : ℕ) : ℝ) = ((2 ^ 52 + (F - F % 32) : ℕ) : ℝ) + ((F % 32 : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; congr 1; omega
  have d : val X - val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + (F - F % 32)) : Binary64) =
      ((F % 32 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by rw [v1, v2, n]; ring
  refine ⟨f2, by rw [bits_lt64 _ (by omega)]; omega, ?_, ?_, fun N k hN hv => ?_⟩
  · linarith only [d, mul_nonneg c0 p.le]
  · rw [d, v1]
    have a : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + F : ℕ) : ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) F]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (c.trans (le_trans (by norm_num : (31 : ℝ) ≤ 1 / 2 ^ 47 * 2 ^ 52)
      (mul_le_mul_of_nonneg_left a (by positivity)))) p.le
  · -- `N·2^k` with 47 bits
    have k1 : ((E : ℤ) - 1075) + 5 ≤ k := by
      by_contra hc
      have a : (2 : ℝ) ^ 52 * 2 ^ ((E : ℤ) - 1075) ≤ val X := by
        rw [v1]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) F]) p.le
      have b1 : (N : ℝ) ≤ 2 ^ 47 := by exact_mod_cast ((abs_lt.1 hN).2).le
      have b2 : (N : ℝ) < 2 ^ 47 := by exact_mod_cast (abs_lt.1 hN).2
      have g : (2 : ℝ) ^ k ≤ 2 ^ ((E : ℤ) - 1075 + 5) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num] at g
      have q := two_zpow_pos k
      have u1 := mul_lt_mul_of_pos_right b2 q
      rw [hv] at a
      linarith only [a, u1, g]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, k = (E : ℤ) - 1075 + 5 + t := ⟨(k - ((E : ℤ) - 1075 + 5)).toNat, by omega⟩
    have h : ((2 ^ 52 + F : ℕ) : ℝ) = ((N * 2 ^ t * 32 : ℤ) : ℝ) := by
      have : ((2 ^ 52 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) = ((N * 2 ^ t * 32 : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
        rw [← v1, hv, ht, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast,
          show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
        push_cast; ring
      exact mul_right_cancel₀ p.ne' this
    have h' : ((2 ^ 52 + F : ℕ) : ℤ) = N * 2 ^ t * 32 := by exact_mod_cast h
    have z : F % 32 = 0 := by push_cast at h'; omega
    have z' : ((F % 32 : ℕ) : ℝ) = 0 := by rw [z, Nat.cast_zero]
    rw [z', zero_mul] at d
    exact (sub_eq_zero.1 d).symm

/-- `1 + x` has 47 bits. -/
private theorem one_add_rep {x : Binary32} (fx : Mathri.F32.Fin32 x) (h : -1 < Mathri.F32.val x)
    (h1 : (2 : ℝ) ^ (-20 : ℤ) ≤ |Mathri.F32.val x|) (h2 : Mathri.F32.val x ≤ 2 ^ 40) :
    ∃ N k : ℤ, |N| < 2 ^ 47 ∧ -200 ≤ k ∧ k ≤ 200 ∧ 1 + Mathri.F32.val x = N * 2 ^ k := by
  rcases le_or_gt 1 |Mathri.F32.val x| with g | g
  · have s1 : 1 ≤ Mathri.F32.val x := by
      rcases abs_cases (Mathri.F32.val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at g
      · exact g
      · linarith only [g, h]
    obtain ⟨m, e, hm, hb, he⟩ := Mathri.F32.onGrid_val fx
    generalize Mathri.F32.val x = s at *
    have m0 : 0 < m := by
      have : (0 : ℝ) < m := by
        by_contra hc
        rw [hm] at s1
        linarith only [s1, mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (two_zpow_pos e).le]
      exact_mod_cast this
    have mb : (m : ℤ) ≤ 2 ^ 24 := (le_abs_self m).trans hb.le
    rcases le_or_gt 0 e with e0 | e0
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le e0
      refine ⟨1 + m * 2 ^ t, 0, ?_, by norm_num, by norm_num, by
        rw [hm, zpow_natCast, zpow_zero]; push_cast; ring⟩
      have : ((1 + m * 2 ^ t : ℤ) : ℝ) ≤ 1 + 2 ^ 40 := by
        push_cast; rw [hm, zpow_natCast] at h2; linarith only [h2]
      have : (1 + m * 2 ^ t : ℤ) ≤ 1 + 2 ^ 40 := by exact_mod_cast this
      rw [abs_of_nonneg (by positivity)]
      exact this.trans_lt (by norm_num)
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, e = -(t : ℤ) := ⟨(-e).toNat, by omega⟩
      have c : (2 : ℝ) ^ t * 2 ^ (-(t : ℤ)) = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have u : (2 : ℤ) ^ t ≤ m := by
        have : (2 : ℝ) ^ t ≤ m := by
          rw [hm, ht] at s1
          have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 2 ^ t)
          rw [mul_one, mul_left_comm, c, mul_one] at this
          exact this
        exact_mod_cast this
      refine ⟨2 ^ t + m, e, ?_, by omega, by omega, by rw [hm, ht]; push_cast; rw [add_mul, c]⟩
      rw [abs_of_nonneg (by positivity)]
      calc (2 : ℤ) ^ t + m ≤ 2 ^ 24 + 2 ^ 24 := add_le_add (u.trans mb) mb
        _ < 2 ^ 47 := by norm_num
  · obtain ⟨m, hm⟩ := Mathri.F32.exists_int_of_le (Mathri.F32.onGrid_val fx) (-20) h1
    rw [show (-20 : ℤ) - 23 = -43 by norm_num] at hm
    have hm' := hm
    rw [show (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 by norm_num] at hm'
    refine ⟨2 ^ 43 + m, -43, ?_, by norm_num, by norm_num, ?_⟩
    · have : |((2 ^ 43 + m : ℤ) : ℝ)| < 2 ^ 47 := by
        rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat]
        rw [hm', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 43)] at g
        have := abs_add_le ((2 : ℝ) ^ 43) m
        rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 43)] at this
        linarith only [this, g]
      rw [← Int.cast_abs] at this; exact_mod_cast this
    · rw [hm, show (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 by norm_num]; push_cast; ring

/-! ## The reduction -/

/-- The logarithm of a large `V` next to `1 + s`. -/
private theorem big_log {s V v m : ℝ} (hs : 2 ^ 40 < s) (Xp : 2 ^ 40 * (999 / 1000) ≤ V)
    (h : |V - (1 + s)| ≤ 102 / 100 / 2 ^ 47 * (1 + s)) (ey : |m - v| ≤ 102 / 100 / 2 ^ 53 * |v|) :
    |m * Real.logb 2 (1 + s) - v * Real.logb 2 V| ≤ 1 / 2 ^ 51 * |v * Real.logb 2 V| := by
  have p2 : 0 < V := by linarith only [Xp]
  have h' := abs_le.1 h
  have d : |(1 + s - V) / V| ≤ 103 / 100 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos p2, div_le_iff₀ p2, abs_sub_comm]
    exact h.trans (by linarith only [h'.1, Xp, hs])
  have l := Mathri.Real.abs_logb2_one_add_le (d.trans (by norm_num))
  have e : Real.logb 2 (1 + s) = Real.logb 2 V + Real.logb 2 (1 + (1 + s - V) / V) := by
    have p1 : 0 < 1 + s := by linarith only [hs]
    have : 0 < 1 + (1 + s - V) / V := by
      rw [show 1 + (1 + s - V) / V = (1 + s) / V by field_simp; ring]; positivity
    rw [← Real.logb_mul p2.ne' this.ne']; congr 1; field_simp; ring
  have L1 : 39 ≤ Real.logb 2 V := (Real.le_logb_iff_rpow_le (by norm_num) p2).2 (by
    refine le_trans (le_of_eq ?_) ((by norm_num : (2 : ℝ) ^ 39 ≤ 2 ^ 40 * (999 / 1000)).trans Xp)
    rw [show (39 : ℝ) = ((39 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have L0 : 0 ≤ Real.logb 2 V := by linarith only [L1]
  rw [e]
  generalize Real.logb 2 (1 + (1 + s - V) / V) = l' at *
  generalize Real.logb 2 V = K at *
  have v0 := abs_nonneg v
  have nb : |m| ≤ 101 / 100 * |v| := by have := abs_le_of_sub ey; linarith only [this, v0]
  have t := abs_add_le ((m - v) * K) (m * l')
  rw [show (m - v) * K + m * l' = m * (K + l') - v * K by ring, abs_mul _ K, abs_mul _ l', abs_of_nonneg L0] at t
  have q1 := mul_le_mul_of_nonneg_right ey L0
  have q2 := mul_le_mul nb (by linarith only [l, d, L1] : |l'| ≤ 1449 / 1000 * (103 / 100 / 2 ^ 47) / 39 * K)
    (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg L0]
  linarith only [t, q1, q2, mul_nonneg v0 L0]


/-- `cnfRed` without FMA. -/
def cnfRedN (T : List (BitVec 64)) : FRed .u64 where
  g := cnfG
  red := .let_ "y" (.cvt64 (v# 0))
    -- ix, the word of X: [y, n, x]; u: [ix, y, n, x]; R: [u, ix, y, n, x]
    (.note (.rem "X = 1 + x less its last 5 bits; log2 X = kt + log2(1 + w), w = z*R[j] - 1 (exact)") <|
      .let_ "ix" (.and (.bits64 (.add64 (.f64 0x3ff0000000000000) (.ext (v# 2)))) (.word 0xffffffffffffffe0#64))
    (.let_ "u" (.iadd (v# 0) (.word wAdd))
    (.let_ "j" (.shl (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)) 1)
    -- z: [j, u, ix, y, n, x]; R: [z, j, …]; zh: [R, z, j, …]; w: [zh, R, z, j, u, ix, y, n, x]
    (.let_ "z" (.let_ "zz" (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
      (.let_ "R" (.ofBits64 (.table "" T (v# 1)))
      (.let_ "zh" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0xffffffffe0000000#64)))
      (.let_ "wX" (.add64 (.add64 (.mul64 (v# 0) (v# 1)) (.f64 wM1)) (.mul64 (.sub64 (v# 2) (v# 0)) (v# 1)))
      (.note (.rem "For |x| < 2^-20, w = x itself") <|
      .let_ "xd" (.ext (v# 9)) (.ite (.lt (.abs (v# 10)) (.f32 0x35800000)) (v# 0) (v# 1)))))))
    -- kt: [w, j, u, ix, y, n, x]
    (.let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 2) 52))) (.f64 wK2))
        (.ofBits64 (.table "" T (.iadd (v# 1) (.word 1#32)))))
    (.tcons (v# 5) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))

theorem cnfRedN_eval (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (cnfRedN T).red.evalP P0 (.cons n (.cons x .nil)) =
      (cvt64F n, if decide (ExecFloat.Binary.abs x < P0 0x35800000) then extF x
        else cnfInN T (msk (d64 0x3ff0000000000000 + extF x)), (cnfIn T (msk (d64 0x3ff0000000000000 + extF x))).2, ()) := by
  have e : ∀ X : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (msk X)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) &&& 0xffffffffffffffe0#64 := fun X => by
    unfold msk
    rw [bits_lt64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold cnfInN cnfIn
  simp only [cnfRedN, Exp.evalP, Env.get, e]
  rfl

theorem cnfRedN_ok {R Lh Ll : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) :
    (cnfRedN (fkTab R Lh Ll)).OK fun x n => n.toInt * Real.logb 2 (1 + Mathri.F32.val x) := by
  intro x n h
  obtain ⟨fx, x0, x3, h0⟩ := cnfG_dom h
  obtain ⟨fy, ey, y0, by'⟩ := cvt64_near h0
  have by' := by'.trans (by norm_num : _ ≤ (2 : ℝ) ^ (128 : ℤ))
  obtain ⟨fX, mx, eX, vR, -⟩ := add_one fx x3
  have ab := above fx x3
  have eX : |val (d64 0x3ff0000000000000 + extF x) - (1 + Mathri.F32.val x)| ≤
      101 / 100 / 2 ^ 53 * (1 + Mathri.F32.val x) := by
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 / 2 ^ 53 * 2 ^ (-30 : ℤ) := by norm_num
    have t := t.trans (mul_le_mul_of_nonneg_left ab (by norm_num))
    refine eX.trans ((add_le_add le_rfl t).trans (le_of_eq (by ring)))
  have eX' := abs_le.1 eX
  have rep := one_add_rep fx x3
  rw [cnfRedN_eval]
  have y0' : 1 / 2 ^ 150 ≤ |val (cvt64F n)| := le_trans (by norm_num) y0
  have small := small_iff fx
  have tiny := tiny_le fx x0
  obtain ⟨fe, ve⟩ := ext_spec fx
  have xm := (le_abs_self _).trans (Mathri.F32.abs_val_le_max fx)
  have X30 : (2 : ℝ) ^ (-31 : ℤ) ≤ val (d64 0x3ff0000000000000 + extF x) := by
    have p30 : (0 : ℝ) < 2 ^ (-30 : ℤ) := by positivity
    rw [show (2 : ℝ) ^ (-31 : ℤ) = 2 ^ (-30 : ℤ) / 2 by norm_num]
    generalize (2 : ℝ) ^ (-30 : ℤ) = p at *
    linarith only [eX'.1, ab, p30]
  obtain ⟨fm, m5, m1, m2, m3⟩ := msk_spec fX ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans X30)
  simp only
  generalize Mathri.F32.val x = s at *
  by_cases hsm : decide (ExecFloat.Binary.abs x < P0 0x35800000) = true
  · -- `w = x`, `kt = 0`
    have g := small.1 hsm
    rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num] at g
    have g' := abs_lt.1 g
    obtain ⟨-, I⟩ := cnfIn_spec hL fm (by norm_num at ⊢; linarith only [eX'.1, g'.1, m2, m1])
      (le_trans (by linarith only [eX'.2, g'.2, m1] : _ ≤ (2 : ℝ)) (by norm_num))
    obtain ⟨fk, vk⟩ := I (abs_le.2 ⟨by linarith only [eX'.1, eX'.2, g'.1, g'.2, m2], by linarith only [eX'.2, g'.2, m1]⟩)
    obtain ⟨n1, -, n3, -⟩ := fk_near (X := 1 + s) (w := s) (kt := 0) (δ := 1 / 2 ^ 149) rfl rfl
      (g.le.trans (by norm_num)) (le_trans (le_of_eq (by norm_num)) tiny)
    refine ⟨Real.logb 2 (1 + s), ?_, fy, y0', by', ?_⟩
    · rw [ite_eq_left hsm]
      refine ⟨fe, fk, by rw [ve]; exact g.le.trans (by norm_num), ?_, le_trans (by norm_num) n3, ?_, ?_⟩
      · rw [ve]; linarith only [n1, abs_nonneg (Real.logb 2 (1 + s))]
      · have := Mathri.Real.abs_logb2_one_add_le (g.le.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1 / 256))
        linarith only [this, g]
      · rw [vk, ve, zero_add, sub_self, abs_zero]; positivity
    · exact cvt_mul' ey _
  · have g : (2 : ℝ) ^ (-20 : ℤ) ≤ |s| := by
      by_contra hc
      exact hsm (small.2 (not_le.1 hc))
    rcases le_or_gt s (2 ^ 40) with h40 | h40
    · -- `X` is exact, and its last bits are `0`
      obtain ⟨N, k, hN, k1, k2, e⟩ := rep g h40
      have vX : val (d64 0x3ff0000000000000 + extF x) = 1 + s := by
        rw [vR, roundAt_of_onGrid (by rw [e]; exact onGrid_of_int N k (hN.trans (by norm_num)) (by omega))]
      have vm : val (msk (d64 0x3ff0000000000000 + extF x)) = 1 + s := by
        rw [m3 N k hN (by rw [vX, e]), vX]
      obtain ⟨I, -⟩ := cnfIn_spec hL fm (by rw [vm]; exact ab)
        (by rw [vm]; norm_num at h40 ⊢; linarith only [h40])
      have I := I (by rw [vm, add_sub_cancel_left]; exact le_trans (by norm_num) g)
      obtain ⟨fw, vw⟩ := cnfInN_val hL fm (by rw [vm]; exact ab) m5
      rw [vm] at I
      refine ⟨_, by rw [ite_eq_right hsm]; exact I.congr fw vw, fy, y0', by', ?_⟩
      exact cvt_mul' ey _
    · -- a large `x`: the rounding of `1 + x` and the cleared bits
      have Xt : val (d64 0x3ff0000000000000 + extF x) ≤ 2 ^ (128 : ℤ) := by
        have o := onGrid_of_int 1 128 (by norm_num) (by norm_num)
        rw [Int.cast_one, one_mul] at o
        rw [Mathri.F32.maxR, Mathri.F32.posMax_eq] at xm
        have := Model.roundAt_mono fmt (show 1 + s ≤ 2 ^ (128 : ℤ) by
          refine (add_le_add le_rfl xm).trans ?_
          norm_num)
        rwa [roundAt_of_onGrid o, ← vR] at this
      have Xp : 2 ^ 40 * (999 / 1000) ≤ val (msk (d64 0x3ff0000000000000 + extF x)) := by
        linarith only [eX'.1, h40, m2]
      have d0 : |val (msk (d64 0x3ff0000000000000 + extF x)) - (1 + s)| ≤ 102 / 100 / 2 ^ 47 * (1 + s) := by
        rw [abs_le]; constructor <;> linarith only [eX'.1, eX'.2, m1, m2, h40]
      obtain ⟨I, -⟩ := cnfIn_spec hL fm (le_trans (by norm_num) Xp) (m1.trans Xt)
      have I := I (by rw [abs_of_pos (by linarith only [Xp])]; linarith only [Xp])
      obtain ⟨fw, vw⟩ := cnfInN_val hL fm (le_trans (by norm_num) Xp) m5
      refine ⟨_, by rw [ite_eq_right hsm]; exact I.congr fw vw, fy, y0', by', ?_⟩
      generalize val (msk (d64 0x3ff0000000000000 + extF x)) = V at *
      exact big_log h40 Xp d0 ey

end Mathri.Compoundn.F32
