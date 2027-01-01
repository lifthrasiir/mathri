/-
The table kernel of `Mathri.Atanpi.F64.AnyMode.RowFn` in every rounding mode: the row and `t`
(`row_index`, `row_t`), the polynomial (`row_poly`), and the sum (`row_sum`), which is within `0.76·2^-61·|M|`
of `C + M·S(z)`, and `2^-97` of the value (`rowKer_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowFn
public import Mathri.Atanpi.F64.ArcKer
import Mathri.Atanpi.F64.AnyMode.RowWide
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.CR.RowRed
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ModeAbs
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Split
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem big4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem mask45 (b : BitVec 64) :
    (b &&& 0xffffe00000000000#64).toNat = b.toNat / 2 ^ 45 * 2 ^ 45 := by
  have h : b &&& 0xffffe00000000000#64 = (b >>> 45) <<< 45 := by
    ext i hi
    have hm : (0xffffe00000000000#64).getLsbD i = decide (45 ≤ i) := by
      have : ∀ i : Fin 64, (0xffffe00000000000#64).getLsbD i = decide (45 ≤ i.val) := by decide +kernel
      exact this ⟨i, hi⟩
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, hm,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 45 ≤ i
    · simp [h, hi, Nat.not_lt.2 h, Nat.add_sub_cancel' h]
    · simp [h, Nat.lt_of_not_le h]
  have := b.isLt
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem shift42 (w : BitVec 64) : (w >>> 42) &&& 0x1f8#64 = ((w >>> 45) &&& 63#64) <<< 3 := by
  ext i hi
  have hm : (0x1f8#64).getLsbD i = (decide (3 ≤ i) && (63#64).getLsbD (i - 3)) := by
    have : ∀ i : Fin 64, (0x1f8#64).getLsbD i = (decide (3 ≤ i.val) && (63#64).getLsbD (i.val - 3)) := by
      decide +kernel
    exact this ⟨i, hi⟩
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, hm,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases h : 3 ≤ i
  · rw [show 45 + (i - 3) = 42 + i by omega]
    simp [h, hi, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

/-- **The row**: for `W = u·v` of `[0, 1/4]`, an index `j ≤ 32` with `j/128` within `2^-8 + 2^-52` of `W`. -/
theorem row_index (m : Mode) {u v : Binary64} (fu : Fin64 u) (fv : Fin64 v) (h0 : 0 ≤ val u * val v)
    (h1 : val u * val v ≤ 1 / 4) :
    ∃ j : ℕ, j ≤ 32 ∧ |val u * val v - j / 128| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 52 ∧
      Fin64 (ExecFloat.Binary.sub (d64 wOne64) (.ofNatBits (rowB m u v &&& 0xffffe00000000000#64).toNat) m) ∧
      val (ExecFloat.Binary.sub (d64 wOne64) (.ofNatBits (rowB m u v &&& 0xffffe00000000000#64).toNat) m) =
        -(j / 128) ∧
      ∀ (T : List (BitVec 64)) (i : ℕ), T.length = 512 → i < 8 →
        a64Tab T (rowJ (rowB m u v) + BitVec.ofNat 64 i) = d64 (T.getD (8 * j + i) 0).toNat := by
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨fI, vI⟩ : Fin64 (d64 wRowI) ∧ val (d64 wRowI) = 257 / 256 := by
    have a := of_decodes (w := wRowI) (q := 257 / 256) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have hb : rowB m u v = bits64 (ExecFloat.Binary.fma u v (d64 wRowI) m) := rfl
  obtain ⟨fs, vs⟩ := fmaM_val m fu fv fI (by
    rw [vI, abs_of_nonneg (by linarith only [h0])]; linarith only [h1, big4])
  rw [vI] at vs
  generalize ExecFloat.Binary.fma u v (d64 wRowI) m = s at *
  rw [hb]
  clear hb
  have g1 : OnGrid ((257 : ℝ) / 256) := by
    have := onGrid_of_int 257 (-8) (by norm_num) (by norm_num); convert this using 1; norm_num
  have g2 : OnGrid ((321 : ℝ) / 256) := by
    have := onGrid_of_int 321 (-8) (by norm_num) (by norm_num); convert this using 1; norm_num
  have bt := roundAtM_between m g1 g2 (z := val u * val v + 257 / 256) (by linarith only [h0])
    (by linarith only [h1])
  have er : |val s - (val u * val v + 257 / 256)| ≤ 1 / 2 ^ 52 := by
    have := roundAtM_ulp m (val u * val v + 257 / 256)
    rw [← vs] at this
    refine this.trans ((ulp_le_of_lt (E := 1) (by linarith only [h0]) (by norm_num) ?_).trans (by norm_num))
    rw [abs_of_nonneg (by linarith only [h0]), zpow_one]; linarith only [h1]
  rw [← vs] at bt
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fs) 0 (by
    rw [zpow_zero, abs_of_pos (by linarith only [bt.1])]; linarith only [bt.1])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
  have n1 : (2 : ℤ) ^ 52 + 2 ^ 44 ≤ n := by
    have : (2 : ℝ) ^ 52 + 2 ^ 44 ≤ n := by linarith only [bt.1, hn]
    exact_mod_cast this
  have n2 : n ≤ 2 ^ 52 + 65 * 2 ^ 44 := by
    have : (n : ℝ) ≤ 2 ^ 52 + 65 * 2 ^ 44 := by linarith only [bt.2, hn]
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 ^ 52 + k := ⟨(n - 2 ^ 52).toNat, by omega⟩
  have k1 : 2 ^ 44 ≤ k := by omega
  have k2 : k ≤ 65 * 2 ^ 44 := by omega
  -- the word
  have hw : ExecFloat.Binary.toNatBits s = 1023 * 2 ^ 52 + k := by
    have hp := pos_word fs (by
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num)) ?_
      rw [zpow_zero]; linarith only [bt.1])
    have hv := val_word fs (by omega)
    rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at hv
    have hc : wordAbs (1023 * 2 ^ 52 + k) = (((2 ^ 52 + k : ℤ)) : ℝ) * (1 / 2 ^ 52) := by
      unfold wordAbs
      rw [show (1023 * 2 ^ 52 + k) / 2 ^ 52 = 1023 by omega, show (1023 * 2 ^ 52 + k) % 2 ^ 52 = k by omega]
      push_cast; norm_num
    rw [hn, ← hc] at hv
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits s) (1023 * 2 ^ 52 + k) with h | h | h
    · exact absurd hv (ne_of_gt (wordAbs_lt (by omega) h))
    · exact h
    · exact absurd hv (ne_of_lt (wordAbs_lt (by omega) h))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = k / 2 ^ 45 := ⟨_, rfl⟩
  have j1 : j ≤ 32 := by omega
  have hB : (bits64 s).toNat = 1023 * 2 ^ 52 + k := by rw [sp64_bits]; exact hw
  have hm : (bits64 s &&& 0xffffe00000000000#64).toNat = 1023 * 2 ^ 52 + j * 2 ^ 45 := by
    rw [mask45, hB]; omega
  obtain ⟨fz, vz⟩ := val_ofNatBits_normal false 1023 (j * 2 ^ 45) (by norm_num) (by norm_num) (by omega)
  rw [show (if false = true then 2 ^ 63 else 0) + 1023 * 2 ^ 52 + j * 2 ^ 45 =
    (bits64 s &&& 0xffffe00000000000#64).toNat by rw [hm]; simp] at fz vz
  have vz' : val (ExecFloat.Binary.ofNatBits (bits64 s &&& 0xffffe00000000000#64).toNat : Binary64) =
      1 + j / 128 := by
    rw [vz]; simp only [Bool.false_eq_true, ite_false]; push_cast; norm_num; ring
  have jr : (j : ℝ) ≤ 32 := by exact_mod_cast j1
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hz : (1 : ℝ) - (1 + j / 128) = -(j / 128) := by ring
  obtain ⟨fd, vd⟩ := subM_exact m fo fz (by
    rw [vo, vz', hz, abs_neg, abs_of_nonneg (by positivity)]; linarith only [jr, big4]) (by
    rw [vo, vz', hz]
    have := onGrid_of_int (-(j : ℤ)) (-7) (by rw [abs_neg, Nat.abs_cast]; omega) (by norm_num)
    convert this using 1; push_cast; norm_num; ring)
  rw [vo, vz', hz] at vd
  refine ⟨j, j1, ?_, fd, vd, fun T i hT hi => ?_⟩
  · have l1 : (j : ℝ) * 2 ^ 45 ≤ k := by
      have : j * 2 ^ 45 ≤ k := by omega
      exact_mod_cast this
    have l2 : (k : ℝ) ≤ j * 2 ^ 45 + 2 ^ 45 := by
      have : k ≤ j * 2 ^ 45 + 2 ^ 45 := by omega
      exact_mod_cast this
    rw [hn] at er
    push_cast at er
    obtain ⟨e1, e2⟩ := abs_le.1 er
    rw [abs_le]; constructor <;> linarith only [l1, l2, e1, e2]
  · have hidx : ((rowJ (bits64 s) + BitVec.ofNat 64 i).setWidth 32).toNat % 512 = 8 * j + i := by
      have h9 : ((bits64 s >>> 42) &&& 0x1f8#64).toNat = 8 * j := by
        rw [shift42, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, hB,
          show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        omega
      unfold rowJ
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, h9, BitVec.toNat_ofNat]
      omega
    unfold a64Tab
    rw [hT, hidx]

/-! ## The polynomial -/

private theorem mul3 {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := pm hx hy

/-- The polynomial at two near points. -/
private theorem row_lip {c2 c3 c4 c5 c6 c7 t T' D : ℝ} (ht : |t| ≤ 1 / 2 ^ 7) (hT : |T'| ≤ 1 / 2 ^ 7)
    (b2 : |c2| ≤ 687 / 10000) (b3 : |c3| ≤ 687 / 10000)
    (b4 : |c4| ≤ 687 / 10000) (b5 : |c5| ≤ 687 / 10000) (b6 : |c6| ≤ 687 / 10000) (b7 : |c7| ≤ 687 / 10000)
    (hD : |t - T'| ≤ D) :
    |t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
      T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7)))))| ≤ D * (7 / 100) := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans hD
  -- Horner's steps
  have step : ∀ {c p p' B E : ℝ}, |c| ≤ 687 / 10000 → |p| ≤ B → |p - p'| ≤ D * E → 0 ≤ E →
      |c + t * p| ≤ 687 / 10000 + 1 / 2 ^ 7 * B ∧ |(c + t * p) - (c + T' * p')| ≤ D * (B + 1 / 2 ^ 7 * E) := by
    intro c p p' B E hc hp hE _
    constructor
    · exact (abs_add_le _ _).trans (add_le_add hc (mul3 ht hp))
    · rw [show (c + t * p) - (c + T' * p') = (t - T') * p + T' * (p - p') by ring]
      have h1 := abs_add_le ((t - T') * p) (T' * (p - p'))
      have h2 := mul3 hD hp
      have h3 := mul3 hT hE
      linarith only [h1, h2, h3]
  obtain ⟨a6, e6⟩ := step (c := c6) (p := c7) (p' := c7) (E := 0) b6 b7
    (by rw [sub_self, abs_zero, mul_zero]) le_rfl
  obtain ⟨a5, e5⟩ := step b5 a6 e6 (by norm_num)
  obtain ⟨a4, e4⟩ := step b4 a5 e5 (by norm_num)
  obtain ⟨a3, e3⟩ := step b3 a4 e4 (by norm_num)
  obtain ⟨a2, e2⟩ := step b2 a3 e3 (by norm_num)
  obtain ⟨-, e1⟩ := step (c := 0) (by rw [abs_zero]; norm_num) a2 e2 (by norm_num)
  rw [zero_add, zero_add] at e1
  refine e1.trans (mul_le_mul_of_nonneg_left (by norm_num) D0)

/-- **The polynomial with its roundings**, `V` the value, `T'` the exact argument, in units of `2^-61`. -/
theorem row_poly {c0 c1 c2 c3 c4 c5 c6 c7 t T' V δ t2 a76 a54 X Y P fl : ℝ} (δ0 : 0 ≤ δ)
    (b1 : |c1| ≤ 1 / 2 ^ 53) (b3 : |c3| ≤ 687 / 10000) (b4 : |c4| ≤ 687 / 10000)
    (b5 : |c5| ≤ 687 / 10000) (b6 : |c6| ≤ 687 / 10000) (b7 : |c7| ≤ 687 / 10000)
    (hQ : |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ 687 / 10000)
    (ht : |t| ≤ 1001 / 1000 / 2 ^ 8) (hT : |T'| ≤ 1001 / 1000 / 2 ^ 8) (htT : |t - T'| ≤ δ * (1001 / 1000 / 2 ^ 60))
    (hV : |V - (c0 + c1 + T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7))))))| ≤
      99 / 1000 / 2 ^ 61)
    (e2 : |t2 - t * t| ≤ 1 / 2 ^ 68) (e76 : |a76 - (t * c7 + c6)| ≤ 1 / 2 ^ 56)
    (e54 : |a54 - (t * c5 + c4)| ≤ 1 / 2 ^ 56) (eX : |X - (t2 * a76 + a54)| ≤ 1 / 2 ^ 56)
    (eY : |Y - (t * c3 + c2)| ≤ 1 / 2 ^ 56)
    (eP : |P - (t2 * X + Y)| ≤ 1 / 2 ^ 56) (ef : |fl - (t * P + c1)| ≤ 1 / 2 ^ 64) :
    |c0 + fl - V| ≤ (476 / 1000 + 141 / 1000 * δ) / 2 ^ 61 ∧ |fl| ≤ 69 / 1000 / 2 ^ 8 := by
  have b2 : |c2| ≤ 687 / 10000 := by
    have := abs_nonneg c3; linarith only [this, hQ]
  have tt := mul3 ht ht
  have b2t : |t2| ≤ 1 / 2 ^ 15 := by have := abs_le_of_sub e2; linarith only [this, tt]
  have k76 : |t * c7 + c6| ≤ 7 / 100 := by
    have := abs_add_le (t * c7) c6; linarith only [this, mul3 ht b7, b6]
  have b76 : |a76| ≤ 71 / 1000 := by have := abs_le_of_sub e76; linarith only [this, k76]
  have m1 : |t2 * a76 - t * t * (t * c7 + c6)| ≤ 1 / 2 ^ 70 := by
    rw [show t2 * a76 - t * t * (t * c7 + c6) = (t2 - t * t) * a76 + t * t * (a76 - (t * c7 + c6)) by ring]
    have := abs_add_le ((t2 - t * t) * a76) (t * t * (a76 - (t * c7 + c6)))
    linarith only [this, mul3 e2 b76, mul3 tt e76]
  have xX : |X - (t * c5 + c4 + t * t * (t * c7 + c6))| ≤ 21 / 10 / 2 ^ 56 := by
    rw [show X - (t * c5 + c4 + t * t * (t * c7 + c6)) = (X - (t2 * a76 + a54)) +
      (a54 - (t * c5 + c4)) + (t2 * a76 - t * t * (t * c7 + c6)) by ring]
    have := abs_add_three (X - (t2 * a76 + a54)) (a54 - (t * c5 + c4)) (t2 * a76 - t * t * (t * c7 + c6))
    linarith only [this, eX, e54, m1]
  have bX : |X| ≤ 8 / 100 := by
    have h1 := abs_add_le (t2 * a76) a54
    have h2 := abs_add_le (t * c5) c4
    have h3 := abs_le_of_sub eX
    have h4 := abs_le_of_sub e54
    linarith only [h1, h2, h3, h4, mul3 b2t b76, mul3 ht b5, b4]
  have m2 : |t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6))| ≤ 1 / 2 ^ 69 := by
    rw [show t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6)) = (t2 - t * t) * X +
      t * t * (X - (t * c5 + c4 + t * t * (t * c7 + c6))) by ring]
    have := abs_add_le ((t2 - t * t) * X) (t * t * (X - (t * c5 + c4 + t * t * (t * c7 + c6))))
    linarith only [this, mul3 e2 bX, mul3 tt xX]
  have xP : |P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))| ≤ 2001 / 1000 / 2 ^ 56 := by
    rw [show P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) =
      (P - (t2 * X + Y)) + (Y - (t * c3 + c2)) +
      (t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6))) by ring]
    have := abs_add_three (P - (t2 * X + Y)) (Y - (t * c3 + c2))
      (t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6)))
    linarith only [this, eP, eY, m2]
  have bP : |P| ≤ 6872 / 100000 := by
    have h1 := abs_add_le (t2 * X) Y
    have h2 := abs_add_le (t * c3) c2
    have h3 := abs_le_of_sub eP
    have h4 := abs_le_of_sub eY
    have h5 : |t * c3| ≤ 1001 / 1000 / 2 ^ 8 * |c3| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    linarith only [h1, h2, h3, h4, h5, mul3 b2t bX, hQ, b3]
  have hl := row_lip (ht.trans (by norm_num)) (hT.trans (by norm_num)) b2 b3 b4 b5 b6 b7 htT
  constructor
  · rw [show c0 + fl - V = (fl - (t * P + c1)) +
      t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) +
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7)))))) -
      (V - (c0 + c1 + T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7))))))) by ring]
    have h1 := abs_sub ((fl - (t * P + c1)) +
      t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) +
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7)))))))
      (V - (c0 + c1 + T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7)))))))
    have h2 := abs_add_three (fl - (t * P + c1))
      (t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))))
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7))))))
    linarith only [h1, h2, ef, mul3 ht xP, hl, hV, δ0]
  · have h1 := abs_add_le (t * P) c1
    have h2 := abs_le_of_sub ef
    linarith only [h1, h2, mul3 ht bP, b1]

/-! ## The sum -/

/-- **The sum on real numbers**, `X = C + M·V` the value. -/
theorem row_sum {mm ml M C c0 fl V p pl s e r r2 L X ε : ℝ} (hX : X = C + M * V) (X1 : 1 / 2 ^ 70 ≤ |X|)
    (hM : |M| ≤ 6 * |X|) (hC : |C| ≤ 3 * |X|)
    (hmm : |mm + ml - M| ≤ |M| / 2 ^ 92) (hml : |ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (hc0 : |c0| ≤ 3432 / 10000) (hfl : |fl| ≤ 69 / 1000 / 2 ^ 8) (hV : |c0 + fl - V| ≤ ε / 2 ^ 61)
    (ep : |p - mm * c0| ≤ |mm * c0| / 2 ^ 52 + 1 / 2 ^ 1000)
    (epl : |pl - (mm * c0 - p)| ≤ |mm * c0 - p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (es : |s - (C + p)| ≤ |C + p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er : |r - (ml * c0 + pl)| ≤ |ml * c0 + pl| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ee : |e - (C - s + p)| ≤ |C - s + p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er2 : |r2 - (r + e)| ≤ |r + e| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eL : |L - (mm * fl + r2)| ≤ |mm * fl + r2| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s + L - X| ≤ |M| * ((ε + 139 / 1000) / 2 ^ 61) + |ml| * (69 / 1000 / 2 ^ 8) + |X| / 2 ^ 97 ∧
      |L| ≤ |M| * (70 / 1000 / 2 ^ 8) + |X| / 2 ^ 47 := by
  have M0 := abs_nonneg M
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) X1
  have η0 : (1 : ℝ) / 2 ^ 1000 ≤ |X| / 2 ^ 900 := by
    have h := div_le_div_of_nonneg_right X1 (show (0 : ℝ) ≤ 2 ^ 900 by positivity)
    exact le_trans (by norm_num) h
  have ε0 : 0 ≤ ε / 2 ^ 61 := (abs_nonneg _).trans hV
  generalize (1 : ℝ) / 2 ^ 1000 = t at *
  generalize |X| = N at *
  have hη : t ≤ N / 2 ^ 200 := η0.trans (by
    refine div_le_div_of_nonneg_left X0.le (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  clear η0
  have bm : |mm| ≤ |M| * (1000001 / 1000000) := by
    have h1 := abs_add_le (mm + ml - M) (M - ml)
    rw [show mm + ml - M + (M - ml) = mm by ring] at h1
    have h2 := abs_sub M ml
    linarith only [h1, h2, hmm, hml, M0]
  have a1 := mul3 bm hc0
  have a2 : |mm * c0 - p| ≤ N * (3 / 2 ^ 52) := by
    rw [abs_sub_comm]; linarith only [ep, a1, hη, hM, X0]
  have a3 : |pl| ≤ N * (4 / 2 ^ 52) := by
    have := abs_le_of_sub epl; linarith only [this, a2, hη, X0]
  have b1 : |p| ≤ N * 3 := by
    have := abs_le_of_sub ep; linarith only [this, a1, hη, hM, X0]
  have b2 := abs_add_le C p
  have b4 : |C - s + p| ≤ N * (7 / 2 ^ 52) := by
    rw [show C - s + p = -(s - (C + p)) by ring, abs_neg]; linarith only [es, b1, b2, hC, hη, X0]
  have b5 : |e| ≤ N * (8 / 2 ^ 52) := by
    have := abs_le_of_sub ee; linarith only [this, b4, hη, X0]
  have c4 := mul3 hml hc0
  have c5 := abs_add_le (ml * c0) pl
  have c6 : |r| ≤ N * (8 / 2 ^ 52) := by
    have := abs_le_of_sub er; linarith only [this, c4, c5, a3, hM, hη, X0]
  have c7 := abs_add_le r e
  have c8 : |r2| ≤ N * (17 / 2 ^ 52) := by
    have := abs_le_of_sub er2; linarith only [this, c7, c6, b5, hη, X0]
  have c9 := mul3 bm hfl
  have c10 := abs_add_le (mm * fl) r2
  have f1 : |M * (c0 + fl - V)| ≤ |M| * (ε / 2 ^ 61) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV M0
  have hcf : |c0 + fl| ≤ 1 := by
    have := abs_add_le c0 fl; linarith only [this, hc0, hfl]
  have f2 := mul3 hmm hcf
  have f3 : |ml * fl| ≤ |ml| * (69 / 1000 / 2 ^ 8) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hfl (abs_nonneg _)
  have id1 : s + L - X = ((L - (mm * fl + r2)) + (r2 - (r + e)) + (e - (C - s + p)) +
      (r - (ml * c0 + pl))) + (pl - (mm * c0 - p)) + (M * (c0 + fl - V) + (mm + ml - M) * (c0 + fl) -
        ml * fl) := by rw [hX]; ring
  have g1 := abs_add4 (L - (mm * fl + r2)) (r2 - (r + e)) (e - (C - s + p)) (r - (ml * c0 + pl))
  have g3 := abs_sub (M * (c0 + fl - V) + (mm + ml - M) * (c0 + fl)) (ml * fl)
  have g3' := abs_add_le (M * (c0 + fl - V)) ((mm + ml - M) * (c0 + fl))
  have g4 := abs_add_three ((L - (mm * fl + r2)) + (r2 - (r + e)) + (e - (C - s + p)) +
    (r - (ml * c0 + pl))) (pl - (mm * c0 - p)) (M * (c0 + fl - V) + (mm + ml - M) * (c0 + fl) - ml * fl)
  rw [← id1] at g4
  constructor
  · linarith only [g1, g3, g3', g4, f1, f2, f3, eL, er2, ee, er, epl, c10, c9, c8, c7, c6, b5, b4, c5, c4,
      a3, a2, hη, X0, M0, hM]
  · have := abs_le_of_sub eL
    linarith only [this, c10, c9, c8, hη, X0, M0]

/-- `fl` on a row `c` and its argument `t`. -/
private theorem rowFl_spec (m : Mode) {c : ℕ → Binary64} {t : Binary64} {V T' δ : ℝ}
    {c0 c1 c2 c3 c4 c5 c6 c7 : ℝ}
    (rw' : ∀ i, i < 8 → Fin64 (c i) ∧ val (c i) = [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0)
    (b1 : |c1| ≤ 1 / 2 ^ 53) (b3 : |c3| ≤ 687 / 10000)
    (b4 : |c4| ≤ 687 / 10000) (b5 : |c5| ≤ 687 / 10000) (b6 : |c6| ≤ 687 / 10000) (b7 : |c7| ≤ 687 / 10000)
    (hQ : |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ 687 / 10000)
    (hV : |V - (c0 + c1 + T' * (c2 + T' * (c3 + T' * (c4 + T' * (c5 + T' * (c6 + T' * c7))))))| ≤
      99 / 1000 / 2 ^ 61)
    (ft : Fin64 t) (bt : |val t| ≤ 1001 / 1000 / 2 ^ 8) (hT' : |T'| ≤ 1001 / 1000 / 2 ^ 8) (δ0 : 0 ≤ δ)
    (htT : |val t - T'| ≤ δ * (1001 / 1000 / 2 ^ 60)) :
    Fin64 (rowFl m c t) ∧ |c0 + val (rowFl m c t) - V| ≤ (476 / 1000 + 141 / 1000 * δ) / 2 ^ 61 ∧
      |val (rowFl m c t)| ≤ 69 / 1000 / 2 ^ 8 := by
  obtain ⟨g1, v1⟩ := rw' 1 (by norm_num)
  obtain ⟨g2, v2⟩ := rw' 2 (by norm_num)
  obtain ⟨g3, v3⟩ := rw' 3 (by norm_num)
  obtain ⟨g4, v4⟩ := rw' 4 (by norm_num)
  obtain ⟨g5, v5⟩ := rw' 5 (by norm_num)
  obtain ⟨g6, v6⟩ := rw' 6 (by norm_num)
  obtain ⟨g7, v7⟩ := rw' 7 (by norm_num)
  change val _ = c1 at v1; change val _ = c2 at v2
  change val _ = c3 at v3; change val _ = c4 at v4; change val _ = c5 at v5
  change val _ = c6 at v6; change val _ = c7 at v7
  clear rw'
  unfold rowFl
  dsimp only
  generalize c 1 = C1 at *; generalize c 2 = C2 at *; generalize c 3 = C3 at *
  generalize c 4 = C4 at *; generalize c 5 = C5 at *; generalize c 6 = C6 at *; generalize c 7 = C7 at *
  subst v1 v2 v3 v4 v5 v6 v7
  have b2 : |val C2| ≤ 687 / 10000 := by have := abs_nonneg (val C3); linarith only [this, hQ]
  have bt1 : |val t| ≤ 1 / 2 ^ 7 := bt.trans (by norm_num)
  have bt2 := mul3 bt bt
  have zero : ∀ x : ℝ, |x - x| ≤ 0 := fun x => by rw [sub_self, abs_zero]
  -- the polynomial
  obtain ⟨f2, e2, r2⟩ := mulM_abs m (A := val t) (B := val t) (M := 1 / 2 ^ 15) (E := 1 / 2 ^ 68) 15 ft ft
    (zero _) (zero _) bt bt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2 : |val (ExecFloat.Binary.mul t t m)| ≤ 1 / 2 ^ 14 := by
    have := abs_le_of_sub e2; linarith only [this, r2]
  have tail : ∀ {c d : Binary64}, Fin64 c → Fin64 d → |val c| ≤ 687 / 10000 → |val d| ≤ 687 / 10000 →
      Fin64 (ExecFloat.Binary.fma t c d m) ∧
        |val (ExecFloat.Binary.fma t c d m) - (val t * val c + val d)| ≤ 1 / 2 ^ 56 ∧
        |val (ExecFloat.Binary.fma t c d m)| ≤ 69 / 1000 := by
    intro c d fc fd bc bd
    obtain ⟨f, e, r⟩ := fmaM_abs m (M := 68969 / 1000000) (E := 1 / 2 ^ 56) 3 ft fc fd (zero _) (zero _) (zero _)
      bt bc bd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f, e, ?_⟩
    have := abs_le_of_sub e; linarith only [this, r]
  have join : ∀ {a b d : Binary64}, Fin64 a → Fin64 b → Fin64 d → |val a| ≤ 1 / 2 ^ 14 → |val b| ≤ 7 / 100 →
      |val d| ≤ 69 / 1000 → Fin64 (ExecFloat.Binary.fma a b d m) ∧
        |val (ExecFloat.Binary.fma a b d m) - (val a * val b + val d)| ≤ 1 / 2 ^ 56 ∧
        |val (ExecFloat.Binary.fma a b d m)| ≤ 691 / 10000 := by
    intro a b d fa fb fd ba bb bd
    obtain ⟨f, e, r⟩ := fmaM_abs m (M := 69005 / 1000000) (E := 1 / 2 ^ 56) 3 fa fb fd (zero _) (zero _) (zero _)
      ba bb bd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f, e, ?_⟩
    have := abs_le_of_sub e; linarith only [this, r]
  obtain ⟨f76, e76, r76⟩ := tail g7 g6 b7 b6
  obtain ⟨f54, e54, r54⟩ := tail g5 g4 b5 b4
  obtain ⟨fY, eY, rY⟩ := tail g3 g2 b3 b2
  obtain ⟨fX, eX, rX⟩ := join f2 f76 f54 s2 (r76.trans (by norm_num)) r54
  obtain ⟨fP, eP, rP⟩ := join f2 fX fY s2 (rX.trans (by norm_num)) rY
  obtain ⟨ffl, efl, -⟩ := fmaM_abs m (M := 1 / 2 ^ 11) (E := 1 / 2 ^ 64) 11 ft fP g1 (zero _) (zero _) (zero _)
    bt rP b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ffl, row_poly δ0 b1 b3 b4 b5 b6 b7 hQ bt hT' htT hV e2 e76 e54 eX eY eP efl⟩

/-- `s` and the rest. -/
private theorem rowSum_spec (m : Mode) {C0 fl mm ml C : Binary64} {M V ε : ℝ} (g0 : Fin64 C0) (ffl : Fin64 fl)
    (c0a : |val C0| ≤ 3432 / 10000) (hp : |val C0 + val fl - V| ≤ ε / 2 ^ 61) (hfl : |val fl| ≤ 69 / 1000 / 2 ^ 8)
    (fm : Fin64 mm) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hmm : |val mm + val ml - M| ≤ |M| / 2 ^ 92) (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (hC1 : |val C| ≤ 1) (hC2 : val C = 0 ∨ 1 / 2 ≤ |val C|) (X1 : 1 / 2 ^ 70 ≤ |val C + M * V|)
    (hMX : |M| ≤ 6 * |val C + M * V|) (hCX : |val C| ≤ 3 * |val C + M * V|) :
    Fin64 (rowSum m C0 fl mm ml C).1 ∧ Fin64 (rowSum m C0 fl mm ml C).2 ∧
      |val (rowSum m C0 fl mm ml C).1 + val (rowSum m C0 fl mm ml C).2 - (val C + M * V)| ≤
        |M| * ((ε + 139 / 1000) / 2 ^ 61) + |val ml| * (69 / 1000 / 2 ^ 8) + |val C + M * V| / 2 ^ 97 ∧
      |val (rowSum m C0 fl mm ml C).2| ≤ |M| * (70 / 1000 / 2 ^ 8) + |val C + M * V| / 2 ^ 47 := by
  have M0 := abs_nonneg M
  unfold rowSum
  dsimp only
  -- the sum
  have c01 : |val C0| ≤ 1 := c0a.trans (by norm_num)
  have bml : |val ml| ≤ 1 := by linarith only [hml, hM1]
  have bmM : |val mm| ≤ |M| * (100001 / 100000) := by
    have h1 := abs_add_le (val mm + val ml - M) (M - val ml)
    rw [show val mm + val ml - M + (M - val ml) = val mm by ring] at h1
    have h2 := abs_sub M (val ml)
    linarith only [h1, h2, hmm, hml, M0]
  have bm : |val mm| ≤ 2 := by linarith only [bmM, hM1]
  have bfl : |val fl| ≤ 1 := hfl.trans (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rm_mul m fm g0 bm c01 (by norm_num)
  have bnp : |val (-(ExecFloat.Binary.mul mm C0 m))| ≤ 5 := by
    rw [val_neg fp, abs_neg]; exact bp.trans (by norm_num)
  obtain ⟨fpl, epl, bpl⟩ := rm_fma m fm g0 (neg_fin fp) bm c01 bnp (by norm_num)
  rw [val_neg fp, ← sub_eq_add_neg] at epl
  have pC : val C = 0 ∨ (1 / 2 ≤ |val C| ∧ |val (ExecFloat.Binary.mul mm C0 m)| ≤ |val C|) := by
    refine hC2.imp id fun h => ⟨h, ?_⟩
    have k1 := abs_le_of_sub (am_weaken ep)
    have k2 := mul3 bmM c0a
    linarith only [k1, k2, hM1, h, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 by norm_num]
  generalize ExecFloat.Binary.fma mm C0 (-(ExecFloat.Binary.mul mm C0 m)) m = pl at *
  generalize ExecFloat.Binary.mul mm C0 m = p at *
  have big : (700 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (show (10 : ℤ) ≤ 1023 by norm_num))
    norm_num
  have bp5 : |val p| ≤ 5 := bp.trans (by norm_num)
  obtain ⟨fs, vs⟩ := addM_spec m fC fp (by
    have := abs_add_le (val C) (val p); linarith only [this, hC1, bp5, big])
  have es := roundAtM_err m (val C + val p)
  rw [← vs] at es
  have bs := (rm_add m fC fp hC1 bp5 (by norm_num)).2.2
  have gd : OnGrid (val C - val (ExecFloat.Binary.add C p m)) := by
    rcases pC with c | ⟨c1, c2⟩
    · rw [c, zero_sub]; exact onGrid_neg (onGrid_val fs)
    · rw [vs]
      refine f2s_first_onGrid m (onGrid_val fC) (onGrid_val fp) c2 (le_trans ?_ c1)
      exact (zpow_le_zpow_right₀ (by norm_num) (show (-1000 : ℤ) ≤ -1 by norm_num)).trans (by norm_num)
  generalize ExecFloat.Binary.add C p m = s at *
  have bs' : |val s| ≤ 13 := bs.trans (by norm_num)
  have bd : |val C - val s| ≤ 14 := (abs_sub _ _).trans (by linarith only [hC1, bs'])
  obtain ⟨fd, vd⟩ := subM_exact m fC fs (bd.trans (by linarith only [big])) gd
  obtain ⟨fr, er, br⟩ := rm_fma m fml g0 fpl bml c01 bpl (by norm_num)
  obtain ⟨fe, ee, be⟩ := rm_add m (A := 14) fd fp (by rw [vd]; exact bd) bp5 (by norm_num)
  rw [vd] at ee
  obtain ⟨f2', e2', b2'⟩ := rm_add m fr fe br be (by norm_num)
  obtain ⟨fL, eL, -⟩ := rm_fma m fm ffl f2' bm bfl b2' (by norm_num)
  obtain ⟨E, LL⟩ := row_sum rfl X1 hMX hCX hmm hml c0a hfl hp (am_weaken ep) (am_weaken epl)
    (am_weaken es) (am_weaken er) (am_weaken ee) (am_weaken e2') (am_weaken eL)
  exact ⟨fs, fL, E, LL⟩

/-- **The kernel**: `h + l` against `X = C + M·S(z)`, `z² = u·v`, where `ml = 0` or `t` is exact. -/
theorem rowKer_spec (m : Mode) {u v mm ml C : Binary64} {z M : ℝ} (fu : Fin64 u) (fv : Fin64 v)
    (fm : Fin64 mm) (fml : Fin64 ml) (fC : Fin64 C) (z0 : 0 < z) (z1 : z ≤ 1 / 2)
    (hW : val u * val v = z * z) (hM1 : |M| ≤ 1)
    (hmm : |val mm + val ml - M| ≤ |M| / 2 ^ 92) (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (hex : val ml = 0 ∨ ∃ n : ℤ, val u * val v = n * 2 ^ (-54 : ℤ))
    (hC1 : |val C| ≤ 1) (hC2 : val C = 0 ∨ 1 / 2 ≤ |val C|)
    (X1 : 1 / 2 ^ 70 ≤ |val C + M * arcS z|) (hMX : |M| ≤ 6 * |val C + M * arcS z|)
    (hCX : |val C| ≤ 3 * |val C + M * arcS z|) :
    Fin64 (rowKer m CR.RowData.T u v mm ml C).1 ∧ Fin64 (rowKer m CR.RowData.T u v mm ml C).2 ∧
      |val (rowKer m CR.RowData.T u v mm ml C).1 + val (rowKer m CR.RowData.T u v mm ml C).2 -
        (val C + M * arcS z)| ≤ |M| * (758 / 1000 / 2 ^ 61) + |val C + M * arcS z| / 2 ^ 97 ∧
      |val (rowKer m CR.RowData.T u v mm ml C).2| ≤
        |M| * (70 / 1000 / 2 ^ 8) + |val C + M * arcS z| / 2 ^ 47 := by
  have M0 := abs_nonneg M
  have hw0 : 0 ≤ z * z := mul_self_nonneg z
  have hw1 : z * z ≤ 1 / 4 := by
    have := mul_le_mul z1 z1 z0.le (by norm_num); linarith only [this]
  obtain ⟨j, hj, hd, fz, vz, hT⟩ := row_index m fu fv (by rw [hW]; exact hw0) (by rw [hW]; exact hw1)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hf, hE, h0, h0', b1, b3, b4, b5, b6, b7, hQ, -⟩ := row_wide hj
  have row : ∀ i, i < 8 → Fin64 (a64Tab CR.RowData.T (rowJ (rowB m u v) + BitVec.ofNat 64 i)) ∧
      val (a64Tab CR.RowData.T (rowJ (rowB m u v) + BitVec.ofNat 64 i)) =
        [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0 := fun i hi => by
    rw [hT _ i CR.RowData.len hi]; exact hf i hi
  have hV := hE z (val u * val v - j / 128) z0 z1 (hd.trans (by norm_num)) (by rw [hW]; ring)
  have hS : 1 / Real.pi * (Real.arcsin z / z) = arcS z := rfl
  rw [hS] at hV
  -- `t`
  have hd' : |val u * val v - j / 128| ≤ 1001 / 1000 / 2 ^ 8 := hd.trans (by norm_num)
  have et : val u * val v + -((j : ℝ) / 128) = val u * val v - j / 128 := by ring
  obtain ⟨ft, vt⟩ := fmaM_val m fu fv fz (by
    rw [vz, et]; exact hd'.trans (by linarith only [big4, show (1001 : ℝ) / 1000 / 2 ^ 8 ≤ 4 by norm_num]))
  rw [vz, et] at vt
  obtain ⟨δ, δ0, hδ, htT⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ (476 / 1000 + 141 / 1000 * δ + 139 / 1000) / 2 ^ 61 * |M| +
      |val ml| * (69 / 1000 / 2 ^ 8) ≤ |M| * (758 / 1000 / 2 ^ 61) ∧
      |val (rowT' m u v) - (val u * val v - j / 128)| ≤ δ * (1001 / 1000 / 2 ^ 60) := by
    have r : |val (rowT' m u v) - (val u * val v - j / 128)| ≤ 1001 / 1000 / 2 ^ 60 := by
      have := am_weaken (roundAtM_err m (val u * val v - j / 128))
      unfold rowT'
      rw [vt]
      have k := mul3 (show |(1 : ℝ) / 2 ^ 52| ≤ 1 / 2 ^ 52 by rw [abs_of_pos (by positivity)])
        (hd.trans (show _ ≤ (10005 : ℝ) / 10000 / 2 ^ 8 by norm_num))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 52)] at k
      linarith only [this, k, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 by norm_num]
    rcases hex with h | ⟨n, hn⟩
    · refine ⟨1, by norm_num, ?_, by rw [one_mul]; exact r⟩
      rw [h, abs_zero]; linarith only [M0]
    · refine ⟨0, le_rfl, by linarith only [M0, hml], ?_⟩
      have g : OnGrid (val u * val v - j / 128) := by
        refine onGrid_isMul (K := -54) (by norm_num) ⟨n - j * 2 ^ 47, ?_⟩ hd' (by norm_num)
        rw [hn]; push_cast; norm_num; ring
      unfold rowT'
      rw [vt, roundAtM_of_onGrid m g, sub_self, abs_zero, zero_mul]
  change Fin64 (rowT' m u v) at ft
  have bt : |val (rowT' m u v)| ≤ 1001 / 1000 / 2 ^ 8 := by
    have := am_weaken (roundAtM_err m (val u * val v - j / 128))
    have h2 := abs_le_of_sub this
    unfold rowT'
    rw [vt]
    linarith only [h2, hd, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 by norm_num]
  unfold rowKer
  obtain ⟨ffl, hp, hfl⟩ := rowFl_spec m row b1 b3 b4 b5 b6 b7 hQ hV ft bt hd' δ0 htT
  obtain ⟨g0, v0⟩ := row 0 (by norm_num)
  change val _ = c0 at v0
  obtain ⟨fs, fL, E, LL⟩ := rowSum_spec m g0 ffl (by rw [v0, abs_of_nonneg h0]; exact h0')
    (by rw [v0]; exact hp) hfl fm fml fC hM1 hmm hml hC1 hC2 X1 hMX hCX
  refine ⟨fs, fL, E.trans ?_, LL⟩
  linarith only [hδ]

end Mathri.Atanpi.F64.AnyMode
