/-
The result of the binary64 `rsqrt_cr` and `cbrt_cr` from the point `b ∈ [2^53, 2^54]`, the side `s`
and the sign `sg`: the words give `bh = ±2⌊b/2⌋·u` and `t = ±(2(b mod 2) + s)·u/2` for
`u = 2^(Eb - 1076)`, exactly, and their sum rounds once: `±(b + s/2)·u` rounded in the mode
(`cellOut_spec`). When `F·u` lies strictly between `b` and `b + s` (units of `u`), or `s = 0` and
`F = b`, that is the rounding of `±F·u` (`isRound_cellOut`): both lie in one cell of the grid of
binary64 values and midpoints. `cellOut_spec_pos` and `isRound_cellOut_pos` are the positive
case (no sign word).
-/
module

public import Mathri.F64.CellSigned
public import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The grid point `b·2^(K-1076)` for `b ∈ [2^53, 2^54]`. -/
theorem g54_pt {K b : ℕ} (hK : 1 ≤ K) (h1 : 2 ^ 53 ≤ b) (h2 : b ≤ 2 ^ 54) :
    g54 (K * 2 ^ 53 + (b - 2 ^ 53)) = (b : ℝ) * 2 ^ ((K : ℤ) - 1076) := by
  unfold g54
  rw [ite_eq_right (by nlinarith)]
  rcases Nat.lt_or_ge b (2 ^ 54) with hb | hb
  · have e1 : (K * 2 ^ 53 + (b - 2 ^ 53)) % 2 ^ 53 = b - 2 ^ 53 := by omega
    have e2 : (K * 2 ^ 53 + (b - 2 ^ 53)) / 2 ^ 53 = K := by omega
    rw [e1, e2, show 2 ^ 53 + (b - 2 ^ 53) = b by omega]
  · have hb' : b = 2 ^ 54 := by omega
    subst hb'
    have e1 : (K * 2 ^ 53 + (2 ^ 54 - 2 ^ 53)) % 2 ^ 53 = 0 := by omega
    have e2 : (K * 2 ^ 53 + (2 ^ 54 - 2 ^ 53)) / 2 ^ 53 = K + 1 := by omega
    rw [e1, e2]
    push_cast
    rw [show ((K : ℤ) + 1 - 1076) = ((K : ℤ) - 1076) + 1 by ring, zpow_add₀ (by norm_num)]
    ring

/-- The sign word. -/
def sgw (sg : Bool) : BitVec 64 := if sg then 0x8000000000000000#64 else 0#64

/-- The sign. -/
noncomputable def sgr (sg : Bool) : ℝ := if sg then -1 else 1

private theorem sgw_toNat (sg : Bool) : (sgw sg).toNat = if sg then 2 ^ 63 else 0 := by
  cases sg <;> rfl

/-- A word plus the sign word, below `2^63`. -/
private theorem add_sg {w : BitVec 64} (sg : Bool) (h : w.toNat < 2 ^ 63) :
    (w + sgw sg).toNat = (if sg then 2 ^ 63 else 0) + w.toNat := by
  rw [BitVec.toNat_add, sgw_toNat]
  cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **The output words**: `bh + t` rounded once is `±(b + s/2)·2^(Eb - 1076)` rounded. -/
theorem cellOut_spec (m : Mode) (sg : Bool) {b Eb : ℕ} {s : BitVec 64} (hb1 : 2 ^ 53 ≤ b) (hb2 : b ≤ 2 ^ 54)
    (hE1 : 511 ≤ Eb) (hE2 : Eb ≤ 1560) (hs : -1 ≤ s.toInt ∧ s.toInt ≤ 1) :
    Fin64 (add64M m (ExecFloat.Binary.ofNatBits
        ((((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)) + sgw sg).toNat)
      (mul64M m (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s))
        (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 Eb - 54#64) <<< 52) + sgw sg).toNat))) ∧
    val (add64M m (ExecFloat.Binary.ofNatBits
        ((((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)) + sgw sg).toNat)
      (mul64M m (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s))
        (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 Eb - 54#64) <<< 52) + sgw sg).toNat))) =
      Model.roundAt fmt (sgr sg * (((b : ℝ) + (s.toInt : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076))) m := by
  -- the words
  have w1 : (((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)).toNat =
      (Eb - 1) * 2 ^ 52 + b / 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    show ((2 ^ 64 - 1 + Eb % 2 ^ 64) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64 + b % 2 ^ 64 / 2 ^ 1) % 2 ^ 64 = _
    rw [show (2 ^ 64 - 1 + Eb % 2 ^ 64) % 2 ^ 64 = Eb - 1 by omega,
      show b % 2 ^ 64 = b by omega]
    omega
  have w2 : ((BitVec.ofNat 64 Eb - 54#64) <<< 52).toNat = (Eb - 55) * 2 ^ 52 + 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    show (2 ^ 64 - 54 + Eb % 2 ^ 64) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64 = _
    rw [show (2 ^ 64 - 54 + Eb % 2 ^ 64) % 2 ^ 64 = Eb - 54 by omega]
    omega
  have w1s := add_sg sg (w := ((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1))
    (by rw [w1]; omega)
  have w2s := add_sg sg (w := (BitVec.ofNat 64 Eb - 54#64) <<< 52) (by rw [w2]; omega)
  rw [w1] at w1s; rw [w2] at w2s
  have hk : (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s).toInt = 2 * (b % 2 : ℕ) + s.toInt := by
    have ha : (((BitVec.ofNat 64 b &&& 1#64) <<< 1)).toInt = 2 * (b % 2 : ℕ) := by
      have hn : ((BitVec.ofNat 64 b &&& 1#64) <<< 1).toNat = 2 * (b % 2) := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        show (b % 2 ^ 64 &&& 1) * 2 ^ 1 % 2 ^ 64 = _
        rw [Nat.and_one_is_mod]; omega
      have : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rw [BitVec.toInt_eq_toNat_cond, hn, ite_eq_left (by omega)]; push_cast; ring
    rw [BitVec.toInt_add, ha]
    have : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
  -- the values
  obtain ⟨fh, vh⟩ := val_ofNatBits_grid sg (Eb - 1) (b / 2) (by omega) (by omega) (Or.inr (by omega))
  obtain ⟨ft, vt⟩ := val_ofNatBits_grid sg (Eb - 55) (2 ^ 52) (by norm_num) (by omega) (Or.inr le_rfl)
  rw [show (if sg then 2 ^ 63 else 0) + (Eb - 1) * 2 ^ 52 + b / 2 =
    ((((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)) + sgw sg).toNat by
      rw [w1s]; ring] at fh vh
  rw [show (if sg then 2 ^ 63 else 0) + (Eb - 55) * 2 ^ 52 + 2 ^ 52 =
    (((BitVec.ofNat 64 Eb - 54#64) <<< 52) + sgw sg).toNat by rw [w2s]; ring] at ft vt
  have hsg : (if sg then (-1 : ℝ) else 1) = sgr sg := rfl
  rw [hsg] at vh vt
  have hsa : |sgr sg| = 1 := by unfold sgr; cases sg <;> norm_num
  obtain ⟨fk, vk⟩ := cvt64M_exact m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s) (by
    rw [hk]; have : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [abs_lt]; constructor <;> push_cast <;> omega)
  rw [hk] at vk
  set k : ℤ := 2 * (b % 2 : ℕ) + s.toInt with hk_def
  have hk3 : |k| < 2 ^ 53 := by
    have : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [abs_lt]; constructor <;> omega
  -- `±k·2^(Eb-1077)`, exactly
  have hkt : val (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s)) *
      val (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 Eb - 54#64) <<< 52) + sgw sg).toNat : Binary64) =
      sgr sg * ((k : ℝ) * 2 ^ ((Eb : ℤ) - 1077)) := by
    rw [vk, vt]
    rw [show ((Eb - 55 : ℕ) : ℤ) - 1074 = ((Eb : ℤ) - 1077) - 52 by push_cast [show 55 ≤ Eb by omega]; ring,
      zpow_sub₀ (by norm_num)]
    push_cast; field_simp; norm_num
  have hk4 : |(k : ℝ)| ≤ 3 := by
    have : |k| ≤ 3 := by have : b % 2 < 2 := Nat.mod_lt _ (by norm_num); rw [abs_le]; constructor <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  obtain ⟨fp, vp⟩ := mulM_spec m fk ft (by
    rw [hkt, abs_mul, hsa, one_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    calc |(k : ℝ)| * 2 ^ ((Eb : ℤ) - 1077) ≤ 3 * 2 ^ ((1560 : ℤ) - 1077) :=
          mul_le_mul hk4 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have hgrid : OnGrid (sgr sg * ((k : ℝ) * 2 ^ ((Eb : ℤ) - 1077))) := by
    have hk' : |(if sg then -k else k)| < 2 ^ 53 := by cases sg <;> simpa using hk3
    have := onGrid_of_int (if sg then -k else k) ((Eb : ℤ) - 1077) hk' (by omega)
    convert this using 1
    unfold sgr; cases sg <;> push_cast <;> simp
  rw [hkt, roundAtM_of_onGrid m hgrid] at vp
  -- the sum
  have hsum : val (ExecFloat.Binary.ofNatBits ((((BitVec.ofNat 64 Eb - 1#64) <<< 52) +
      (BitVec.ofNat 64 b >>> 1)) + sgw sg).toNat : Binary64) +
      val (mul64M m (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s))
        (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 Eb - 54#64) <<< 52) + sgw sg).toNat)) =
      sgr sg * (((b : ℝ) + (s.toInt : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076)) := by
    rw [vh, show val (mul64M m _ _) = _ from vp, hk_def]
    have hb2 : (b : ℝ) = 2 * ((b / 2 : ℕ) : ℝ) + ((b % 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod b 2; exact_mod_cast this.symm
    set t := (2 : ℝ) ^ ((Eb : ℤ) - 1077)
    have e1 : (2 : ℝ) ^ (((Eb - 1 : ℕ) : ℤ) - 1074) = 4 * t := by
      rw [show ((Eb - 1 : ℕ) : ℤ) - 1074 = ((Eb : ℤ) - 1077) + 2 by push_cast [show 1 ≤ Eb by omega]; ring,
        zpow_add₀ (by norm_num)]; norm_num; ring
    have e2 : (2 : ℝ) ^ ((Eb : ℤ) - 1076) = 2 * t := by
      rw [show (Eb : ℤ) - 1076 = ((Eb : ℤ) - 1077) + 1 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [e1, e2, Int.cast_add, Int.cast_mul, Int.cast_natCast, hb2]
    push_cast; ring
  have hsb : |sgr sg * (((b : ℝ) + (s.toInt : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076))| ≤ 2 ^ (1023 : ℤ) := by
    have hs1 : (-1 : ℝ) ≤ s.toInt := by exact_mod_cast hs.1
    have hs2 : (s.toInt : ℝ) ≤ 1 := by exact_mod_cast hs.2
    have hb' : (b : ℝ) ≤ 2 ^ 54 := by exact_mod_cast hb2
    have hb'' : (2 : ℝ) ^ 53 ≤ b := by exact_mod_cast hb1
    rw [abs_mul, hsa, one_mul, abs_mul, abs_of_pos (two_zpow_pos _), abs_of_pos (by linarith only [hs1, hb''])]
    calc ((b : ℝ) + (s.toInt : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076) ≤ 2 ^ 55 * 2 ^ ((1560 : ℤ) - 1076) :=
          mul_le_mul (by linarith only [hs2, hb']) (zpow_le_zpow_right₀ (by norm_num) (by omega))
            (by positivity) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fy, vy⟩ := addM_spec m fh fp (by rw [hsum]; exact hsb)
  rw [hsum] at vy
  exact ⟨fy, vy⟩

/-- **The rounding of `±B·u`** from `±(b + s/2)·u` rounded, for `B` in `[2^53, 2^54]` placed by the
side `s`. -/
theorem isRound_cellOut (m : Mode) (sg : Bool) {y : Binary64} (hy : Fin64 y) {b Eb : ℕ} {s : ℤ} {F : ℝ}
    (hE1 : 511 ≤ Eb) (hF1 : 2 ^ 53 ≤ F) (hF2 : F ≤ 2 ^ 54)
    (hv : val y = Model.roundAt fmt (sgr sg * (((b : ℝ) + (s : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076))) m)
    (hc : (s = 0 ∧ (b : ℝ) = F) ∨ (s = 1 ∧ (b : ℝ) < F ∧ F < b + 1) ∨ (s = -1 ∧ (b : ℝ) - 1 < F ∧ F < b)) :
    IsRound m (sgr sg * (F * 2 ^ ((Eb : ℤ) - 1076))) y := by
  have hu : 0 < (2 : ℝ) ^ ((Eb : ℤ) - 1076) := two_zpow_pos _
  set uu := (2 : ℝ) ^ ((Eb : ℤ) - 1076)
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hsa : ∀ t : ℝ, |sgr sg * t| = |t| := fun t => by
    rw [abs_mul]; unfold sgr; cases sg <;> norm_num
  have hsn : ∀ t t' : ℝ, 0 < t → 0 < t' → (sgr sg * t < 0 ↔ sgr sg * t' < 0) := fun t t' h h' => by
    unfold sgr; cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro _ <;>
      linarith
  rcases hc with ⟨rfl, hbF⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · -- exact
    rw [show ((b : ℝ) + ((0 : ℤ) : ℝ) / 2) * uu = F * uu by rw [hbF]; push_cast; ring] at hv
    have hmin : (2 : ℝ) ^ (-1022 : ℤ) ≤ |sgr sg * (F * uu)| := by
      rw [hsa, abs_of_pos (mul_pos hF0 hu)]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ 53 * 2 ^ ((511 : ℤ) - 1076) := by
            rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ F * uu := mul_le_mul hF1 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
            hF0.le
    have hr := roundAtM_relErr m hmin
    have hne : Model.roundAt fmt (sgr sg * (F * uu)) m ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg] at hr
      have h2u : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
      rw [h2u] at hr
      have := abs_pos.2 (mul_pos hF0 hu).ne'
      rw [hsa] at hr
      linarith only [hr, this]
    have hmax : |Model.roundAt fmt (sgr sg * (F * uu)) m| ≤ maxR := by rw [← hv]; exact abs_val_le_max hy
    unfold IsRound
    rw [ite_eq_left hmax]
    exact ⟨hy, hv, fun h => absurd h hne⟩
  · -- `b < F < b + 1`
    have hb1 : 2 ^ 53 ≤ b := by
      have : (2 : ℝ) ^ 53 < b + 1 := lt_of_le_of_lt hF1 h2
      have h' : ((2 ^ 53 - 1 : ℕ) : ℝ) < b := by
        rw [Nat.cast_sub (by norm_num)]; push_cast; linarith only [this]
      have := Nat.cast_lt.1 h'
      omega
    have hb2 : b + 1 ≤ 2 ^ 54 := by
      have : (b : ℝ) < 2 ^ 54 := lt_of_lt_of_le h1 hF2
      have : b < 2 ^ 54 := by exact_mod_cast this
      omega
    have g1 := g54_pt (K := Eb) (by omega) hb1 (by omega)
    have g2 := g54_pt (K := Eb) (b := b + 1) (by omega) (by omega) hb2
    rw [show Eb * 2 ^ 53 + (b + 1 - 2 ^ 53) = Eb * 2 ^ 53 + (b - 2 ^ 53) + 1 by omega] at g2
    have hz : 0 < ((b : ℝ) + ((1 : ℤ) : ℝ) / 2) * uu := by positivity
    have hvp : 0 < F * uu := mul_pos hF0 hu
    refine isRound_of_cell m (n := Eb * 2 ^ 53 + (b - 2 ^ 53)) (by omega) hy hv
      (hsn _ _ hz hvp) ?_ ?_ ?_ ?_
    · rw [hsa, abs_of_pos hz, g1]; push_cast; exact mul_lt_mul_of_pos_right (by linarith) hu
    · rw [hsa, abs_of_pos hz, g2]; push_cast; exact mul_lt_mul_of_pos_right (by linarith) hu
    · rw [hsa, abs_of_pos hvp, g1]; exact mul_lt_mul_of_pos_right h1 hu
    · rw [hsa, abs_of_pos hvp, g2]; push_cast; exact mul_lt_mul_of_pos_right h2 hu
  · -- `b - 1 < F < b`
    have hb1 : 2 ^ 53 ≤ b - 1 := by
      have : (2 : ℝ) ^ 53 < b := lt_of_le_of_lt hF1 h2
      have : 2 ^ 53 < b := by exact_mod_cast this
      omega
    have hb2 : b ≤ 2 ^ 54 := by
      have : (b : ℝ) - 1 < 2 ^ 54 := lt_of_lt_of_le h1 hF2
      have : (b : ℝ) < 2 ^ 54 + 1 := by linarith only [this]
      have : b < 2 ^ 54 + 1 := by exact_mod_cast this
      omega
    have g1 := g54_pt (K := Eb) (b := b - 1) (by omega) hb1 (by omega)
    have g2 := g54_pt (K := Eb) (b := b) (by omega) (by omega) hb2
    rw [show Eb * 2 ^ 53 + (b - 2 ^ 53) = Eb * 2 ^ 53 + (b - 1 - 2 ^ 53) + 1 by omega] at g2
    have hb1' : ((b - 1 : ℕ) : ℝ) = b - 1 := by push_cast [show 1 ≤ b by omega]; ring
    have hz : 0 < ((b : ℝ) + ((-1 : ℤ) : ℝ) / 2) * uu := by
      have : (2 : ℝ) ^ 53 ≤ b - 1 := by rw [← hb1']; exact_mod_cast hb1
      push_cast
      exact mul_pos (by linarith only [this]) hu
    have hvp : 0 < F * uu := mul_pos hF0 hu
    refine isRound_of_cell m (n := Eb * 2 ^ 53 + (b - 1 - 2 ^ 53)) (by omega) hy hv
      (hsn _ _ hz hvp) ?_ ?_ ?_ ?_
    · rw [hsa, abs_of_pos hz, g1, hb1']; push_cast; exact mul_lt_mul_of_pos_right (by linarith) hu
    · rw [hsa, abs_of_pos hz, g2]; push_cast; exact mul_lt_mul_of_pos_right (by linarith) hu
    · rw [hsa, abs_of_pos hvp, g1, hb1']; exact mul_lt_mul_of_pos_right h1 hu
    · rw [hsa, abs_of_pos hvp, g2]; exact mul_lt_mul_of_pos_right h2 hu

private theorem sgw_false : sgw false = 0#64 := rfl

private theorem sgr_false : sgr false = 1 := rfl

/-- **The output words**, positive: `bh + t` rounded once is `(b + s/2)·2^(Eb - 1076)` rounded. -/
theorem cellOut_spec_pos (m : Mode) {b Eb : ℕ} {s : BitVec 64} (hb1 : 2 ^ 53 ≤ b) (hb2 : b ≤ 2 ^ 54)
    (hE1 : 511 ≤ Eb) (hE2 : Eb ≤ 1560) (hs : -1 ≤ s.toInt ∧ s.toInt ≤ 1) :
    Fin64 (add64M m (ExecFloat.Binary.ofNatBits
        (((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)).toNat)
      (mul64M m (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s))
        (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 Eb - 54#64) <<< 52).toNat))) ∧
    val (add64M m (ExecFloat.Binary.ofNatBits
        (((BitVec.ofNat 64 Eb - 1#64) <<< 52) + (BitVec.ofNat 64 b >>> 1)).toNat)
      (mul64M m (cvt64M m (((BitVec.ofNat 64 b &&& 1#64) <<< 1) + s))
        (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 Eb - 54#64) <<< 52).toNat))) =
      Model.roundAt fmt (((b : ℝ) + (s.toInt : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076)) m := by
  have h := cellOut_spec m false hb1 hb2 hE1 hE2 hs
  rw [sgw_false, BitVec.add_zero, BitVec.add_zero, sgr_false, one_mul] at h
  exact h

/-- **The rounding of `F·u`**, positive, for `F` in `(2^53, 2^54]` placed by the side `s`. -/
theorem isRound_cellOut_pos (m : Mode) {y : Binary64} (hy : Fin64 y) {b Eb : ℕ} {s : ℤ} {F : ℝ}
    (hE1 : 511 ≤ Eb) (hF1 : 2 ^ 53 < F) (hF2 : F ≤ 2 ^ 54)
    (hv : val y = Model.roundAt fmt (((b : ℝ) + (s : ℝ) / 2) * 2 ^ ((Eb : ℤ) - 1076)) m)
    (hc : (s = 0 ∧ (b : ℝ) = F) ∨ (s = 1 ∧ (b : ℝ) < F ∧ F < b + 1) ∨ (s = -1 ∧ (b : ℝ) - 1 < F ∧ F < b)) :
    IsRound m (F * 2 ^ ((Eb : ℤ) - 1076)) y := by
  have h := isRound_cellOut m false hy hE1 hF1.le hF2 (by rw [sgr_false, one_mul]; exact hv) hc
  rwa [sgr_false, one_mul] at h

end Mathri.F64
