/-
`log(X + T)/L` for a double-double argument without FMA, on the front of `Mathri.Log1p.F64.NoFma.Front`,
with `d1 = d - v·d`:

* base `e`: `t = v`, `a = lo + d1` (`lfDDN_pre`);
* another base: `vh` is `v` without its low 27 bits, `Chh` is `C0h` cut to 26 bits, and
  `C2 = RN(C0h - Chh + C0l)`,

      t = vh·Chh                                          exact
      a = (v - vh)·Chh + (v·C2 + (d1·C0h + lo))           the first product exact

  (`lfDDgN_pre`). `a` reaches `2^-24·|v|`.
-/
module

public import Mathri.Log1p.F64.NoFma.Front
public import Mathri.Log1p.F64.DDLg
import Mathri.Log.F64.CR.FastDDErr
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The words of `1/L` without FMA: the head cut to 26 bits, and the rest. -/
structure LNWords where
  chh : Nat
  c2 : Nat

/-- What they are: `chh = m·2^-g` and `chh + c2` close to `C0h + C0l`. -/
def lnOK (W : LNWords) (c0h c0l : ℚ) (m g : ℕ) (chh c2 : ℚ) : Bool :=
  decodes W.chh chh && decodes W.c2 c2 && decide (chh * 2 ^ g = m) && decide (m ≤ 2 ^ 26) &&
    decide (g ≤ 27) && decide (|c2| ≤ 1 / 2 ^ 25) && decide (|chh + c2 - (c0h + c0l)| ≤ 1 / 2 ^ 78)

/-- `v` without its low 27 bits. -/
def lfVh (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&&
    0xfffffffff8000000#64).toNat

/-- `d1 = d·(1 - v)`. With `v·d` for a term, a small `v` and `X` near `2^1019` would raise underflow. -/
def lfD1N (P : LFWords) (X T : Binary64) : Binary64 := lfD P X T * (d64 wOne64 - lfVN P X)

/-- The head `t`, base `e` if `e`. -/
def lfTN (e : Bool) (P : LFWords) (W : LNWords) (X : Binary64) : Binary64 :=
  if e then lfVN P X else lfVh (lfVN P X) * d64 W.chh

/-- The rest `a`. -/
def lfAN (e : Bool) (P : LFWords) (W : LNWords) (X T : Binary64) : Binary64 :=
  if e then lfLoN P X + lfD1N P X T else
    (lfVN P X - lfVh (lfVN P X)) * d64 W.chh +
      (lfVN P X * d64 W.c2 + (lfD1N P X T * d64 P.c0h + lfLoN P X))

/-! ## The split of `v` -/

private theorem mask27 {w : BitVec 64} :
    (w &&& 0xfffffffff8000000#64).toNat = w.toNat / 2 ^ 27 * 2 ^ 27 := by
  rw [BitVec.toNat_and, show (0xfffffffff8000000#64).toNat = (2 ^ 37 - 1) <<< 27 from rfl]
  have hw : w.toNat < 2 ^ 64 := w.isLt
  have : w.toNat &&& ((2 ^ 37 - 1) <<< 27) = ((w.toNat >>> 27) &&& (2 ^ 37 - 1)) <<< 27 := by
    rw [Nat.shiftLeft_and_distrib]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hk : 27 ≤ k
    · simp [hk, Nat.add_sub_cancel' hk]
    · simp [hk]
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

/-- **The split**: `vh = A·2^27·2^e` and `v = vh + B·2^e`, `A` of 26 bits and `B` of 27. -/
private theorem vh_split {v : Binary64} (fv : Fin64 v) (v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v|) :
    Fin64 (lfVh v) ∧ ∃ A B e : ℤ, |A| ≤ 2 ^ 26 ∧ |B| ≤ 2 ^ 27 ∧ -900 ≤ e ∧
      val (lfVh v) = A * 2 ^ (e + 27) ∧ val v - val (lfVh v) = B * 2 ^ e ∧
      |val v - val (lfVh v)| ≤ |val v| / 2 ^ 25 := by
  have hw := toNatBits_lt64 v
  have hfv := (fin_iff_word64 v).1 fv
  have hb : ExecFloat.Binary.toNatBits (lfVh v) = ExecFloat.Binary.toNatBits v / 2 ^ 27 * 2 ^ 27 := by
    unfold lfVh
    rw [mask27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have fh : Fin64 (lfVh v) := (fin_iff_word64 _).2 (by rw [hb]; omega)
  refine ⟨fh, ?_⟩
  rcases v0 with h0 | h0
  · have hz := sp64_zero fv h0
    have hz' : val (lfVh v) = 0 := by
      exact (val_word_sign _ fh).2.2.2 (by rw [hb]; omega)
    exact ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by rw [hz']; norm_num,
      by rw [hz', h0]; norm_num, by rw [hz', h0]; norm_num⟩
  · have hwc : (0x3c30000000000000 : ℕ) ≤ ExecFloat.Binary.toNatBits v % 2 ^ 63 := by
      by_contra hc
      have h1 := (word_cmp fv (c := 0x3c30000000000000) (by norm_num)).1 (not_le.1 hc)
      rw [show wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 by unfold wordAbs; norm_num] at h1
      exact absurd h0 (not_le.2 h1)
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits v % 2 ^ 63 := by omega
    have e1 := val_word fv hn
    have e2 := val_word fh (by rw [hb]; omega)
    rw [hb] at e2
    set w := ExecFloat.Binary.toNatBits v
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℤ, ((if w < 2 ^ 63 then 1 else -1 : ℝ) = σ) ∧ (σ = 1 ∨ σ = -1) := by
      split_ifs
      · exact ⟨1, by norm_num, .inl rfl⟩
      · exact ⟨-1, by norm_num, .inr rfl⟩
    rw [hσ] at e1
    rw [show (if w / 2 ^ 27 * 2 ^ 27 < 2 ^ 63 then 1 else -1 : ℝ) = if w < 2 ^ 63 then 1 else -1 from
      if_congr (by omega) rfl rfl, hσ] at e2
    obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (2 ^ 52 + w % 2 ^ 52) / 2 ^ 27 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ, B = w % 2 ^ 27 := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = ((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 := ⟨_, rfl⟩
    have a1 : wordAbs (w % 2 ^ 63) = ((A : ℝ) * 2 ^ 27 + B) * 2 ^ e := by
      unfold wordAbs
      rw [← he, show 2 ^ 52 + w % 2 ^ 63 % 2 ^ 52 = A * 2 ^ 27 + B by omega]; push_cast; ring
    have a2 : wordAbs (w / 2 ^ 27 * 2 ^ 27 % 2 ^ 63) = (A : ℝ) * 2 ^ 27 * 2 ^ e := by
      unfold wordAbs
      rw [show w / 2 ^ 27 * 2 ^ 27 % 2 ^ 63 / 2 ^ 52 = w % 2 ^ 63 / 2 ^ 52 by omega, ← he,
        show 2 ^ 52 + w / 2 ^ 27 * 2 ^ 27 % 2 ^ 63 % 2 ^ 52 = A * 2 ^ 27 by omega]; push_cast; ring
    rw [a1] at e1
    rw [a2] at e2
    have hq := two_zpow_pos e
    have hd : val v - val (lfVh v) = ((σ * B : ℤ) : ℝ) * 2 ^ e := by rw [e1, e2]; push_cast; ring
    have aσ : |σ| = 1 := by rcases hσ' with h | h <;> rw [h] <;> rfl
    have aσr : |(σ : ℝ)| = 1 := by exact_mod_cast aσ
    refine ⟨σ * A, σ * B, e, ?_, ?_, by omega, ?_, hd, ?_⟩
    · rw [abs_mul, aσ, one_mul, Nat.abs_cast]; exact_mod_cast (by omega : A ≤ 2 ^ 26)
    · rw [abs_mul, aσ, one_mul, Nat.abs_cast]; exact_mod_cast (by omega : B ≤ 2 ^ 27)
    · rw [e2, zpow_add₀ (by norm_num)]; push_cast; norm_num; ring
    · rw [hd, e1, abs_mul, abs_mul σ.cast, aσr, one_mul, abs_of_pos hq]
      push_cast
      rw [abs_mul, aσr, one_mul, Nat.abs_cast, abs_of_nonneg (by positivity)]
      have h1 : (B : ℝ) ≤ 2 ^ 27 := by exact_mod_cast (by omega : B ≤ 2 ^ 27)
      have h2 : (2 : ℝ) ^ 25 ≤ A := by exact_mod_cast (by omega : 2 ^ 25 ≤ A)
      have h3 : (B : ℝ) ≤ (A * 2 ^ 27 + B) / 2 ^ 25 := by
        have := (Nat.cast_nonneg B : (0 : ℝ) ≤ B); linarith only [h1, h2, this]
      have := mul_le_mul_of_nonneg_right h3 hq.le
      linarith only [this]

/-! ## `d1` -/

/-- **`d1 = d - v·d`**, close to `d·(1 - v)`. -/
theorem lfD1_nofma {v d : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 23 / 4000) (fd : Fin64 d)
    (hd : |val d| ≤ 2) : Fin64 (d * (d64 wOne64 - v)) ∧
      |val (d * (d64 wOne64 - v)) - (-val v * val d + val d)| ≤
        203 / 100 * |-val v * val d + val d| / 2 ^ 53 + 1 / 2 ^ 198 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨g1, w1⟩ := sub_ok f1 fv (by
    rw [v1]; have := abs_sub 1 (val v); rw [abs_one] at this; linarith only [this, hv])
  rw [v1] at w1
  have r1 := rn_err (1 - val v)
  rw [← w1] at r1
  obtain ⟨i1, i2⟩ := abs_le.1 hv
  have hp : 0 < 1 - val v := by linarith only [i2]
  rw [abs_of_pos hp] at r1
  have d0 := abs_nonneg (val d)
  have e : -val v * val d + val d = val d * (1 - val v) := by ring
  have b1 : |val d * (val (d64 wOne64 - v) - (1 - val v))| ≤
      101 / 100 * |val d * (1 - val v)| / 2 ^ 53 := by
    rw [abs_mul, abs_mul, abs_of_pos hp]
    have h1 := mul_le_mul_of_nonneg_left r1 d0
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [i2] : 99 / 100 ≤ 1 - val v) d0
    linarith only [h1, h2, d0]
  have b2 : |val d * (1 - val v)| ≤ 3 := by
    rw [abs_mul, abs_of_pos hp]
    have := mul_le_mul hd (by linarith only [i1] : 1 - val v ≤ 11 / 10) hp.le (by norm_num)
    linarith only [this]
  have a1 := abs_add_le (val d * (1 - val v)) (val d * (val (d64 wOne64 - v) - (1 - val v)))
  rw [show val d * (1 - val v) + val d * (val (d64 wOne64 - v) - (1 - val v)) =
    val d * val (d64 wOne64 - v) by ring] at a1
  obtain ⟨g2, w2⟩ := mul_ok fd g1 (by linarith only [a1, b1, b2])
  have r2 := rn_err (val d * val (d64 wOne64 - v))
  rw [← w2] at r2
  refine ⟨g2, ?_⟩
  rw [e]
  have a2 := abs_add_le (val (d * (d64 wOne64 - v)) - val d * val (d64 wOne64 - v))
    (val d * (val (d64 wOne64 - v) - (1 - val v)))
  rw [show val (d * (d64 wOne64 - v)) - val d * val (d64 wOne64 - v) +
    val d * (val (d64 wOne64 - v) - (1 - val v)) =
      val (d * (d64 wOne64 - v)) - val d * (1 - val v) by ring] at a2
  linarith only [a2, r2, a1, b1, abs_nonneg (val d * (1 - val v))]

/-! ## The operations of the base -/

/-- The errors of `t` and `a` on real numbers: `C = C0h + C0l`. -/
private theorem lgN_real {L C ch c2 v vh lo t p1 p2 m a : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hC : |C * L - 1| ≤ 1 / 2 ^ 99) (hC0 : 39 / 100 ≤ C) (hC1 : C ≤ 151 / 100)
    (hc2 : |c2| ≤ 1 / 2 ^ 25) (hch : |ch + c2 - C| ≤ 1 / 2 ^ 78) (hd : |v - vh| ≤ |v| / 2 ^ 25)
    (et : t = vh * ch) (e1 : p1 = (v - vh) * ch) (r2 : Rnd p2 (v * c2)) (rm : Rnd m (p2 + lo))
    (ra : Rnd a (p1 + m)) :
    |a| ≤ 13 / 10 / 2 ^ 24 * |v| + 2 * |lo| + 1 / 2 ^ 198 ∧
      |t + a - (v / L + lo)| ≤ |v| / 2 ^ 75 + |lo| / 2 ^ 50 + 1 / 2 ^ 198 ∧
      |t| * L ≤ (1 + 1 / 2 ^ 20) * |v| + 1 / 2 ^ 198 ∧ 99 / 100 * |v| ≤ |t| * L + 1 / 2 ^ 198 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have v0 := abs_nonneg v
  have l0 := abs_nonneg lo
  have hch' : |ch - C| ≤ 101 / 100 / 2 ^ 24 := by
    have := abs_sub (ch + c2 - C) c2
    rw [show ch + c2 - C - c2 = ch - C by ring] at this
    linarith only [this, hc2, hch]
  have hchb : |ch| ≤ 152 / 100 := by
    obtain ⟨j1, j2⟩ := abs_le.1 hch'
    rw [abs_le]; constructor <;> linarith only [j1, j2, hC0, hC1]
  have b1 : |p1| ≤ 152 / 100 * |v| / 2 ^ 25 := by
    rw [e1, abs_mul]
    have := mul_le_mul hd hchb (abs_nonneg _) (by positivity); linarith only [this]
  have b2 : |v * c2| ≤ |v| / 2 ^ 25 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hc2 v0; linarith only [this]
  obtain ⟨x2, y2⟩ := r2.abs_le b2
  obtain ⟨x3, y3⟩ := rm.abs_le ((abs_add_le p2 lo).trans (add_le_add_left y2 _))
  obtain ⟨x4, y4⟩ := ra.abs_le ((abs_add_le p1 m).trans (add_le_add b1 y3))
  -- `t·L` against `v`
  have k1 : |t * L - v| ≤ 1 / 2 ^ 21 * |v| := by
    have e : t * L - v = v * (C * L - 1) + v * (ch - C) * L - p1 * L := by rw [et, e1]; ring
    rw [e]
    have a1 := abs_sub (v * (C * L - 1) + v * (ch - C) * L) (p1 * L)
    have a2 := abs_add_le (v * (C * L - 1)) (v * (ch - C) * L)
    rw [abs_mul p1, abs_of_pos hL0] at a1
    rw [abs_mul, abs_mul _ L, abs_mul, abs_of_pos hL0] at a2
    have m1 := mul_le_mul_of_nonneg_left hC v0
    have m2 := mul_le_mul (mul_le_mul_of_nonneg_left hch' v0) hL2 hL0.le (by positivity)
    have m3 := mul_le_mul b1 hL2 hL0.le (by positivity)
    linarith only [a1, a2, m1, m2, m3, v0]
  have k2 : |t| * L = |t * L| := by rw [abs_mul, abs_of_pos hL0]
  have k3 := abs_sub_abs_le_abs_sub (t * L) v
  have k4 := abs_sub_abs_le_abs_sub v (t * L)
  rw [abs_sub_comm] at k4
  refine ⟨by linarith only [y4, v0, l0], ?_, by linarith only [k1, k2, k3, v0],
    by linarith only [k1, k2, k4, v0]⟩
  have e : t + a - (v / L + lo) = (a - (p1 + m)) + (m - (p2 + lo)) + (p2 - v * c2) +
      v * (ch + c2 - C) + v * (C * L - 1) / L := by rw [et, e1]; field_simp; ring
  rw [e]
  have a1 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo)) + (p2 - v * c2) + v * (ch + c2 - C))
    (v * (C * L - 1) / L)
  have a2 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo)) + (p2 - v * c2)) (v * (ch + c2 - C))
  have a3 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo))) (p2 - v * c2)
  have a4 := abs_add_le (a - (p1 + m)) (m - (p2 + lo))
  have m1 : |v * (C * L - 1) / L| ≤ 1 / 2 ^ 98 * |v| := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hC v0
    have h2 := mul_le_mul_of_nonneg_left hL1 v0
    linarith only [h1, h2, v0]
  have m2 : |v * (ch + c2 - C)| ≤ 1 / 2 ^ 78 * |v| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hch v0; linarith only [this]
  linarith only [a1, a2, a3, a4, m1, m2, x2, x3, x4, v0, l0]

/-- **Another base** without FMA. -/
theorem lfDDgN_pre {P : LFWords} {W : LNWords} {L κ τ : ℝ} {Llo Lhi ch cl c0h c0l chh c2 : ℚ} {m g : ℕ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) (hW : lnOK W c0h c0l m g chh c2 = true) {X T : Binary64}
    (hτ : τ ≤ 13 / 4) (hτκ : τ ≤ κ * L)
    (fX : Fin64 X) (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ τ / 2 ^ 53 * val X) (hY0 : 1 / 2 ^ 24 ≤ |Real.log (val X + val T)|) :
    LFPreN (lfG L) κ (lfVN P X) (lfSN P X) (lfTN false P W X) (lfAN false P W X T)
        (Real.log (val X + val T) / L) ∧
      val (lfVN P X) * val (lfVN P X) ≤ 17 / 1000 * (|val (lfSN P X) + val (lfTN false P W X)| * L) := by
  obtain ⟨k, r, h⟩ := lfRedN_spec hI fX hX0
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hv := h.hv
  have fv := h.fv
  obtain ⟨fd, bd, -⟩ := lfD_spec h hτ hX0 (.inl hX1) fT hT
  have hd0 := lfD1_nofma fv hv fd bd
  rw [show lfD P X T * (d64 wOne64 - lfVN P X) = lfD1N P X T from rfl] at hd0
  obtain ⟨fd1, hd1⟩ := hd0
  obtain ⟨b1, hreal⟩ := lfD1_spec2 h hτ hX0 (.inl hX1) fT hT hd1
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fc, vc⟩ := of_decodes hd.1.2
  simp only [lnOK, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := hW
  obtain ⟨fH, vH⟩ := of_decodes w1
  obtain ⟨f2, v2⟩ := of_decodes w2
  have w6' : |(c2 : ℝ)| ≤ 1 / 2 ^ 25 := by have := (Rat.cast_le (K := ℝ)).2 w6; push_cast at this; exact this
  have w7' : |(chh : ℝ) + c2 - (c0h + c0l)| ≤ 1 / 2 ^ 78 := by
    have := (Rat.cast_le (K := ℝ)).2 w7; push_cast at this; exact this
  have vH' : (chh : ℝ) = ((m : ℤ) : ℝ) * 2 ^ (-(g : ℤ)) := by
    have : ((chh * 2 ^ g : ℚ) : ℝ) = ((m : ℚ) : ℝ) := congrArg _ w3
    push_cast at this
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff (by positivity)]
    exact_mod_cast this
  have hlo1 : |val (lfLoN P X)| ≤ 1 / 2 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨cl1, cl2⟩ := abs_le.1 hcl
  have hHb : |(chh : ℝ)| ≤ 2 := by
    obtain ⟨i1, i2⟩ := abs_le.1 w6'
    obtain ⟨i3, i4⟩ := abs_le.1 w7'
    rw [abs_le]; constructor <;> linarith only [i1, i2, i3, i4, cl1, cl2, hc0, hc1]
  -- `lo' = d1·C0h + lo`
  have b2 : |val (lfD1N P X T) * c0h| ≤ 125 / 100 / 2 ^ 51 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
    have := mul_le_mul b1 hc1 (by linarith only [hc0]) (by norm_num); linarith only [this]
  obtain ⟨g1, rg1⟩ := lf_mul fd1 fc (by rw [vc]; exact b2.trans (by norm_num))
  rw [vc] at rg1
  obtain ⟨x1, y1⟩ := rg1.abs_le b2
  have b3 := abs_add_le (val (lfD1N P X T * d64 P.c0h)) (val (lfLoN P X))
  obtain ⟨g2, rg2⟩ := lf_add g1 h.flo (by linarith only [b3, y1, hlo1])
  obtain ⟨-, y2⟩ := rg2.abs_le (b3.trans (add_le_add_left y1 _))
  set lo' := lfD1N P X T * d64 P.c0h + lfLoN P X with hlo'
  have e2 : |val lo' - (val (lfD1N P X T) * c0h + val (lfLoN P X))| ≤
      |val lo'| / 2 ^ 52 + 1 / 2 ^ 103 := by
    have h1 := abs_sub_abs_le_abs_sub (val (lfD1N P X T * d64 P.c0h) + val (lfLoN P X)) (val lo')
    rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val lo' - (val (lfD1N P X T * d64 P.c0h) + val (lfLoN P X)))
      (val (lfD1N P X T * d64 P.c0h) - val (lfD1N P X T) * c0h)
    rw [show val lo' - (val (lfD1N P X T * d64 P.c0h) + val (lfLoN P X)) +
      (val (lfD1N P X T * d64 P.c0h) - val (lfD1N P X T) * c0h) =
      val lo' - (val (lfD1N P X T) * c0h + val (lfLoN P X)) by ring] at h2
    rw [Rnd] at rg2
    linarith only [rg2, h1, h2, x1, abs_nonneg (val lo')]
  have blo : |val lo'| ≤ 3 / 4 := by linarith only [y2, hlo1]
  -- `t` and the exact product
  obtain ⟨fh, A, B, e, hA, hB, he, vh, vd, hdv⟩ := vh_split fv h.v0
  have hm : |(m : ℤ)| ≤ 2 ^ 26 := by rw [Nat.abs_cast]; exact_mod_cast w4
  have pg : ∀ n k : ℤ, ((n : ℝ) * 2 ^ k) * chh = ((n * m : ℤ) : ℝ) * 2 ^ (k - g) := by
    intro n k
    rw [vH', show k - (g : ℤ) = k + -(g : ℤ) by ring, zpow_add₀ (by norm_num)]; push_cast; ring
  have bh : |val (lfVh (lfVN P X))| ≤ 1 / 100 := by
    have := abs_sub (val (lfVN P X)) (val (lfVN P X) - val (lfVh (lfVN P X)))
    rw [sub_sub_cancel] at this
    linarith only [this, hdv, hv]
  obtain ⟨ft, vt⟩ := mul_ok fh fH (by
    rw [vH, abs_mul]
    have := mul_le_mul bh hHb (abs_nonneg _) (by norm_num); linarith only [this])
  have et : val (lfVh (lfVN P X) * d64 W.chh) = val (lfVh (lfVN P X)) * chh := by
    rw [vt, vH, vh, pg]
    refine roundAt_of_onGrid (onGrid_of_int_le _ _ ?_ (by omega))
    rw [abs_mul]
    exact (mul_le_mul hA hm (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fs, vs⟩ := sub_ok fv fh (by linarith only [hdv, hv])
  have es : val (lfVN P X - lfVh (lfVN P X)) = val (lfVN P X) - val (lfVh (lfVN P X)) := by
    rw [vs, vd]
    exact roundAt_of_onGrid (onGrid_of_int_le _ _ (hB.trans (by norm_num)) (by omega))
  obtain ⟨f1, v1⟩ := mul_ok fs fH (by
    rw [es, vH, abs_mul]
    have := mul_le_mul (hdv.trans (by linarith only [hv] : _ ≤ (1 : ℝ))) hHb (abs_nonneg _) (by norm_num)
    linarith only [this])
  have e1 : val ((lfVN P X - lfVh (lfVN P X)) * d64 W.chh) =
      (val (lfVN P X) - val (lfVh (lfVN P X))) * chh := by
    rw [v1, es, vH, vd, pg]
    refine roundAt_of_onGrid (onGrid_of_int_le _ _ ?_ (by omega))
    rw [abs_mul]
    exact (mul_le_mul hB hm (abs_nonneg _) (by norm_num)).trans (by norm_num)
  -- the sum
  have b4 : |val (lfVN P X) * c2| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hv w6' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f3, r3⟩ := lf_mul fv f2 (by rw [v2]; exact b4.trans (by norm_num))
  rw [v2] at r3
  have y3 := (r3.abs_le b4).2
  have b5 := abs_add_le (val (lfVN P X * d64 W.c2)) (val lo')
  obtain ⟨f4, r4⟩ := lf_add f3 g2 (by linarith only [b5, y3, blo])
  have y4 := (r4.abs_le (X := 2) (by linarith only [b5, y3, blo])).2
  have b6 : |val ((lfVN P X - lfVh (lfVN P X)) * d64 W.chh)| ≤ 2 := by
    rw [e1, abs_mul]
    have := mul_le_mul (hdv.trans (by linarith only [hv] : _ ≤ (1 : ℝ))) hHb (abs_nonneg _) (by norm_num)
    linarith only [this]
  have b7 := abs_add_le (val ((lfVN P X - lfVh (lfVN P X)) * d64 W.chh)) (val (lfVN P X * d64 W.c2 + lo'))
  obtain ⟨fa, ra⟩ := lf_add f1 f4 (by linarith only [b7, b6, y4])
  obtain ⟨c1, c2', c3, c6⟩ := lgN_real hL1 hL2 hc (by linarith only [cl1, hc0]) (by linarith only [cl2, hc1])
    w6' w7' hdv et e1 r3 r4 ra
  have c4 : 39 / 100 * |val (lfVN P X)| ≤ |val (lfVh (lfVN P X) * d64 W.chh)| + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfVh (lfVN P X) * d64 W.chh)))
    rcases h.v0 with h0 | h0
    · rw [h0, abs_zero, mul_zero]; positivity
    · linarith only [this, c6, h0]
  have c5 : |val (lfVh (lfVN P X) * d64 W.chh)| ≤ 1 := by
    rw [et, abs_mul]
    have := mul_le_mul bh hHb (abs_nonneg _) (by norm_num); linarith only [this]
  have ht0 : val (lfVh (lfVN P X) * d64 W.chh) = 0 ∨ 1 / 2 ^ 100 ≤ |val (lfVh (lfVN P X) * d64 W.chh)| := by
    rcases h.v0 with h0 | h0
    · left
      rw [h0, abs_zero, zero_div] at hdv
      rw [et, show val (lfVh (lfVN P X)) = 0 by
        have := abs_eq_zero.1 (le_antisymm hdv (abs_nonneg _)); linarith only [this], zero_mul]
    · right; linarith only [c4, h0]
  obtain ⟨H, -, hvv⟩ := lfDDg_core (Ca := 13 / 10 / 2 ^ 24) (ρ := 1 / 2 ^ 20) h hL1 hL2 hc hcl hτ hτκ
    b1 hreal e2 (by linarith only [y2, abs_nonneg (val (lfLoN P X))]) ft fa c6 c1 c2' c3 c4 c5 ht0
    (by norm_num) (by norm_num) le_rfl hY0
  simp only [lfTN, lfAN, Bool.false_eq_true, ↓reduceIte]
  exact ⟨H, hvv⟩

/-- **Base `e`** without FMA. -/
theorem lfDDN_pre {P : LFWords} {W : LNWords} {κ : ℚ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) {X T : Binary64} (hκ : κ ≤ 13 / 4) (hκ0 : 0 ≤ κ)
    (fX : Fin64 X) (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ κ / 2 ^ 53 * val X) (hY0 : 1 / 2 ^ 27 ≤ |Real.log (val X + val T)|) :
    LFPreN (lfG 1) κ (lfVN P X) (lfSN P X) (lfTN true P W X) (lfAN true P W X T)
        (Real.log (val X + val T)) ∧
      val (lfVN P X) * val (lfVN P X) ≤ 17 / 1000 * (|val (lfSN P X) + val (lfTN true P W X)| * 1) := by
  obtain ⟨k, r, h⟩ := lfRedN_spec hI fX hX0
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  obtain ⟨fd, bd, -⟩ := lfD_spec h hκ' hX0 (.inl hX1) fT hT
  obtain ⟨fd1, hd1⟩ := lfD1_nofma h.fv h.hv fd bd
  simp only [lfTN, lfAN, ↓reduceIte]
  exact ⟨(lfDD_preV h hκ hκ0 fT hX0 (.inl hX1) hT fd1 hd1 hY0 (by rw [sub_self, abs_zero]; positivity)).toN,
    lfVVv h⟩

end Mathri.Log
