/-
The tiny branch of the correctly rounded binary64 `atan2` (`x > 0`, `|y| ≤ |x|`, `Q = a/b ≤ 2^-54`)
as a Lean model: `q = RN(a/b)`, unless the tie test `a2Tie` finds `a/b` to be the subnormal
midpoint `(2k-1)·2^-1075` below `q = k·2^-1074`; then the word `k - 1` (`arctan Q` is below `Q`,
`Mathri.Atan2.tiny_cases`).

With `a = Ma·2^(Ea-1075)`, `b = Mb·2^(Eb-1075)` (significands and biased exponents at least `1`,
from the words, `wMan`, `wExp`) and `S = Ea + 1075 - Eb`, the midpoint is `Ma·2^S = (2k-1)·Mb`.
The test takes `1 ≤ k ≤ 2^52`, `S < 53` (which a tie needs: `2^S` divides `Mb`) and both

* `Ma·2^S ≡ (2k-1)·Mb (mod 2^64)`, by `imul` (`2^S` from a table), and
* `RN((2k-1)·Mb) = Ma·2^S`, in binary64: then the two are within `2^53` of each other.

`a2TinyCR_spec`: the model is `RN(arctan(a/b))`.
-/
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan.F64.Kernel
import Mathri.F64.Cvt
import Mathri.F64.Abs
import Mathri.F64.Scale

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (d64 bits64)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The model -/

/-- `2^i`, `i < 64`. -/
def tPow2 : List (BitVec 64) := (List.range 64).map fun i => BitVec.ofNat 64 (2 ^ i)

/-- The sign mask. -/
def mask63 : BitVec 64 := 0x7fffffffffffffff#64

/-- The biased exponent of a word with a clear sign, at least `1`. -/
def wExp (w : BitVec 64) : BitVec 64 :=
  if (w >>> 52).toNat < (1#64).toNat then 1#64 else w >>> 52

/-- The significand of a word with a clear sign. -/
def wMan (w : BitVec 64) : BitVec 64 := w - ((wExp w - 1#64) <<< 52)

/-- **The tie test** on the words `aw`, `bw` of `a`, `b` and `k` of `RN(a/b)`, signs cleared. -/
def a2Tie (aw bw k : BitVec 64) : Bool :=
  let ma := wMan aw
  let mb := wMan bw
  let s := wExp aw + 1075#64 - wExp bw
  let c := (k <<< 1) - 1#64
  if (k - 1#64).toNat < (0x10000000000000#64).toNat then
    if s.toNat < (53#64).toNat then
      if ((ma * tPow2.getD ((s.setWidth 32).toNat % tPow2.length) 0) ^^^ (c * mb)).toNat <
          (1#64).toNat then
        (if cvt64F c * cvt64F mb < cvt64F ma * d64 ((s + 1023#64) <<< 52).toNat then false
          else if cvt64F ma * d64 ((s + 1023#64) <<< 52).toNat < cvt64F c * cvt64F mb then false
          else true)
      else false
    else false
  else false

/-- **The tiny branch**: `RN(a/b)`, or its predecessor at a subnormal tie. -/
def a2TinyCR (a b : Binary64) : Binary64 :=
  let q := a / b
  let k := bits64 q &&& mask63
  if a2Tie (bits64 a &&& mask63) (bits64 b &&& mask63) k then d64 (k - 1#64).toNat else q

/-! ## Words -/

/-- The biased exponent, at least `1`, of a word with a clear sign. -/
def wE (w : ℕ) : ℕ := max (w / 2 ^ 52) 1

/-- The significand of a word with a clear sign. -/
def wM (w : ℕ) : ℕ := w - (wE w - 1) * 2 ^ 52

theorem wExp_toNat (w : BitVec 64) : (wExp w).toNat = wE w.toNat := by
  unfold wExp wE
  split_ifs with h <;> simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat] at h ⊢ <;> omega

theorem wMan_toNat {w : BitVec 64} (hw : w.toNat < 2 ^ 63) : (wMan w).toNat = wM w.toNat := by
  have he := wExp_toNat w
  unfold wMan wM
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_sub, he]
  unfold wE at *
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (w.toNat / 2 ^ 52) < 2 ^ 11 := by omega
  rw [show (2 ^ 64 - 1 % 2 ^ 64 + max (w.toNat / 2 ^ 52) 1) % 2 ^ 64 = max (w.toNat / 2 ^ 52) 1 - 1
    by omega]
  rw [Nat.mod_eq_of_lt (show (max (w.toNat / 2 ^ 52) 1 - 1) * 2 ^ 52 < 2 ^ 64 by omega)]
  omega

theorem mask_toNat (x : Binary64) :
    (bits64 x &&& mask63).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hw := toNatBits_lt64 x
  unfold mask63
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem wM_lt (w : ℕ) (hw : w < 2 ^ 63) : wM w < 2 ^ 53 := by unfold wM wE; omega

/-- `|x|` from its word: `wM w · 2^(wE w - 1075)`. -/
theorem abs_val_dec {x : Binary64} (hx : Fin64 x) :
    |val x| = (wM (ExecFloat.Binary.toNatBits x % 2 ^ 63) : ℝ) *
      2 ^ ((wE (ExecFloat.Binary.toNatBits x % 2 ^ 63) : ℤ) - 1075) := by
  generalize hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = w
  have hw63 : w < 2 ^ 63 := by omega
  unfold wM wE
  by_cases h : w < 2 ^ 52
  · have hab := val_abs hx
    rw [abs_eq_word, hw] at hab
    rw [← hab, (val_sub_word h).2, show max (w / 2 ^ 52) 1 = 1 by omega,
      show w - (1 - 1) * 2 ^ 52 = w by omega]
    norm_num
  · have := (word_cmp hx (c := w) (by omega)).2.1 hw
    rw [this]
    unfold wordAbs
    rw [show max (w / 2 ^ 52) 1 = w / 2 ^ 52 by omega,
      show w - (w / 2 ^ 52 - 1) * 2 ^ 52 = 2 ^ 52 + w % 2 ^ 52 by omega]

/-- `cvt64` of a word below `2^53`. -/
theorem cvt_small' {a : BitVec 64} (h : a.toNat < 2 ^ 53) :
    Fin64 (cvt64F a) ∧ val (cvt64F a) = a.toNat := by
  obtain ⟨hf, hv⟩ := cvt64_spec a
  refine ⟨hf, ?_⟩
  rw [hv, BitVec.toInt_eq_toNat_of_lt (by omega)]
  have := onGrid_of_int (a.toNat : ℤ) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  rw [zpow_zero, mul_one] at this
  push_cast
  exact roundAt_of_onGrid (by exact_mod_cast this)

/-- The word `(S + 1023)·2^52` is `2^S`. -/
theorem pow_word {S : ℕ} (hS : S < 53) :
    Fin64 (d64 ((S + 1023) * 2 ^ 52)) ∧ val (d64 ((S + 1023) * 2 ^ 52)) = 2 ^ S := by
  have ht : ExecFloat.Binary.toNatBits (d64 ((S + 1023) * 2 ^ 52)) = (S + 1023) * 2 ^ 52 :=
    toNatBits_ofNatBits_lt _ (by omega)
  have hf : Fin64 (d64 ((S + 1023) * 2 ^ 52)) := by
    unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [ht]; omega), ht,
    Nat.mod_eq_of_lt (show (S + 1023) * 2 ^ 52 < 2 ^ 63 by omega)]
  simp only [show (S + 1023) * 2 ^ 52 < 2 ^ 63 by omega, ite_true, one_mul]
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.add_zero, Nat.mul_div_cancel _ (by norm_num),
    show ((S + 1023 : ℕ) : ℤ) - 1075 = (S : ℤ) + (-52) by push_cast; ring,
    zpow_add₀ two_ne_zero, zpow_natCast]
  have : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by norm_num
  push_cast
  linear_combination (2 : ℝ) ^ S * this

theorem xor_lt_one {x y : BitVec 64} : (x ^^^ y).toNat < (1#64).toNat ↔ x = y := by
  constructor
  · intro h
    have h0 : x ^^^ y = 0#64 := BitVec.eq_of_toNat_eq (by simp at h ⊢; omega)
    calc x = x ^^^ (y ^^^ y) := by simp
      _ = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc]
      _ = y := by rw [h0]; simp
  · rintro rfl; simp

theorem tPow2_get {S : ℕ} (hS : S < 64) : tPow2.getD S 0 = BitVec.ofNat 64 (2 ^ S) := by
  simp [tPow2, List.getD_eq_getElem?_getD, hS]

/-! ## The tie test -/

/-- The tie in exponents and significands. -/
theorem tie_arith {Ma Mb EA EB K : ℕ} (hMa1 : Ma < 2 ^ 53) (hMb : 2 ^ 52 ≤ Mb)
    (hMb1 : Mb < 2 ^ 53) (hK1 : 1 ≤ K) :
    (Ma : ℝ) * 2 ^ ((EA : ℤ) - 1075) / ((Mb : ℝ) * 2 ^ ((EB : ℤ) - 1075)) =
        (2 * K - 1) * 2 ^ (-1075 : ℤ) ↔
      EB ≤ EA + 1075 ∧ EA + 1075 - EB < 53 ∧ Ma * 2 ^ (EA + 1075 - EB) = (2 * K - 1) * Mb := by
  have hMb0 : (0 : ℝ) < Mb := by have : (2 : ℝ) ^ 52 ≤ Mb := by exact_mod_cast hMb
                                 linarith only [this]
  have hC : (((2 * K - 1 : ℕ)) : ℝ) = 2 * K - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [div_eq_iff (by positivity)]
  -- both sides times `2^(2150 - EB)`
  have key : (Ma : ℝ) * 2 ^ ((EA : ℤ) - 1075) = (2 * K - 1) * 2 ^ (-1075 : ℤ) *
      ((Mb : ℝ) * 2 ^ ((EB : ℤ) - 1075)) ↔
      (Ma : ℝ) * 2 ^ ((EA : ℤ) + 1075 - EB) = (2 * K - 1 : ℕ) * Mb := by
    rw [hC]
    have e1 : (2 : ℝ) ^ ((EA : ℤ) - 1075) = 2 ^ ((EA : ℤ) + 1075 - EB) * 2 ^ ((EB : ℤ) - 2150) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    have e2 : (2 : ℝ) ^ (-1075 : ℤ) * 2 ^ ((EB : ℤ) - 1075) = 2 ^ ((EB : ℤ) - 2150) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    have hp := two_zpow_pos ((EB : ℤ) - 2150)
    rw [e1, show (2 * K - 1 : ℝ) * 2 ^ (-1075 : ℤ) * ((Mb : ℝ) * 2 ^ ((EB : ℤ) - 1075)) =
      (2 * K - 1) * Mb * (2 ^ (-1075 : ℤ) * 2 ^ ((EB : ℤ) - 1075)) by ring, e2, ← mul_assoc]
    exact ⟨fun h => mul_right_cancel₀ hp.ne' h, fun h => by rw [h]⟩
  rw [key]
  constructor
  · intro h
    by_cases hz : EB ≤ EA + 1075
    · have e : (2 : ℝ) ^ ((EA : ℤ) + 1075 - EB) = ((2 ^ (EA + 1075 - EB) : ℕ) : ℝ) := by
        push_cast; rw [← zpow_natCast]; congr 1; omega
      rw [e] at h
      have hn : Ma * 2 ^ (EA + 1075 - EB) = (2 * K - 1) * Mb := by exact_mod_cast h
      refine ⟨hz, ?_, hn⟩
      -- `2^S` divides `Mb`
      have hodd : Nat.Coprime (2 ^ (EA + 1075 - EB)) (2 * K - 1) :=
        Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ⟨K - 1, by omega⟩)
      have hd : 2 ^ (EA + 1075 - EB) ∣ Mb :=
        hodd.dvd_of_dvd_mul_left ⟨Ma, by rw [← hn]; ring⟩
      have := Nat.le_of_dvd (by omega) hd
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (this.trans_lt hMb1)
    · exfalso
      have e : (2 : ℝ) ^ ((EA : ℤ) + 1075 - EB) * ((2 ^ (EB - EA - 1075) : ℕ) : ℝ) = 1 := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        rw [show ((EA : ℤ) + 1075 - EB) + ((EB - EA - 1075 : ℕ) : ℤ) = 0 by omega, zpow_zero]
      have h2 : (Ma : ℝ) = (2 * K - 1 : ℕ) * Mb * ((2 ^ (EB - EA - 1075) : ℕ) : ℝ) := by
        rw [← h, mul_assoc, e, mul_one]
      have hn : Ma = (2 * K - 1) * Mb * 2 ^ (EB - EA - 1075) := by exact_mod_cast h2
      have h3 : 2 ≤ 2 ^ (EB - EA - 1075) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (EB - EA - 1075) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : Mb ≤ (2 * K - 1) * Mb := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : (2 * K - 1) * Mb * 2 ≤ (2 * K - 1) * Mb * 2 ^ (EB - EA - 1075) :=
        Nat.mul_le_mul_left _ h3
      omega
  · rintro ⟨hz, -, hn⟩
    have e : (2 : ℝ) ^ ((EA : ℤ) + 1075 - EB) = ((2 ^ (EA + 1075 - EB) : ℕ) : ℝ) := by
      push_cast; rw [← zpow_natCast]; congr 1; omega
    rw [e]; exact_mod_cast hn

/-- A three-way comparison that answers "equal". -/
theorem cmp_eq (x y : ℝ) :
    ((if x < y then false else if y < x then false else true) = true) ↔ x = y := by
  by_cases h1 : x < y
  · simp only [h1, ite_true, Bool.false_eq_true, false_iff]; exact h1.ne
  · by_cases h2 : y < x
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, false_iff]; exact h2.ne'
    · simp only [h1, h2, ite_false, true_iff]; linarith only [not_lt.1 h1, not_lt.1 h2]

/-- **The two checks** hold exactly at `Ma·2^S = C·Mb`. -/
theorem tie_check {Ma Mb S C : ℕ} (hMa : Ma < 2 ^ 53) (hMb : Mb < 2 ^ 53) (hS : S < 53)
    (hC : C < 2 ^ 53) :
    ((BitVec.ofNat 64 Ma * BitVec.ofNat 64 (2 ^ S)) ^^^
        (BitVec.ofNat 64 C * BitVec.ofNat 64 Mb)).toNat < (1#64).toNat ∧
      (if cvt64F (BitVec.ofNat 64 C) * cvt64F (BitVec.ofNat 64 Mb) <
          cvt64F (BitVec.ofNat 64 Ma) * d64 ((S + 1023) * 2 ^ 52) then false
        else if cvt64F (BitVec.ofNat 64 Ma) * d64 ((S + 1023) * 2 ^ 52) <
          cvt64F (BitVec.ofNat 64 C) * cvt64F (BitVec.ofNat 64 Mb) then false
        else true) = true ↔
      Ma * 2 ^ S = C * Mb := by
  have hS2 : 2 ^ S < 2 ^ 53 := Nat.pow_lt_pow_right (by norm_num) hS
  obtain ⟨fc, vc⟩ := cvt_small' (a := BitVec.ofNat 64 C) (by rw [BitVec.toNat_ofNat]; omega)
  obtain ⟨fb, vb⟩ := cvt_small' (a := BitVec.ofNat 64 Mb) (by rw [BitVec.toNat_ofNat]; omega)
  obtain ⟨fa, va⟩ := cvt_small' (a := BitVec.ofNat 64 Ma) (by rw [BitVec.toNat_ofNat]; omega)
  obtain ⟨fp, vp⟩ := pow_word hS
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at vc vb va
  have hC' : (C : ℝ) < 2 ^ 53 := by exact_mod_cast hC
  have hMb' : (Mb : ℝ) < 2 ^ 53 := by exact_mod_cast hMb
  have hMa' : (Ma : ℝ) < 2 ^ 53 := by exact_mod_cast hMa
  have hS' : (2 : ℝ) ^ S < 2 ^ 53 := by exact_mod_cast hS2
  have hX : (C : ℝ) * Mb ≤ 2 ^ 106 := by
    have := mul_le_mul hC'.le hMb'.le (by positivity) (by positivity)
    linarith only [this]
  have hY : (Ma : ℝ) * 2 ^ S ≤ 2 ^ 106 := by
    have := mul_le_mul hMa'.le hS'.le (by positivity) (by positivity)
    linarith only [this]
  have fP := mul_fin fc fb (by
    rw [vc, vb, abs_of_nonneg (by positivity)]; exact hX.trans (by norm_num))
  have fR := mul_fin fa fp (by
    rw [va, vp, abs_of_nonneg (by positivity)]; exact hY.trans (by norm_num))
  have vP := mul_val fP
  rw [vc, vb] at vP
  have vR := mul_val fR
  rw [va, vp] at vR
  have gR : OnGrid ((Ma : ℝ) * 2 ^ S) := by
    have := onGrid_of_int Ma S (by rw [abs_lt]; constructor <;> omega) (by omega)
    rw [zpow_natCast] at this; exact_mod_cast this
  rw [roundAt_of_onGrid gR] at vR
  simp only [lt_iff fP fR, lt_iff fR fP, vP, vR]
  rw [cmp_eq, xor_lt_one]
  have hlo : (BitVec.ofNat 64 Ma * BitVec.ofNat 64 (2 ^ S) =
      BitVec.ofNat 64 C * BitVec.ofNat 64 Mb) ↔ Ma * 2 ^ S % 2 ^ 64 = C * Mb % 2 ^ 64 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (show Ma < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 2 ^ S < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show C < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show Mb < 2 ^ 64 by omega)] at this
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rwa [Nat.mod_eq_of_lt (show Ma < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 2 ^ S < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show C < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show Mb < 2 ^ 64 by omega)]
  rw [hlo]
  constructor
  · rintro ⟨h1, h2⟩
    have he := roundAt_err ((C : ℝ) * Mb)
    rw [h2, abs_of_nonneg (by positivity : (0 : ℝ) ≤ C * Mb)] at he
    have hu : u * ((C : ℝ) * Mb) ≤ 2 ^ 53 := by
      unfold u; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; linarith only [hX]
    have hη : η ≤ 1 := by
      unfold η; rw [show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075 by norm_num]; norm_num
    generalize u * ((C : ℝ) * Mb) = U at *
    generalize η = H at *
    have a1 : ((Ma * 2 ^ S : ℕ) : ℝ) < ((C * Mb : ℕ) : ℝ) + 2 ^ 64 := by
      push_cast; linarith only [(abs_le.1 he).2, hu, hη]
    have a2 : ((C * Mb : ℕ) : ℝ) < ((Ma * 2 ^ S : ℕ) : ℝ) + 2 ^ 64 := by
      push_cast; linarith only [(abs_le.1 he).1, hu, hη]
    have b1 : Ma * 2 ^ S < C * Mb + 2 ^ 64 := by exact_mod_cast a1
    have b2 : C * Mb < Ma * 2 ^ S + 2 ^ 64 := by exact_mod_cast a2
    generalize Ma * 2 ^ S = Y at h1 b1 b2 ⊢
    generalize C * Mb = X at h1 b1 b2 ⊢
    omega
  · intro h
    have h' : (Ma : ℝ) * 2 ^ S = C * Mb := by exact_mod_cast h
    rw [h]
    exact ⟨rfl, by rw [← h']; exact roundAt_of_onGrid gR⟩

/-- An `if` whose other arm is `false`. -/
theorem ite_false_eq {p : Prop} [Decidable p] {b : Bool} :
    ((if p then b else false) = true) ↔ p ∧ b = true := by
  by_cases h : p <;> simp [h]

/-- **The tie test** decides the subnormal tie. -/
theorem a2Tie_iff {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) {k : BitVec 64} (hk : k.toNat < 2 ^ 63) :
    a2Tie (bits64 a &&& mask63) (bits64 b &&& mask63) k = true ↔
      1 ≤ k.toNat ∧ k.toNat ≤ 2 ^ 52 ∧
        val a / val b = (2 * k.toNat - 1) * 2 ^ (-1075 : ℤ) := by
  obtain ⟨hb63, hb52, -⟩ := pos_word fb hb
  have da := abs_val_dec fa
  have db := abs_val_dec fb
  rw [abs_of_pos ha] at da
  rw [abs_of_pos (lt_of_lt_of_le (two_zpow_pos _) hb)] at db
  have wa := mask_toNat a
  have wb := mask_toNat b
  rw [Nat.mod_eq_of_lt hb63] at wb
  generalize bits64 a &&& mask63 = aw at *
  generalize bits64 b &&& mask63 = bw at *
  rw [← wa] at da
  rw [Nat.mod_eq_of_lt hb63, ← wb] at db
  have haw : aw.toNat < 2 ^ 63 := by omega
  have hbw : 2 ^ 52 ≤ bw.toNat ∧ bw.toNat < 2 ^ 63 := by omega
  have hMa : wM aw.toNat < 2 ^ 53 := wM_lt _ haw
  have hMb : 2 ^ 52 ≤ wM bw.toNat ∧ wM bw.toNat < 2 ^ 53 := by unfold wM wE; omega
  have hEA : wE aw.toNat < 2048 := by unfold wE; omega
  have hEB : wE bw.toNat < 2048 := by unfold wE; omega
  rw [da, db]
  unfold a2Tie
  dsimp only
  have hk1 : (k - 1#64).toNat < (0x10000000000000#64).toNat ↔ 1 ≤ k.toNat ∧ k.toNat ≤ 2 ^ 52 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs0 : (wExp aw + 1075#64 - wExp bw).toNat =
      (2 ^ 64 - wE bw.toNat + (wE aw.toNat + 1075)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, wExp_toNat, wExp_toNat]
    simp only [BitVec.toNat_ofNat]; omega
  have hsv : (wExp aw + 1075#64 - wExp bw).toNat < (53#64).toNat ↔
      wE bw.toNat ≤ wE aw.toNat + 1075 ∧ wE aw.toNat + 1075 - wE bw.toNat < 53 := by
    rw [hs0]; simp only [BitVec.toNat_ofNat]; omega
  by_cases g1 : 1 ≤ k.toNat ∧ k.toNat ≤ 2 ^ 52
  swap
  · rw [ite_eq_right (mt hk1.1 g1)]
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => g1 ⟨h.1, h.2.1⟩
  rw [ite_eq_left (hk1.2 g1), tie_arith hMa hMb.1 hMb.2 g1.1]
  simp only [g1, true_and]
  by_cases g2 : wE bw.toNat ≤ wE aw.toNat + 1075 ∧ wE aw.toNat + 1075 - wE bw.toNat < 53
  swap
  · rw [ite_eq_right (mt hsv.1 g2)]
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => g2 ⟨h.1, h.2.1⟩
  rw [ite_eq_left (hsv.2 g2)]
  have hsn : (wExp aw + 1075#64 - wExp bw).toNat = wE aw.toNat + 1075 - wE bw.toNat := by
    rw [hs0]; omega
  have e1 : wMan aw = BitVec.ofNat 64 (wM aw.toNat) := BitVec.eq_of_toNat_eq (by
    rw [wMan_toNat haw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e2 : wMan bw = BitVec.ofNat 64 (wM bw.toNat) := BitVec.eq_of_toNat_eq (by
    rw [wMan_toNat hbw.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e3 : tPow2.getD (((wExp aw + 1075#64 - wExp bw).setWidth 32).toNat % tPow2.length) 0 =
      BitVec.ofNat 64 (2 ^ (wE aw.toNat + 1075 - wE bw.toNat)) := by
    rw [BitVec.toNat_setWidth, hsn, show tPow2.length = 64 by simp [tPow2],
      Nat.mod_eq_of_lt (show wE aw.toNat + 1075 - wE bw.toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show wE aw.toNat + 1075 - wE bw.toNat < 64 by omega)]
    exact tPow2_get (by omega)
  have e4 : (k <<< 1) - 1#64 = BitVec.ofNat 64 (2 * k.toNat - 1) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
  have e5 : ((wExp aw + 1075#64 - wExp bw + 1023#64) <<< 52).toNat =
      (wE aw.toNat + 1075 - wE bw.toNat + 1023) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, hsn]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [e1, e2, e3, e4, e5, ite_false_eq, tie_check hMa hMb.2 g2.2 (by omega)]
  simp only [g2, true_and]

/-! ## The branch -/

/-- **The tiny branch is correctly rounded.** -/
theorem a2TinyCR_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) (h54 : val a / val b ≤ 1 / 2 ^ 54) :
    Fin64 (a2TinyCR a b) ∧
      val (a2TinyCR a b) = Model.roundAt fmt (Real.arctan (val a / val b)) := by
  have hb0 : 0 < val b := lt_of_lt_of_le (two_zpow_pos _) hb
  have hQ0 : 0 < val a / val b := div_pos ha hb0
  have fq : Fin64 (a / b) := div_fin fa fb hb0.ne'
    (by rw [abs_of_pos hQ0]; exact h54.trans (by norm_num))
  have vq := div_val fb fq
  have hq0 : 0 ≤ val (a / b) := by rw [vq]; exact Model.roundAt_nonneg fmt hQ0.le
  have dq := abs_val_dec fq
  rw [abs_of_nonneg hq0] at dq
  have wq := mask_toNat (a / b)
  have hK63 : (bits64 (a / b) &&& mask63).toNat < 2 ^ 63 := by rw [wq]; omega
  have hT := a2Tie_iff fa fb ha hb hK63
  unfold a2TinyCR
  dsimp only
  generalize bits64 (a / b) &&& mask63 = k at hT hK63 wq ⊢
  rw [← wq] at dq
  split_ifs with ht
  · obtain ⟨hk1, hk2, hQ⟩ := hT.1 ht
    have hw : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [hw]
    obtain ⟨f1, v1⟩ := val_sub_word (n := k.toNat - 1) (by omega)
    refine ⟨f1, ?_⟩
    rw [v1, tiny_tie hk1 hk2 hQ]
  · refine ⟨fq, ?_⟩
    rw [vq]
    rcases tiny_cases (onGrid_val fa) (onGrid_val fb) ha hb0 h54 with h | ⟨k', hk1, hk2, hR, hQ⟩
    · exact h.symm
    · exfalso
      apply ht
      rw [vq, hR] at dq
      have hK : k.toNat = k' := by
        by_cases hK2 : k.toNat < 2 ^ 53
        · have e1 : wE k.toNat = 1 := by unfold wE; omega
          have e2 : wM k.toNat = k.toNat := by unfold wM; rw [e1]; omega
          rw [e1, e2, show ((1 : ℕ) : ℤ) - 1075 = -1074 by norm_num] at dq
          have := mul_right_cancel₀ (two_zpow_pos (-1074)).ne' dq
          exact_mod_cast this.symm
        · have e1 : 2 ≤ wE k.toNat := by unfold wE; omega
          have e2 : 2 ^ 52 ≤ wM k.toNat := by unfold wM wE; omega
          have p1 : (2 : ℝ) ^ (-1073 : ℤ) ≤ 2 ^ ((wE k.toNat : ℤ) - 1075) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have p2 : (2 : ℝ) ^ 52 ≤ wM k.toNat := by exact_mod_cast e2
          have p3 : (k' : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hk2
          have q1 := mul_le_mul p2 p1 (two_zpow_pos _).le (by positivity)
          have q2 := mul_le_mul_of_nonneg_right p3 (two_zpow_pos (-1074)).le
          have e3 : (2 : ℝ) ^ (-1073 : ℤ) = 2 * 2 ^ (-1074 : ℤ) := by
            rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ two_ne_zero]; norm_num
          have hp := two_zpow_pos (-1074)
          rw [e3] at q1
          generalize (2 : ℝ) ^ (-1074 : ℤ) = t at *
          generalize (2 : ℝ) ^ ((wE k.toNat : ℤ) - 1075) = t' at *
          nlinarith [hp]
      exact hT.2 ⟨hK ▸ hk1, hK ▸ hk2, hK ▸ hQ⟩

end Mathri.Atan2
