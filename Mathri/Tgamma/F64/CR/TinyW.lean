/-
`Mathri.Tgamma.tgTiny` on the word of a binary64 `0 < |x| < 2^-106` (`tgTinyW`): the mantissa
normalised to `Mn ∈ [2^52, 2^53)` (a subnormal through `|x|·2^52`), and, unless it is `2^52`, the
quotient `⌊2^106/Mn⌋` from `y = RN(2^52/Mn) = k·2^-53`, corrected by the sign of
`2^105 - k·Mn`, its low word. Cheap: one division, no table.
-/
module

public import Mathri.Tgamma.F64.CR.Core
import Mathri.Tgamma.F64.CR.Tiny
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Pow.F64.Core

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma (wME wE wM)
open Mathri.IR.Lin (ow ow_toNat)

set_option exponentiation.threshold 2500
set_option maxRecDepth 20000

/-- `2^52`. -/
def tg2p52 : Binary64 := ExecFloat.Binary.ofNatBits 0x4330000000000000

/-- The normalised word of `|x|`: `|x|`'s own, or that of `|x|·2^52` for a subnormal. -/
def tinyU (x : Binary64) : BitVec 64 :=
  let a := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if a >>> 52 = 0#64 then
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x * tg2p52))
  else a

/-- `j`: the binade of `1/|x|` as a biased exponent of the grid. -/
def tinyJ (x : Binary64) : BitVec 64 :=
  let a := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  (if a >>> 52 = 0#64 then 2096#64 else 2044#64) - (tinyU x >>> 52)

/-- The quotient `⌊2^106/(f + 2^52)⌋`, `0 < f < 2^52`. -/
def tinyQ (f : BitVec 64) : BitVec 64 :=
  let m : Binary64 := ExecFloat.Binary.ofNatBits (f ||| 0x3ff0000000000000#64).toNat
  let k := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tgOne / m)) - 0x3fd0000000000000#64
  (k + k) - ((0#64 - k * (f ||| 0x0010000000000000#64)) >>> 63)

/-- **The cell of a tiny `|Γ(x)|`.** -/
def tgTinyW (x : Binary64) : BitVec 64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let j := tinyJ x
  let f := tinyU x &&& 0x000fffffffffffff#64
  if f = 0#64 then
    if (2045#64).ult j then 0xffe0000000000000#64
    else ((j + 2#64) <<< 53) - ((w >>> 63) ^^^ 1#64)
  else if (2045#64).ult j then 0xffe0000000000000#64
  else (j <<< 53) + tinyQ f

/-- `y = RN(2^52/Mn)` is a nearest multiple of `2^-53`. -/
private theorem quot_word {f : ℕ} (hf0 : 0 < f) (hf : f < 2 ^ 52) :
    ∃ k : ℕ, 2 ^ 52 ≤ k ∧ k ≤ 2 ^ 53 ∧
      ExecFloat.Binary.toNatBits (tgOne / (ExecFloat.Binary.ofNatBits
        (0x3ff0000000000000 + f) : Binary64)) = 0x3fd0000000000000 + k ∧
      |(k : ℝ) - 2 ^ 105 / ((2 ^ 52 + f : ℕ) : ℝ)| ≤ 1 / 2 := by
  set m : Binary64 := ExecFloat.Binary.ofNatBits (0x3ff0000000000000 + f) with hm
  have mfin : Fin64 m := fin_of_word (by omega)
  have mbits : ExecFloat.Binary.toNatBits m = 0x3ff0000000000000 + f := bits_lt64 _ (by omega)
  have mval : val m = ((2 ^ 52 + f : ℕ) : ℝ) / 2 ^ 52 := by
    rw [val_eq_wordVal mfin (by rw [mbits]; omega), mbits]
    unfold wordVal wordAbs
    rw [ite_eq_right (by omega), show (0x3ff0000000000000 + f) % 2 ^ 52 = f by omega,
      show (0x3ff0000000000000 + f) / 2 ^ 52 = 1023 by omega]
    rw [show (((1023 : ℕ) : ℤ) - 1075) = -52 by norm_num]
    norm_num
    ring
  set Mn : ℝ := ((2 ^ 52 + f : ℕ) : ℝ) with hMn
  have M1 : (2 : ℝ) ^ 52 < Mn := by
    rw [hMn]; exact_mod_cast (show 2 ^ 52 < 2 ^ 52 + f by omega)
  have M2 : Mn ≤ 2 ^ 53 - 1 := by
    have : ((2 ^ 52 + f : ℕ) : ℝ) + 1 ≤ 2 ^ 53 := by
      exact_mod_cast (show 2 ^ 52 + f + 1 ≤ 2 ^ 53 by omega)
    rw [hMn]; linarith only [this]
  have M0 : (0 : ℝ) < Mn := lt_trans (by positivity) M1
  set v : ℝ := 2 ^ 52 / Mn with hv
  have v1 : v < 1 := by rw [hv, div_lt_one M0]; exact M1
  have v2 : 1 / 2 ≤ v := by
    rw [hv, le_div_iff₀ M0]
    have : (1 : ℝ) / 2 * 2 ^ 53 = 2 ^ 52 := by norm_num
    linarith only [this, M2]
  have one := tgOne_spec
  have mne : val m ≠ 0 := by rw [mval]; positivity
  have eq : val tgOne / val m = v := by rw [one.2, mval, hv, one_div_div]
  have vg : Model.roundAt fmt v ≤ 1 := by
    have h := Model.roundAt_mono fmt v1.le
    have g : OnGrid (1 : ℝ) := by
      have := onGrid_int 1 (by norm_num)
      simpa using this
    rwa [roundAt_of_onGrid g] at h
  have vl : 1 / 2 ≤ Model.roundAt fmt v := by
    have h := Model.roundAt_mono fmt v2
    have g : OnGrid (1 / 2 : ℝ) := by
      have := onGrid_of_int_le 1 (-1) (by norm_num) (by norm_num)
      norm_num at this ⊢
      exact this
    rwa [roundAt_of_onGrid g] at h
  have dfin : Fin64 (tgOne / m) := div_fin one.1 mfin mne (by
    rw [eq, abs_of_pos (lt_of_lt_of_le (by norm_num) v2)]
    exact v1.le.trans (by norm_num))
  set y := tgOne / m with hy
  have yv : val y = Model.roundAt fmt v := by rw [hy, div_val mfin dfin, eq]
  have ylo : 1 / 2 ≤ val y := yv ▸ vl
  have yhi : val y ≤ 1 := yv ▸ vg
  -- `y` is a multiple of `2^-53`
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val dfin) (-1) (by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) ylo),
      show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
    exact ylo)
  rw [show ((-1 : ℤ) - 52) = -53 by norm_num,
    show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
  have nr : (n : ℝ) = val y * 2 ^ 53 := by rw [hn]; field_simp
  have n1 : (2 ^ 52 : ℤ) ≤ n := by
    have : ((2 ^ 52 : ℤ) : ℝ) ≤ n := by
      rw [nr]
      have e : (1 : ℝ) / 2 * 2 ^ 53 = ((2 ^ 52 : ℤ) : ℝ) := by norm_num
      rw [← e]
      exact mul_le_mul_of_nonneg_right ylo (by positivity)
    exact_mod_cast this
  have n2 : n ≤ (2 ^ 53 : ℤ) := by
    have : (n : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by
      rw [nr]
      have e : (1 : ℝ) * 2 ^ 53 = ((2 ^ 53 : ℤ) : ℝ) := by norm_num
      rw [← e]
      exact mul_le_mul_of_nonneg_right yhi (by positivity)
    exact_mod_cast this
  set k := n.toNat with hk
  have kn : (k : ℤ) = n := Int.toNat_of_nonneg (le_trans (by norm_num) n1)
  have k1 : 2 ^ 52 ≤ k := by omega
  have k2 : k ≤ 2 ^ 53 := by omega
  have yk : val y = (k : ℝ) / 2 ^ 53 := by
    have : (k : ℝ) = n := by exact_mod_cast kn
    rw [this, hn]; ring
  have kne : k ≠ 2 ^ 53 := by
    intro e
    have y1 : val y = 1 := by rw [yk, e]; norm_num
    have g : OnGrid (1 - 1 / 2 ^ 53 : ℝ) := by
      have := onGrid_of_int_le (2 ^ 53 - 1) (-53) (by norm_num) (by norm_num)
      norm_num at this ⊢
      exact this
    have vle : v ≤ 1 - 1 / 2 ^ 53 := by
      rw [hv, div_le_iff₀ M0]
      have e1 : (1 - 1 / 2 ^ 53 : ℝ) * (2 ^ 52 + 1) ≤ (1 - 1 / 2 ^ 53) * Mn := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have : ((2 ^ 52 + 1 : ℕ) : ℝ) ≤ Mn := by
          rw [hMn]; exact_mod_cast (show 2 ^ 52 + 1 ≤ 2 ^ 52 + f by omega)
        rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
      have e2 : (2 : ℝ) ^ 52 ≤ (1 - 1 / 2 ^ 53) * (2 ^ 52 + 1) := by norm_num
      linarith only [e1, e2]
    have h := Model.roundAt_mono fmt vle
    rw [roundAt_of_onGrid g, ← yv, y1] at h
    have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [h, this]
  refine ⟨k, k1, k2, ?_, ?_⟩
  · have klt : k < 2 ^ 53 := lt_of_le_of_ne k2 kne
    have twd : Fin64 (ExecFloat.Binary.ofNatBits (0x3fd0000000000000 + k) : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (0x3fd0000000000000 + k) : Binary64) = val y := by
      have f' : Fin64 (ExecFloat.Binary.ofNatBits (0x3fd0000000000000 + k) : Binary64) :=
        fin_of_word (by omega)
      have b := bits_lt64 (0x3fd0000000000000 + k) (by omega)
      refine ⟨f', ?_⟩
      rw [val_eq_wordVal f' (by rw [b]; omega), b, yk]
      unfold wordVal wordAbs
      rw [ite_eq_right (by omega),
        show (0x3fd0000000000000 + k) % 2 ^ 52 = k - 2 ^ 52 by omega,
        show (0x3fd0000000000000 + k) / 2 ^ 52 = 1022 by omega,
        show 2 ^ 52 + (k - 2 ^ 52) = k by omega]
      rw [show (((1022 : ℕ) : ℤ) - 1075) = -53 by norm_num]
      norm_num
      ring
    have ys : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
      by_contra c
      have := (val_word_sign _ dfin).2.1 (not_lt.1 c)
      linarith only [this, ylo]
    have b := bits_lt64 (0x3fd0000000000000 + k) (by omega)
    have e := twd.2
    rw [val_eq_wordVal twd.1 (by rw [b]; omega), val_eq_wordVal dfin ys, b] at e
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits y) (0x3fd0000000000000 + k) with c | c | c
    · exact absurd e (wordVal_lt c).ne'
    · exact c
    · exact absurd e (wordVal_lt c).ne
  · have near : |val y - v| ≤ 1 / 2 ^ 54 := by
      have gk : ∀ z : ℤ, |z| ≤ 2 ^ 53 + 1 → |z| ≤ 2 ^ 53 → OnGrid ((z : ℝ) / 2 ^ 53) := by
        intro z _ hz
        have := onGrid_of_int_le z (-53) hz (by norm_num)
        rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, mul_one_div] at this
      have klt : k < 2 ^ 53 := lt_of_le_of_ne k2 kne
      have zc : ∀ z : ℤ, 0 ≤ z → z ≤ 2 ^ 53 → OnGrid ((z : ℝ) / 2 ^ 53) := fun z a b =>
        gk z (by rw [abs_of_nonneg a]; omega) (by rw [abs_of_nonneg a]; exact b)
      have up := round_nearest (zc ((k : ℤ) + 1) (by omega) (by omega)) v
      have dn := round_nearest (zc ((k : ℤ) - 1) (by omega) (by omega)) v
      push_cast at up dn
      have eu : ((k : ℝ) + 1) / 2 ^ 53 = val y + 1 / 2 ^ 53 := by rw [yk]; ring
      have ed : ((k : ℝ) - 1) / 2 ^ 53 = val y - 1 / 2 ^ 53 := by rw [yk]; ring
      rw [eu, ← yv] at up
      rw [ed, ← yv] at dn
      have p : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
      have h54 : (1 : ℝ) / 2 ^ 54 = 1 / 2 ^ 53 / 2 := by norm_num
      rw [h54, abs_le]
      constructor
      · by_contra c
        push Not at c
        rw [abs_of_neg (by linarith only [c, p])] at up
        rcases abs_cases (val y + 1 / 2 ^ 53 - v) with h | h <;> linarith only [up, h.1, h.2, c, p]
      · by_contra c
        push Not at c
        rw [abs_of_pos (by linarith only [c, p] : 0 < val y - v)] at dn
        rcases abs_cases (val y - 1 / 2 ^ 53 - v) with h | h <;> linarith only [dn, h.1, h.2, c, p]
    have e : (k : ℝ) - 2 ^ 105 / Mn = (val y - v) * 2 ^ 53 := by
      rw [yk, hv]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
    have : (1 : ℝ) / 2 = 1 / 2 ^ 54 * 2 ^ 53 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right near (by positivity)

private theorem near_int {k Mn T : ℕ} (M0 : 0 < Mn) (hk : |(k : ℝ) - T / Mn| ≤ 1 / 2) :
    2 * |(T : ℤ) - k * Mn| ≤ Mn := by
  have Mr : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast M0
  have e : (T : ℝ) - k * Mn = -((k - T / Mn) * Mn) := by field_simp; ring
  have h : |(T : ℝ) - k * Mn| ≤ 1 / 2 * Mn := by
    rw [e, abs_neg, abs_mul, abs_of_pos Mr]
    exact mul_le_mul_of_nonneg_right hk Mr.le
  have h' : 2 * |(T : ℝ) - k * Mn| ≤ Mn :=
    (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)
  exact_mod_cast h'

/-- **The quotient.** -/
theorem tinyQ_toNat {f : ℕ} (hf0 : 0 < f) (hf : f < 2 ^ 52)
    (hodd : ∀ i : ℕ, 2 ^ 52 + f ∣ 2 ^ i → False) :
    (tinyQ (ow f)).toNat = 2 ^ 106 / (2 ^ 52 + f) ∧ 2 ^ 106 / (2 ^ 52 + f) < 2 ^ 54 := by
  obtain ⟨k, k1, k2, hbits, hk⟩ := quot_word hf0 hf
  set Mn := 2 ^ 52 + f with hMn
  have M0 : 0 < Mn := by omega
  have eo : (ow f ||| 0x3ff0000000000000#64).toNat = 0x3ff0000000000000 + f := by
    rw [BitVec.toNat_or, ow_toNat (by omega),
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl, Nat.or_comm,
      Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hf]
  have eM : ow f ||| 0x0010000000000000#64 = ow Mn := by
    apply BitVec.eq_of_toNat_eq
    have h := Nat.two_pow_add_eq_or_of_lt hf 1
    rw [Nat.mul_one] at h
    rw [BitVec.toNat_or, ow_toNat (show f < 2 ^ 64 by omega),
      ow_toNat (show Mn < 2 ^ 64 by omega), Nat.or_comm]
    exact h.symm
  have Mr : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast M0
  -- the sign of `d = 2^105 - k·Mn`
  have hd2 : 2 * |(2 : ℤ) ^ 105 - k * Mn| ≤ Mn := by
    have h := near_int (k := k) (Mn := Mn) (T := 2 ^ 105) M0 (by
      rwa [Nat.cast_pow, Nat.cast_ofNat])
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hd : |(2 : ℤ) ^ 105 - k * Mn| ≤ 2 ^ 52 := by omega
  have d0 : (2 : ℤ) ^ 105 - k * Mn ≠ 0 := by
    intro h
    have : k * Mn = 2 ^ 105 := by
      have : (k : ℤ) * Mn = 2 ^ 105 := by omega
      exact_mod_cast this
    exact hodd 105 ⟨k, by rw [← this, Nat.mul_comm]⟩
  have klt : k < 2 ^ 64 := by omega
  have ek : BitVec.ofNat 64 (0x3fd0000000000000 + k) - 0x3fd0000000000000#64 = ow k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, ow_toNat klt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hs : (0#64 - ow k * ow Mn) >>> 63 =
      ow (if (2 : ℤ) ^ 105 - k * Mn < 0 then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have p : (ow k * ow Mn).toNat = (k * Mn) % 2 ^ 64 := by
      rw [BitVec.toNat_mul, ow_toNat klt, ow_toNat (by omega)]
    have il : (if (2 : ℤ) ^ 105 - k * Mn < 0 then 1 else 0) < 2 ^ 64 := by split_ifs <;> omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, p, ow_toNat il, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have a := abs_le.1 hd
    set P := k * Mn with hP
    have c : ((2 : ℤ) ^ 105 - k * Mn) = 2 ^ 105 - (P : ℤ) := by rw [hP]; push_cast; ring
    rw [c] at a d0 ⊢
    split_ifs <;> omega
  have q : (tinyQ (ow f)).toNat = 2 * k - (if (2 : ℤ) ^ 105 - k * Mn < 0 then 1 else 0) := by
    unfold tinyQ
    dsimp only
    rw [eo, hbits, eM, ek, hs, BitVec.toNat_sub, BitVec.toNat_add, ow_toNat klt,
      ow_toNat (by split_ifs <;> omega)]
    split_ifs <;> omega
  have half : 2 * ((2 : ℤ) ^ 105 - k * Mn) ≠ Mn := by
    intro h
    have c : ((2 * k + 1) * Mn : ℕ) = 2 ^ 106 := by
      have : (((2 * k + 1) * Mn : ℕ) : ℤ) = 2 ^ 106 := by
        push_cast
        rw [add_mul, one_mul, mul_assoc]
        omega
      exact_mod_cast this
    exact hodd 106 ⟨2 * k + 1, by rw [← c, Nat.mul_comm]⟩
  have a1 : -(Mn : ℤ) ≤ 2 * ((2 : ℤ) ^ 105 - k * Mn) := by
    have := neg_abs_le ((2 : ℤ) ^ 105 - k * Mn)
    omega
  have a2 : 2 * ((2 : ℤ) ^ 105 - k * Mn) < Mn := by
    have := le_abs_self ((2 : ℤ) ^ 105 - k * Mn)
    omega
  have c : ((2 : ℤ) ^ 105 - k * Mn) = 2 ^ 105 - ((k * Mn : ℕ) : ℤ) := by push_cast; ring
  have div : 2 ^ 106 / Mn = 2 * k - (if (2 : ℤ) ^ 105 - k * Mn < 0 then 1 else 0) := by
    rw [c] at a1 a2 d0 ⊢
    have e2 : 2 * k * Mn = 2 * (k * Mn) := Nat.mul_assoc _ _ _
    apply Nat.div_eq_of_lt_le
    · split_ifs with h
      · have : (2 * k - 1) * Mn + Mn = 2 * (k * Mn) := by
          rw [← Nat.succ_mul, show (2 * k - 1).succ = 2 * k by omega, e2]
        omega
      · rw [Nat.sub_zero, e2]
        omega
    · split_ifs with h
      · rw [show 2 * k - 1 + 1 = 2 * k by omega, e2]
        omega
      · rw [Nat.sub_zero, Nat.succ_mul, e2]
        omega
  refine ⟨by rw [q, div], ?_⟩
  rw [Nat.div_lt_iff_lt_mul M0]
  have : 2 ^ 54 * (2 ^ 52 + 1) ≤ 2 ^ 54 * Mn := Nat.mul_le_mul_left _ (by omega)
  have c : 2 ^ 106 < 2 ^ 54 * (2 ^ 52 + 1) := by norm_num
  omega

/-- The normalised word: `u = (b - 1)·2^52 + M·2^(52 - p)`, and `j = 2044 + 1023 - b - …`. -/
private theorem tiny_norm {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0)
    (hx : |val x| < 2 ^ (-106 : ℤ)) :
    ∃ (M : ℕ) (e : ℤ) (j f : ℕ), 0 < M ∧ M < 2 ^ 53 ∧ |val x| = M * 2 ^ e ∧
      tinyJ x = ow j ∧ j < 2100 ∧ tinyU x &&& 0x000fffffffffffff#64 = ow f ∧ f < 2 ^ 52 ∧
      (j : ℤ) = 1021 - (e + Nat.log2 M) ∧ M * 2 ^ (52 - Nat.log2 M) = 2 ^ 52 + f ∧
      Nat.log2 M ≤ 52 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  set a := w % 2 ^ 63 with ha
  have afin : a < 2047 * 2 ^ 52 := sp64_fin_lt fx
  have av : |val x| = wordVal a := by
    rw [← val_abs fx, val_eq_wordVal (abs_fin fx) (by rw [toNatBits_abs64]; omega),
      toNatBits_abs64]
  have a0 : 0 < a := by
    by_contra c
    have : a = 0 := by omega
    rw [this] at av
    exact h0 (abs_eq_zero.1 (by rw [av]; unfold wordVal; simp))
  have ea : (BitVec.ofNat 64 w &&& 0x7fffffffffffffff#64) = ow a := by
    apply BitVec.eq_of_toNat_eq
    rw [word64_abs_toNat x, ow_toNat (by omega)]
  have esh : (ow a >>> 52) = ow (a / 2 ^ 52) := by
    rw [Mathri.IR.Lin.ow_shr (by omega)]
  have ez : (ow (a / 2 ^ 52) = 0#64) ↔ a / 2 ^ 52 = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [ow_toNat (by omega)] at this
    · intro h; rw [h]
  have efr : ∀ T Mn : ℕ, T * 2 ^ 52 + Mn < 2 ^ 64 → 2 ^ 52 ≤ Mn → Mn < 2 ^ 53 →
      ow (T * 2 ^ 52 + Mn) &&& 0x000fffffffffffff#64 = ow (Mn - 2 ^ 52) := by
    intro T Mn h h1 h2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ow_toNat h, ow_toNat (by omega),
      BitVec.toNat_ofNat, show (4503599627370495 : ℕ) = 2 ^ 52 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  by_cases hs : a / 2 ^ 52 = 0
  · -- subnormal
    have asub : a < 2 ^ 52 := by omega
    set p := Nat.log2 a with hp
    have p52 : p < 52 := (Nat.log2_lt (by omega)).2 asub
    have pl : 2 ^ p ≤ a := Nat.log2_self_le (by omega)
    have pu : a < 2 ^ (p + 1) := Nat.lt_log2_self
    set Mn := a * 2 ^ (52 - p) with hMn
    have m1 : 2 ^ 52 ≤ Mn := by
      have : 2 ^ p * 2 ^ (52 - p) ≤ Mn := Nat.mul_le_mul_right _ pl
      rwa [← pow_add, show p + (52 - p) = 52 by omega] at this
    have m2 : Mn < 2 ^ 53 := by
      have : Mn < 2 ^ (p + 1) * 2 ^ (52 - p) := Nat.mul_lt_mul_of_pos_right pu (by positivity)
      rwa [← pow_add, show p + 1 + (52 - p) = 53 by omega] at this
    have av' : |val x| = (a : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [av]; unfold wordVal; rw [ite_eq_left asub]
    set t := p * 2 ^ 52 + Mn with ht
    have pt : p * 2 ^ 52 ≤ 51 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    have tlt : t < 53 * 2 ^ 52 := by omega
    have tf : Fin64 (ExecFloat.Binary.ofNatBits t : Binary64) := fin_of_word (by omega)
    have tb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits t : Binary64) = t :=
      bits_lt64 t (by omega)
    have tv : val (ExecFloat.Binary.ofNatBits t : Binary64) = (a : ℝ) * 2 ^ (-1022 : ℤ) := by
      rw [val_eq_wordVal tf (by rw [tb]; omega), tb]
      unfold wordVal wordAbs
      rw [ite_eq_right (by omega), show t % 2 ^ 52 = Mn - 2 ^ 52 by omega,
        show t / 2 ^ 52 = p + 1 by omega, show 2 ^ 52 + (Mn - 2 ^ 52) = Mn by omega, hMn,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      omega
    obtain ⟨ft, vt⟩ : Fin64 tg2p52 ∧ val tg2p52 = (4503599627370496 : ℚ) :=
      of_decodes (by decide +kernel)
    push_cast at vt
    have prod : val (ExecFloat.Binary.abs x) * val tg2p52 =
        val (ExecFloat.Binary.ofNatBits t : Binary64) := by
      rw [val_abs fx, av', vt, tv, show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num,
        mul_assoc, ← zpow_add₀ two_ne_zero]
      norm_num
    have g := onGrid_val tf
    have mf : Fin64 (ExecFloat.Binary.abs x * tg2p52) := mul_fin (abs_fin fx) ft (by
      rw [prod, tv, abs_of_nonneg (by positivity)]
      have : (a : ℝ) ≤ 2 ^ 52 := by exact_mod_cast asub.le
      have h2 := mul_le_mul_of_nonneg_right this
        (show (0 : ℝ) ≤ 2 ^ (-1022 : ℤ) by positivity)
      exact h2.trans (by norm_num))
    have mv : val (ExecFloat.Binary.abs x * tg2p52) =
        val (ExecFloat.Binary.ofNatBits t : Binary64) := by
      rw [mul_val mf, prod, roundAt_of_onGrid g]
    have tpos : 0 < val (ExecFloat.Binary.ofNatBits t : Binary64) := by
      rw [tv]
      have : (0 : ℝ) < a := by exact_mod_cast a0
      positivity
    have ms : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x * tg2p52) < 2 ^ 63 := by
      by_contra c
      have := (val_word_sign _ mf).2.1 (not_lt.1 c)
      rw [mv] at this
      linarith only [this, tpos]
    have mb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x * tg2p52) = t := by
      have h := mv
      rw [val_eq_wordVal mf ms, val_eq_wordVal tf (by rw [tb]; omega), tb] at h
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x * tg2p52)) t with
        c | c | c
      · exact absurd h (wordVal_lt c).ne
      · exact c
      · exact absurd h (wordVal_lt c).ne'
    have eU : tinyU x = ow t := by
      unfold tinyU
      simp only [← hw, ea, esh]
      rw [ite_eq_left (ez.2 hs), mb]
    have eJ : tinyJ x = ow (2095 - p) := by
      unfold tinyJ
      simp only [← hw, ea, esh]
      rw [ite_eq_left (ez.2 hs), eU, Mathri.IR.Lin.ow_shr (by omega),
        show t / 2 ^ 52 = p + 1 by omega, show (2096#64) = ow 2096 from rfl,
        Mathri.IR.Lin.ow_sub (by omega) (by omega), show 2096 - (p + 1) = 2095 - p by omega]
    refine ⟨a, -1074, 2095 - p, Mn - 2 ^ 52, a0, by omega, av', eJ, by omega, ?_, by omega,
      by omega, ?_, by omega⟩
    · rw [eU]; exact efr p Mn (by omega) m1 m2
    · rw [← hp, ← hMn]; omega
  · set be := a / 2 ^ 52 with hbe
    have be1 : 1 ≤ be := Nat.pos_of_ne_zero hs
    set M := 2 ^ 52 + a % 2 ^ 52 with hM
    have lg : Nat.log2 M = 52 := by
      rw [Nat.log2_eq_iff (by omega)]; omega
    have av' : |val x| = (M : ℝ) * 2 ^ ((be : ℤ) - 1075) := by
      rw [av]; unfold wordVal wordAbs; rw [ite_eq_right (by omega), ← hbe]
    have be917 : be < 917 := by
      by_contra c
      have m52 : (2 : ℝ) ^ 52 ≤ (M : ℝ) := by
        exact_mod_cast (show 2 ^ 52 ≤ M by omega)
      have h1 : (2 : ℝ) ^ (-158 : ℤ) ≤ 2 ^ ((be : ℤ) - 1075) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x| := by
        rw [av']
        have : (2 : ℝ) ^ 52 * 2 ^ (-158 : ℤ) = 2 ^ (-106 : ℤ) := by norm_num
        rw [← this]
        exact mul_le_mul m52 h1 (by positivity) (by positivity)
      exact absurd hx (not_lt.2 h2)
    have eU : tinyU x = ow a := by
      unfold tinyU
      simp only [← hw, ea, esh]
      rw [ite_eq_right (fun h => hs (ez.1 h))]
    have eJ : tinyJ x = ow (2044 - be) := by
      unfold tinyJ
      simp only [← hw, ea, esh]
      rw [ite_eq_right (fun h => hs (ez.1 h)), eU, esh,
        show (2044#64) = ow 2044 from rfl, Mathri.IR.Lin.ow_sub (by omega) (by omega)]
    have split : a = (be - 1) * 2 ^ 52 + M := by omega
    refine ⟨M, (be : ℤ) - 1075, 2044 - be, a % 2 ^ 52, by omega, by omega, av', eJ, by omega,
      ?_, Nat.mod_lt _ (by positivity), ?_, ?_, lg.le⟩
    · rw [eU]
      have := efr (be - 1) M (by omega) (by omega) (by omega)
      rw [← split] at this
      rw [this, show M - 2 ^ 52 = a % 2 ^ 52 by omega]
    · rw [lg]; omega
    · rw [lg, Nat.sub_self, pow_zero, Nat.mul_one]

/-- **The tiny branch**: the cell of `|Γ(x)|`, `0 < |x| < 2^-106`. -/
theorem tgTinyW_ok {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0)
    (hx : |val x| < 2 ^ (-106 : ℤ)) :
    ∃ n : ℕ, tgTinyW x = ow n ∧ CellOK64 |Real.Gamma (val x)| n := by
  obtain ⟨M, e, j, f, M0, M53, av, eJ, jlt, ef, f52, hj, hMn, lg⟩ := tiny_norm fx h0 hx
  set w := ExecFloat.Binary.toNatBits x with hw
  set neg := decide (2 ^ 63 ≤ w) with hneg
  have wlt : w < 2 ^ 64 := toNatBits_lt64 x
  have hxv : val x = (if neg = true then -1 else 1) * (M : ℝ) * 2 ^ e := by
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
    rw [mul_assoc, ← av, hneg]
    by_cases h : 2 ^ 63 ≤ w
    · rw [ite_eq_left (by simpa using h), abs_of_nonpos (s2 h)]; ring
    · rw [ite_eq_right (by simpa using h), abs_of_nonneg (s1 (by rw [← hw]; omega)), one_mul]
  have spec := tgTiny_spec (neg := neg) M0 M53 (e := e) (by rw [← av]; exact hx)
  dsimp only at spec
  rw [← hxv] at spec
  refine ⟨tgTiny neg M e, ?_, spec⟩
  have esign : ((BitVec.ofNat 64 w) >>> 63) ^^^ 1#64 = ow (if neg = true then 0 else 1) := by
    have e1 : BitVec.ofNat 64 w >>> 63 = ow (w / 2 ^ 63) :=
      Mathri.IR.Lin.ow_shr (by omega) 63
    have e2 : w / 2 ^ 63 = if neg = true then 1 else 0 := by
      rw [hneg]
      by_cases h : 2 ^ 63 ≤ w
      · rw [ite_eq_left (by simpa using h)]; omega
      · rw [ite_eq_right (by simpa using h)]; omega
    rw [e1, e2]
    cases neg <;> rfl
  set p := Nat.log2 M with hp
  have pow2 : M = 2 ^ p ↔ f = 0 := by
    have c : 2 ^ p * 2 ^ (52 - p) = 2 ^ 52 := by
      rw [← pow_add, show p + (52 - p) = 52 by omega]
    constructor
    · intro h
      have e1 : M * 2 ^ (52 - p) = 2 ^ 52 := by
        conv_lhs => arg 1; rw [h]
        exact c
      omega
    · intro h
      rw [h, Nat.add_zero, ← c] at hMn
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hMn
  have ult : (2045#64).ult (ow j) = decide (2045 < j) := by
    simp only [BitVec.ult, show (2045#64).toNat = 2045 from rfl, ow_toNat
      (show j < 2 ^ 64 by omega)]
  have ef0 : (ow f = 0#64) ↔ f = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [ow_toNat (by omega)] at this
    · intro h; rw [h]
  have ovf : (0xffe0000000000000#64 : BitVec 64) = ow (2047 * 2 ^ 53) := rfl
  have sh : ∀ i : ℕ, i ≤ 2047 → ow i <<< 53 = ow (i * 2 ^ 53) := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ow_toNat (show i < 2 ^ 64 by omega), ow_toNat (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold tgTinyW tgTiny
  simp only [← hw, eJ, ef, ult, ef0, ← hp]
  by_cases hf : f = 0
  · rw [ite_eq_left hf, ite_eq_left (pow2.2 hf)]
    by_cases hj45 : 2045 < j
    · rw [ite_eq_left (by simpa using hj45), ite_eq_left (by omega), ovf]
    · rw [ite_eq_right (by simpa using hj45), ite_eq_right (by omega), esign,
        show (2#64) = ow 2 from rfl, Mathri.IR.Lin.ow_add, sh (j + 2) (by omega),
        Mathri.IR.Lin.ow_sub (by split_ifs <;> omega) (by omega)]
      congr 1
      have : (-e - (p : ℤ) + 1022) * 2 ^ 53 + 2 ^ 53 = (((j + 2) * 2 ^ 53 : ℕ) : ℤ) := by
        rw [show -e - (p : ℤ) + 1022 = (j : ℤ) + 1 by omega]
        push_cast; ring
      rw [this, Int.toNat_natCast]
  · rw [ite_eq_right hf, ite_eq_right (mt pow2.1 hf)]
    by_cases hj45 : 2045 < j
    · rw [ite_eq_left (by simpa using hj45), ite_eq_left (by omega), ovf]
    have odd : ∀ i : ℕ, 2 ^ 52 + f ∣ 2 ^ i → False := by
      intro i h
      obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
      have t1 : 2 ^ 52 < 2 ^ t := by omega
      have t2 : 2 ^ t < 2 ^ 53 := by omega
      have a1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 t1
      have a2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 t2
      omega
    obtain ⟨q, qlt⟩ := tinyQ_toNat (Nat.pos_of_ne_zero hf) f52 odd
    have eq : 2 ^ (p + 54) / M = 2 ^ 106 / (2 ^ 52 + f) := by
      rw [← hMn, show 2 ^ 106 = 2 ^ (p + 54) * 2 ^ (52 - p) by
        rw [← pow_add]; congr 1; omega]
      rw [Nat.mul_div_mul_right _ _ (by positivity)]
    have eQ : tinyQ (ow f) = ow (2 ^ 106 / (2 ^ 52 + f)) := by
      apply BitVec.eq_of_toNat_eq
      rw [q, ow_toNat (by omega)]
    rw [ite_eq_right (by simpa using hj45), ite_eq_right (by omega), sh j (by omega), eQ,
      Mathri.IR.Lin.ow_add, eq]
    refine congrArg (fun i => ow (i * 2 ^ 53 + 2 ^ 106 / (2 ^ 52 + f))) ?_
    rw [show -e - (p : ℤ) - 1 + 1022 = (j : ℤ) by omega, Int.toNat_natCast]

end Mathri.Tgamma
