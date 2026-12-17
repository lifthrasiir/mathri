/-
The integers of the binary64 `exp2m1_in`: `intOKIn` holds on the word of `x` exactly when `x` is an
integer `n` with `1 ≤ n ≤ 1023` or `-53 ≤ n ≤ -1` (`intOKIn_nat`, `intOKIn_of_int`), and there
`intPair` gives ends that enclose `2^n - 1` strictly (`intPair_encl`):

* `|n| ≤ 53`: `2^n - 1` is a binary64, the one rounded subtraction `intV` (`2^n` from the word, then
  `- 1`) is exact, and the sign word `0` gives `[2^n - 1, 2^n - 1]`;
* `54 ≤ n ≤ 1023`: the binary64 below `2^n` is `2^n - 2^(n-53) < 2^n - 1`, a strict truncation.

So the exp path, past the test, sees no integer: the axiom covers it.
-/
module

public import Mathri.Exp2m1.F64.IN.Fn
public import Mathri.F64.Directed
public import Mathri.F64.Scale
import Mathri.Exp2m1.F64.CR.Int
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Sign
public import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Expm1 (wordOf)

set_option exponentiation.threshold 2000

private theorem ax_nat {w : ℕ} (hw : w < 2 ^ 64) : (ow w &&& 0x7fffffffffffffff#64).toNat = w % 2 ^ 63 := by
  rw [BitVec.toNat_and, ow_toNat hw]
  exact Nat.and_two_pow_sub_one_eq_mod w 63

private theorem intM_nat (ax : BitVec 64) : (intM ax).toNat = 2 ^ 52 + ax.toNat % 2 ^ 52 := by
  unfold intM
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0x0010000000000000#64).toNat = 2 ^ 52 * 1 from rfl,
    Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.mul_one]

private theorem intS_nat {ax : BitVec 64} (h1 : 1023 ≤ ax.toNat / 2 ^ 52) (h2 : ax.toNat / 2 ^ 52 ≤ 1075) :
    (intS ax).toNat = 1075 - ax.toNat / 2 ^ 52 := by
  unfold intS
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, show (0x433#64).toNat = 1075 from rfl,
    Nat.shiftRight_eq_div_pow]
  have : ax.toNat < 2 ^ 64 := ax.isLt
  omega

private theorem intB_nat (w : ℕ) (hw : w < 2 ^ 64) :
    (intBIn (ow w)).toNat = if w < 2 ^ 63 then 0x009ff80000000001 else 0x005a800000000001 := by
  unfold intBIn; rw [ow_toNat hw, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs <;> rfl

private theorem wa1023 : wordAbs 0x408ff80000000000 = 1023 := by unfold wordAbs; norm_num
private theorem wa53 : wordAbs 0x404a800000000000 = 53 := by unfold wordAbs; norm_num
private theorem wa54 : wordAbs 0x404b000000000000 = 54 := by unfold wordAbs; norm_num

/-- What `intOKIn` says about the word `w` of `x`: `|x| = k`, an integer of the range, and `intK`
is `k`. -/
theorem intOKIn_nat {w : ℕ} (hw : w < 2 ^ 64) (h : intOKIn (ow w) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (if w < 2 ^ 63 then 1023 else 53) ∧ wordAbs (w % 2 ^ 63) = k ∧
      (intK (ow w &&& 0x7fffffffffffffff#64)).toNat = k ∧ 2 ^ 52 ≤ w % 2 ^ 63 := by
  unfold intOKIn at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  set ax := ow w &&& 0x7fffffffffffffff#64 with haxd
  have hA : ax.toNat = w % 2 ^ 63 := ax_nat hw
  set A := w % 2 ^ 63 with hAd
  have hM := intM_nat ax
  rw [hA] at hM
  unfold intRIn at h
  simp only at h
  rw [← haxd] at h
  split_ifs at h with hr
  · rw [BitVec.toNat_sub, hA, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
      intB_nat w hw] at hr
    have hrange : 0x3ff0000000000000 ≤ A ∧ A < (if w < 2 ^ 63 then 0x408ff80000000001 else
        0x404a800000000001) := by
      by_cases hs : w < 2 ^ 63
      · rw [ite_eq_left hs] at hr ⊢; constructor <;> omega
      · rw [ite_eq_right hs] at hr ⊢; constructor <;> omega
    have hlt : A < 0x408ff80000000001 := by split_ifs at hrange <;> omega
    set E := A / 2 ^ 52 with hEd
    have hE1 : 1023 ≤ E := by omega
    have hE2 : E ≤ 1032 := by omega
    have h64 : (1075 - E) % 64 = 1075 - E := Nat.mod_eq_of_lt (by omega)
    have hS : (intS ax).toNat = 1075 - E := by rw [intS_nat (by rw [hA]; omega) (by rw [hA]; omega), hA]
    have hK : (intK ax).toNat = (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1075 - E) := by
      unfold intK
      rw [BitVec.toNat_ushiftRight, hM, hS, h64, Nat.shiftRight_eq_div_pow]
    have hR := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, hK, hS, h64, hM, Nat.shiftLeft_eq] at hR
    set k := (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1075 - E) with hkd
    have hk64 : k * 2 ^ (1075 - E) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by have := Nat.mod_lt A (show 0 < 2 ^ 52 by norm_num); omega)
    rw [Nat.mod_eq_of_lt hk64] at hR
    have hwa : wordAbs A = k := by
      unfold wordAbs
      rw [← hR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num), ← hEd]
      have : (((1075 - E : ℕ) : ℤ) + ((E : ℕ) : ℤ) - 1075) = 0 := by omega
      rw [← add_sub_assoc, this, zpow_zero, mul_one]
    have hN : 2 ^ 52 ≤ A := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, zero_mul] at hR; omega
      · exact h0
    have hkb : (k : ℝ) ≤ (if w < 2 ^ 63 then 1023 else 53 : ℕ) := by
      rw [← hwa]
      by_cases hs : w < 2 ^ 63
      · rw [ite_eq_left hs] at hrange ⊢
        have := sp64_le hN (show A ≤ 0x408ff80000000000 by omega)
        rw [wa1023] at this; push_cast; exact this
      · rw [ite_eq_right hs] at hrange ⊢
        have := sp64_le hN (show A ≤ 0x404a800000000000 by omega)
        rw [wa53] at this; push_cast; exact this
    refine ⟨k, hk1, ?_, hwa, hK, hN⟩
    have := (Nat.cast_le (α := ℝ)).1 hkb
    split_ifs at this ⊢ <;> exact this
  · have := congrArg BitVec.toNat h
    rw [hM] at this; simp at this; omega

set_option maxRecDepth 10000 in
/-- **The integers pass `intOKIn`**: `1 ≤ n ≤ 1023` or `-53 ≤ n ≤ -1`. -/
theorem intOKIn_of_int {x : Binary64} (hx : Fin64 x) {n : ℤ} (hn : val x = n)
    (hr : (1 ≤ n ∧ n ≤ 1023) ∨ (-53 ≤ n ∧ n ≤ -1)) : intOKIn (wordOf x) = true := by
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  set A := w % 2 ^ 63 with hAd
  set k : ℕ := n.natAbs with hkd
  have hk : (k : ℝ) = |val x| := by rw [hn, hkd, Nat.cast_natAbs, Int.cast_abs]
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 1023 := by omega
  have hkr1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkr2 : (k : ℝ) ≤ 1023 := by exact_mod_cast hk2
  -- the word is normal, of magnitude `k`
  have hN : 2 ^ 52 ≤ A := word_normal (by rw [← hk]; linarith only [hkr1])
  have hwa : wordAbs A = k := by
    rw [hk]; exact ((word_cmp hx hN).2.1 rfl).symm
  have hA1023 : A ≤ 0x408ff80000000000 := by
    by_contra hc
    have := wordAbs_lt (a := 0x408ff80000000000) (by norm_num) (show 0x408ff80000000000 < A by omega)
    rw [wa1023, hwa] at this; linarith only [this, hkr2]
  set E := A / 2 ^ 52 with hEd
  obtain ⟨hb1, hb2⟩ := wordAbs_bounds A
  rw [hwa, ← hEd] at hb1 hb2
  have hE1 : 1023 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith only [this, hb2, hkr1]
  have hE2 : E ≤ 1032 := by omega
  set s := 1075 - E with hsd
  -- `M = k·2^s`
  have hM : 2 ^ 52 + A % 2 ^ 52 = k * 2 ^ s := by
    have e := hwa
    unfold wordAbs at e
    rw [← hEd] at e
    have e2 : ((2 ^ 52 + A % 2 ^ 52 : ℕ) : ℝ) = ((k * 2 ^ s : ℕ) : ℝ) := by
      have hz : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ (s : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        have : ((E : ℤ) - 1075 + ((s : ℕ) : ℤ)) = 0 := by omega
        rw [this, zpow_zero]
      calc ((2 ^ 52 + A % 2 ^ 52 : ℕ) : ℝ)
          = ((2 ^ 52 + A % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ (s : ℕ) := by
            rw [mul_assoc, hz, mul_one]
        _ = _ := by rw [e]; push_cast; ring
    exact_mod_cast e2
  have hs43 : 43 ≤ s := by omega
  have hdvd : A % 2 ^ 43 = 0 := by
    have h1 : 2 ^ 43 ∣ k * 2 ^ s :=
      Dvd.dvd.mul_left (pow_dvd_pow 2 hs43) k
    have h2 : A = E * 2 ^ 52 + A % 2 ^ 52 := by omega
    obtain ⟨q, hq⟩ := h1
    omega
  -- the range test
  have hax : (wordOf x &&& 0x7fffffffffffffff#64).toNat = A := ax_nat hw
  have hB : (intBIn (wordOf x)).toNat = if w < 2 ^ 63 then 0x009ff80000000001 else 0x005a800000000001 :=
    intB_nat w hw
  unfold intOKIn
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (wordOf x).toNat = w from ow_toNat hw]
    show w * 2 ^ 21 % 2 ^ 64 = 0
    omega
  · unfold intRIn
    simp only
    have hS : (intS (wordOf x &&& 0x7fffffffffffffff#64)).toNat = s := by
      rw [intS_nat (by rw [hax]; omega) (by rw [hax]; omega), hax]
    have hrange : ((wordOf x &&& 0x7fffffffffffffff#64) - 0x3ff0000000000000#64).toNat <
        (intBIn (wordOf x)).toNat := by
      rw [BitVec.toNat_sub, hax, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl, hB]
      split_ifs with hs
      · omega
      · -- `x < 0`: `k ≤ 53`
        have hneg : val x < 0 := (sign_word hx hN).2 (by omega)
        have hk53 : k ≤ 53 := by
          have : n < 0 := by
            have : (n : ℝ) < 0 := by rw [← hn]; exact hneg
            exact_mod_cast this
          omega
        have hA53 : A ≤ 0x404a800000000000 := by
          by_contra hc
          have := wordAbs_lt (a := 0x404a800000000000) (by norm_num) (show 0x404a800000000000 < A by omega)
          rw [wa53, hwa] at this
          have : (k : ℝ) ≤ 53 := by exact_mod_cast hk53
          linarith only [this, ‹(53 : ℝ) < k›]
        omega
    simp only [hrange, ite_true]
    apply BitVec.eq_of_toNat_eq
    have h64 : s % 64 = s := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_shiftLeft, hS, h64, intM_nat, hax, Nat.shiftLeft_eq]
    unfold intK
    rw [BitVec.toNat_ushiftRight, intM_nat, hax, hS, h64, Nat.shiftRight_eq_div_pow, hM,
      Nat.mul_div_cancel _ (by positivity)]
    have : k * 2 ^ s < 2 ^ 64 := by rw [← hM]; omega
    exact Nat.mod_eq_of_lt this

/-! ## The ends at the integers -/

set_option maxRecDepth 10000 in
/-- **`2^n - 1` exactly**, `|n| ≤ 53`. -/
theorem intV_exact {x : Binary64} (hx : Fin64 x) (h : intOKIn (wordOf x) = true)
    (h54 : (wordOf x &&& 0x7fffffffffffffff#64).toNat < (0x404b000000000000#64).toNat) :
    Fin64 (intV (wordOf x)) ∧ val (intV (wordOf x)) = (2 : ℝ) ^ val x - 1 := by
  have hw := toNatBits_lt64 x
  obtain ⟨k, hk1, hk2, hwa, hK, hN⟩ := intOKIn_nat hw h
  have hv := val_word hx hN
  rw [hwa] at hv
  have hax : (wordOf x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_nat hw
  rw [hax, show (0x404b000000000000#64).toNat = 0x404b000000000000 from rfl] at h54
  have hk53 : k ≤ 53 := by
    have := wordAbs_lt hN h54
    rw [hwa, wa54] at this
    have : (k : ℝ) < 54 := this
    have : k < 54 := by exact_mod_cast this
    omega
  have hs : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat hw
  obtain ⟨n, hn1, hn2, hwd, hvx⟩ : ∃ n : ℕ, 970 ≤ n ∧ n ≤ 1076 ∧
      ((if (wordOf x).toNat < (0x8000000000000000#64).toNat then 0x3ff#64 + intK (wordOf x &&&
        0x7fffffffffffffff#64) else 0x3ff#64 - intK (wordOf x &&& 0x7fffffffffffffff#64)) <<< 52).toNat =
        n * 2 ^ 52 ∧ val x = (n : ℝ) - 1023 := by
    rw [hs, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine ⟨1023 + k, by omega, by omega, ?_, ?_⟩
      · rw [ite_eq_left hp, BitVec.toNat_shiftLeft, BitVec.toNat_add, hK,
          show (0x3ff#64).toNat = 1023 from rfl, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega)]
      · rw [hv, ite_eq_left hp]; push_cast; ring
    · refine ⟨1023 - k, by omega, by omega, ?_, ?_⟩
      · rw [ite_eq_right hp, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hK,
          show (0x3ff#64).toNat = 1023 from rfl, Nat.shiftLeft_eq]
        rw [show 2 ^ 64 - k + 1023 = (1023 - k) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show 1023 - k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [hv, ite_eq_right hp]; push_cast [show k ≤ 1023 by omega]; ring
  obtain ⟨fP, vP⟩ := pow_word (n := n) (by omega) (by omega)
  have fO : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := pow_word (n := 1023) (by norm_num) (by norm_num)
    rw [show (1023 : ℕ) * 2 ^ 52 = wOne64 from rfl] at this
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hint : val x = ((n : ℤ) - 1023 : ℤ) := by rw [hvx]; push_cast; ring
  have hpow : (2 : ℝ) ^ val x = 2 ^ ((n : ℤ) - 1023) := by rw [hint, Real.rpow_intCast]
  have hP : |val (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64)| ≤ 2 ^ 54 := by
    rw [vP, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ ((n : ℤ) - 1023) ≤ 2 ^ (54 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 54 := by norm_num
  obtain ⟨fS, -, -⟩ := rn_sub (B := 1) fP fO.1 hP (by rw [fO.2, abs_one]) (by norm_num)
  -- `2^m - 1` is on the grid for `|m| ≤ 53`
  have hg : OnGrid ((2 : ℝ) ^ ((n : ℤ) - 1023) - 1) := by
    by_cases hp : 1023 ≤ n
    · have e : (2 : ℝ) ^ ((n : ℤ) - 1023) - 1 = (((2 ^ (n - 1023) - 1 : ℕ) : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by
        rw [show ((n : ℤ) - 1023) = ((n - 1023 : ℕ) : ℤ) by omega, zpow_natCast]
        push_cast [Nat.one_le_two_pow]; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have : 2 ^ (n - 1023) - 1 < 2 ^ 53 := by
        have : 2 ^ (n - 1023) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1 ≤ 2 ^ (n - 1023) := Nat.one_le_two_pow
        omega
      rw [Int.abs_natCast]; exact_mod_cast this
    · have e : (2 : ℝ) ^ ((n : ℤ) - 1023) - 1 =
          ((1 - 2 ^ (1023 - n) : ℤ) : ℝ) * 2 ^ ((n : ℤ) - 1023) := by
        have : (2 : ℝ) ^ ((n : ℤ) - 1023) * 2 ^ (1023 - n : ℕ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          have : ((n : ℤ) - 1023 + ((1023 - n : ℕ) : ℤ)) = 0 := by omega
          rw [this, zpow_zero]
        push_cast
        linear_combination this
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      have h1 : (2 : ℤ) ^ (1023 - n) ≤ 2 ^ 53 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (1 : ℤ) ≤ 2 ^ (1023 - n) := one_le_pow₀ (by norm_num)
      rw [abs_of_nonpos (by linarith only [h2])]
      linarith only [h1, h2]
  unfold intV
  simp only
  rw [hwd]
  refine ⟨fS, ?_⟩
  rw [sub_exact fS (by rw [vP, fO.2]; exact hg), vP, fO.2, hpow]

set_option maxRecDepth 10000 in
/-- **The binary64 below `2^n`** truncates `2^n - 1` strictly, `54 ≤ n ≤ 1023`. -/
theorem intBelow_trunc {x : Binary64} (hx : Fin64 x) (h : intOKIn (wordOf x) = true)
    (h54 : ¬ (wordOf x &&& 0x7fffffffffffffff#64).toNat < (0x404b000000000000#64).toNat) :
    TruncOK (ExecFloat.Binary.ofNatBits (intPW (wordOf x) - 1#64).toNat) ((2 : ℝ) ^ val x - 1) := by
  have hw := toNatBits_lt64 x
  obtain ⟨k, hk1, hk2, hwa, hK, hN⟩ := intOKIn_nat hw h
  have hax : (wordOf x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_nat hw
  rw [hax, show (0x404b000000000000#64).toNat = 0x404b000000000000 from rfl] at h54
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    rw [ite_eq_right hc] at hk2
    have h53 : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) ≤ 53 := by
      rw [hwa]; exact_mod_cast hk2
    have := wordAbs_lt (a := 0x404a800000000000) (by norm_num)
      (show 0x404a800000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
    rw [wa53] at this; linarith only [this, h53]
  rw [ite_eq_left hp] at hk2
  have hk54 : 54 ≤ k := by
    have := sp64_le (a := 0x404b000000000000) (by norm_num) (show 0x404b000000000000 ≤
      ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
    rw [wa54, hwa] at this
    exact_mod_cast this
  have hv : val x = k := by
    rw [val_word hx hN, ite_eq_left hp, one_mul, hwa]
  -- the words
  have hPW : (intPW (wordOf x) - 1#64).toNat = (1023 + k) * 2 ^ 52 - 1 := by
    unfold intPW
    have e1 : (0x3ff#64 + intK (wordOf x &&& 0x7fffffffffffffff#64)).toNat = 1023 + k := by
      rw [BitVec.toNat_add, hK, show (0x3ff#64).toNat = 1023 from rfl]; omega
    have e2 : ((0x3ff#64 + intK (wordOf x &&& 0x7fffffffffffffff#64)) <<< 52).toNat =
        (1023 + k) * 2 ^ 52 := by
      rw [BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, e2, show (1#64).toNat = 1 from rfl]
    omega
  rw [hPW]
  have hadj : adjW ((1023 + k) * 2 ^ 52 - 1) ((1023 + k) * 2 ^ 52) = true := by
    unfold adjW
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    left; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hz : zW ((1023 + k) * 2 ^ 52 - 1) ((1023 + k) * 2 ^ 52) = (1023 + k) * 2 ^ 52 - 1 := by
    unfold zW; split_ifs <;> omega
  rw [← hz]
  -- the values
  have hpow : (2 : ℝ) ^ val x = 2 ^ k := by rw [hv]; exact Real.rpow_natCast 2 k
  have ht2 : (2 : ℝ) ≤ 2 ^ (k - 53) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkt : (2 : ℝ) ^ k = 2 ^ 53 * 2 ^ (k - 53) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : 53 ≤ k)]
  have hzk : ∀ m : ℕ, (2 : ℝ) ^ (((m + k : ℕ) : ℤ) - (m : ℤ)) = 2 ^ k := fun m => by
    rw [show (((m + k : ℕ) : ℤ) - (m : ℤ)) = (k : ℤ) by push_cast; ring, zpow_natCast]
  obtain ⟨fu, vu⟩ := pow_word (n := 1023 + k) (by omega) (by omega)
  have fd : Fin64 (ExecFloat.Binary.ofNatBits ((1023 + k) * 2 ^ 52 - 1) : Binary64) :=
    fin_of_word (by omega)
  have htd' := toNatBits_ofNatBits_lt ((1023 + k) * 2 ^ 52 - 1) (by omega)
  have vd : val (ExecFloat.Binary.ofNatBits ((1023 + k) * 2 ^ 52 - 1) : Binary64) =
      (2 ^ 53 - 1) * 2 ^ (k - 53) := by
    rw [val_word fd (by rw [htd', Nat.mod_eq_of_lt (by omega)]; omega), htd',
      ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]
    unfold wordAbs
    rw [show ((1023 + k) * 2 ^ 52 - 1) % 2 ^ 52 = 2 ^ 52 - 1 by omega,
      show ((1023 + k) * 2 ^ 52 - 1) / 2 ^ 52 = 1022 + k by omega,
      show (((1022 + k : ℕ) : ℤ) - 1075) = ((k - 53 : ℕ) : ℤ) by omega, zpow_natCast]
    norm_num
  have vu' : val (ExecFloat.Binary.ofNatBits ((1023 + k) * 2 ^ 52) : Binary64) = 2 ^ k := by
    rw [vu, show (1023 : ℤ) = ((1023 : ℕ) : ℤ) from rfl, hzk]
  refine truncOK_of_adjW hadj ?_ ?_
  · rw [vd, hpow, hkt]; linarith only [ht2]
  · rw [vu', hpow]; linarith only

set_option maxRecDepth 10000 in
/-- **The ends at the integers** enclose `2^n - 1` strictly. -/
theorem intPair_encl {x : Binary64} (hx : Fin64 x) (h : intOKIn (wordOf x) = true) :
    EnclX (endsSF (intPair (wordOf x)).1 (intPair (wordOf x)).2).1
      (endsSF (intPair (wordOf x)).1 (intPair (wordOf x)).2).2 ((2 : ℝ) ^ val x - 1) := by
  unfold intPair
  split_ifs with h54
  · obtain ⟨f, v⟩ := intV_exact hx h h54
    simp only
    rw [endsSF_zero, ← v]
    exact enclX_self f
  · exact enclX_trunc (intBelow_trunc hx h h54)

end Mathri.Exp2m1
