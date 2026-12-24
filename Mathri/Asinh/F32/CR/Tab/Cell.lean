/-
The cells of `asinhf` and `acoshf` read off the words: for a binary32 `x` in the range of the table,
the row from the bits of its word, and the centre of the cell from the word of the binary64 `x` (or
`|x|`), its low bits replaced by a leading one.

* `word_ext`: the word of a normal binary32 in binary64;
* `cellA_spec` (`2^-4 ≤ |x| < 8`, 16 cells a binade), `cellC_spec` (`1 ≤ x < 8`, 64 a binade): the row
  `n`, and `|x| - centre = h·s` exactly, `|s| ≤ 1`, on the binary64 grid.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Check
public import Mathri.F64.Mode
public import Mathri.F64.Word
public import Mathri.F32.Word
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The word of `x` in binary64 -/

/-- `wordAbs` of the binary64 word of a normal binary32 word. -/
private theorem wordAbs_ext (w : ℕ) :
    wordAbs ((w / 2 ^ 23 + 896) * 2 ^ 52 + w % 2 ^ 23 * 2 ^ 29) = F32.wordAbs32 w := by
  have hf : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold wordAbs F32.wordAbs32
  rw [show ((w / 2 ^ 23 + 896) * 2 ^ 52 + w % 2 ^ 23 * 2 ^ 29) % 2 ^ 52 = w % 2 ^ 23 * 2 ^ 29 by omega,
    show ((w / 2 ^ 23 + 896) * 2 ^ 52 + w % 2 ^ 23 * 2 ^ 29) / 2 ^ 52 = w / 2 ^ 23 + 896 by omega,
    show (((w / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075) = -29 + (((w / 2 ^ 23 : ℕ) : ℤ) - 150) by
      push_cast; ring, zpow_add₀ (by norm_num), ← mul_assoc]
  congr 1
  push_cast
  rw [zpow_neg]
  norm_num
  ring

/-- **The word of `|x|` in binary64**, for a normal binary32 `x`. -/
theorem word_ext (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63 =
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 + 896) * 2 ^ 52 +
        ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 * 2 ^ 29 := by
  obtain ⟨fv, vv⟩ := extM_spec m hx
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hw
  have hw31 : w < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have av := F32.abs_val_word hx h
  rw [← hw, ← wordAbs_ext w] at av
  set c := (w / 2 ^ 23 + 896) * 2 ^ 52 + w % 2 ^ 23 * 2 ^ 29 with hc
  have hc52 : 2 ^ 52 ≤ c := by omega
  obtain ⟨h1, h2, h3⟩ := word_cmp fv hc52
  rw [vv, av] at h1 h2 h3
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63) c with k | k | k
  · exact absurd (h1 k) (lt_irrefl _)
  · exact k
  · exact absurd (h3 k) (lt_irrefl _)

set_option maxRecDepth 8000 in
/-- A positive normal word is finite, of value `wordAbs`. -/
private theorem word_val {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) :=
    (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hw]; omega), hw]
  simp only [show a < 2 ^ 63 by omega, ↓reduceIte, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

/-! ## The mask -/

/-- Clearing the low `K` bits. -/
private theorem mask_toNat {K : ℕ} (a : BitVec 64) :
    (a &&& ((BitVec.allOnes 64 >>> K) <<< K)).toNat = a.toNat / 2 ^ K * 2 ^ K := by
  have e : a &&& ((BitVec.allOnes 64 >>> K) <<< K) = (a >>> K) <<< K := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h : i < K
    · simp [h]
    · have : K + (i - K) = i := by omega
      simp [h, this, hi]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  have := Nat.div_mul_le_self a.toNat (2 ^ K)
  have := a.isLt
  omega

/-- The centre's word: the low `K + 1` bits replaced by `10…0`. -/
private theorem centre_toNat {K : ℕ} {a M H : BitVec 64}
    (hM : M = (BitVec.allOnes 64 >>> (K + 1)) <<< (K + 1)) (hH : H.toNat = 2 ^ K) :
    ((a &&& M) ||| H).toNat = a.toNat / 2 ^ (K + 1) * 2 ^ (K + 1) + 2 ^ K := by
  rw [BitVec.toNat_or, hM, mask_toNat, hH, ← Nat.shiftLeft_eq (a.toNat / 2 ^ (K + 1)),
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))]

/-! ## `asinhf` -/

/-- The index of the row, 8 words each: `(i >> 16) & 0x3f8`, `i` the word of `|x|` less that of
`2^-4`. -/
def ixA (ax : BitVec 32) : BitVec 32 := ((ax - 0x3d800000#32) >>> 16) &&& 0x3f8#32

/-- The centre of the cell of a binary64 word `a ≥ 0`. -/
def ctrA (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((a &&& 0xffff000000000000#64) ||| 0x0000800000000000#64).toNat

/-- `wordAbs` of a word by its fields. -/
private theorem wordAbs_split {e f : ℕ} (hf : f < 2 ^ 52) :
    wordAbs (e * 2 ^ 52 + f) = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  unfold wordAbs
  rw [show (e * 2 ^ 52 + f) % 2 ^ 52 = f by omega, show (e * 2 ^ 52 + f) / 2 ^ 52 = e by omega]

/-- A binary32 significand `f` against the centre of its run of `2^K`, in units of `2^23`. -/
private theorem run_bound {f K : ℕ} (hK : 0 < K) :
    |(f : ℝ) - ((f / 2 ^ K * 2 ^ K : ℕ) + 2 ^ (K - 1))| ≤ 2 ^ (K - 1) := by
  have h1 := Nat.div_mul_le_self f (2 ^ K)
  have h2 : f < f / 2 ^ K * 2 ^ K + 2 ^ K := by
    have := Nat.lt_div_mul_add (a := f) (Nat.two_pow_pos K); omega
  have e : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1' : ((f / 2 ^ K * 2 ^ K : ℕ) : ℝ) ≤ f := by exact_mod_cast h1
  have h2' : (f : ℝ) < ((f / 2 ^ K * 2 ^ K : ℕ) : ℝ) + 2 ^ K := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith only [h1', h2', e]

/-- **The cell of `|x|`**, `2^-4 ≤ |x| < 8`. -/
theorem cellA_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hi : ((F32.wordOf x &&& 0x7fffffff#32) - 0x3d800000#32).toNat < (0x03800000#32).toNat) :
    ∃ n < 112, (ixA (F32.wordOf x &&& 0x7fffffff#32)).toNat = 8 * n ∧
      Fin64 (ctrA (absW (extM m x))) ∧ val (ctrA (absW (extM m x))) = (cA n : ℝ) ∧
      (1 / 2 ^ 9 : ℝ) ≤ hA n ∧ (hA n : ℝ) ≤ 1 / 8 ∧
      OnGrid (|F32.val x| - cA n) ∧
      ∃ s : ℝ, |s| ≤ 1 ∧ |F32.val x| = cA n + hA n * s := by
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hw
  have ha : (F32.wordOf x &&& 0x7fffffff#32).toNat = w := F32.ax_toNat x
  have hw31 : w < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have c1 : (0x3d800000#32).toNat = 123 * 2 ^ 23 := by decide
  have c2 : (0x03800000#32).toNat = 7 * 2 ^ 23 := by decide
  have hsub : ((F32.wordOf x &&& 0x7fffffff#32) - 0x3d800000#32).toNat = w - 123 * 2 ^ 23 ∧
      123 * 2 ^ 23 ≤ w ∧ w < 130 * 2 ^ 23 := by
    rw [BitVec.toNat_sub, ha, c1] at hi ⊢
    rw [c2] at hi
    omega
  obtain ⟨hs, w1, w2⟩ := hsub
  obtain ⟨e, f, he, hf, hwe⟩ : ∃ e f, e < 7 ∧ f < 2 ^ 23 ∧ w = (123 + e) * 2 ^ 23 + f :=
    ⟨w / 2 ^ 23 - 123, w % 2 ^ 23, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  have hd := word_ext m hx (by omega)
  rw [← hw, show w / 2 ^ 23 = 123 + e by omega, show w % 2 ^ 23 = f by omega] at hd
  have hv := F32.abs_val_word hx (by omega)
  rw [← hw, ← wordAbs_ext w, show w / 2 ^ 23 = 123 + e by omega, show w % 2 ^ 23 = f by omega,
    wordAbs_split (by omega)] at hv
  have hc := centre_toNat (K := 47) (a := absW (extM m x)) (M := 0xffff000000000000#64)
    (H := 0x0000800000000000#64) (by decide) (by decide)
  rw [sp64_absW, hd] at hc
  have hc' : ((absW (extM m x) &&& 0xffff000000000000#64) ||| 0x0000800000000000#64).toNat =
      (1019 + e) * 2 ^ 52 + (f / 2 ^ 19 * 2 ^ 48 + 2 ^ 47) := by rw [hc]; omega
  have hk : f / 2 ^ 19 < 16 := by omega
  obtain ⟨fz, vz⟩ := word_val
    (a := (1019 + e) * 2 ^ 52 + (f / 2 ^ 19 * 2 ^ 48 + 2 ^ 47)) (by omega) (by omega)
  rw [wordAbs_split (by omega)] at vz
  set k := f / 2 ^ 19 with hkd
  have p52 : (2 : ℝ) ^ (((1019 + e : ℕ) : ℤ) - 1075) = 2 ^ e / 2 ^ 56 := by
    rw [show ((1019 + e : ℕ) : ℤ) - 1075 = (e : ℤ) - (56 : ℕ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have p52' : (2 : ℝ) ^ (((123 + e + 896 : ℕ) : ℤ) - 1075) = 2 ^ e / 2 ^ 56 := by
    rw [← p52]; congr 2; push_cast; ring
  rw [p52] at vz
  rw [p52'] at hv
  have hn1 : (16 * e + k) / 16 = e := by omega
  have hn2 : (16 * e + k) % 16 = k := by omega
  have eh : (hA (16 * e + k) : ℝ) = 2 ^ e / 512 := by unfold hA; rw [hn1]; push_cast; ring
  have ec : (cA (16 * e + k) : ℝ) = 2 ^ e / 512 * (33 + 2 * k) := by
    unfold cA hA; rw [hn1, hn2]; push_cast; ring
  have e1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have e2 : (2 : ℝ) ^ e ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : |F32.val x| = 2 ^ e / 2 ^ 27 * (2 ^ 23 + f) := by rw [hv]; push_cast; ring
  have hdf : |F32.val x| - cA (16 * e + k) = 2 ^ e / 2 ^ 27 * (f - (k * 2 ^ 19 + 2 ^ 18)) := by
    rw [hx1, ec]; ring
  have hb := run_bound (f := f) (K := 19) (by norm_num)
  rw [← hkd] at hb
  push_cast at hb
  norm_num only [] at hb
  refine ⟨16 * e + k, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ixA
    have c3 : (0x3f8#32).toNat = (2 ^ 7 - 1) <<< 3 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow, c3]
    have h7 : ∀ a : ℕ, a &&& (2 ^ 7 - 1) <<< 3 = a / 8 % 2 ^ 7 * 8 := by
      intro a
      have : a &&& (2 ^ 7 - 1) <<< 3 = (a >>> 3 &&& (2 ^ 7 - 1)) <<< 3 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        rcases Nat.lt_or_ge i 3 with h | h
        · simp [show ¬ 3 ≤ i by omega]
        · simp [h, show 3 + (i - 3) = i by omega]
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [h7]
    omega
  · unfold ctrA; rw [hc']; exact fz
  · unfold ctrA; rw [hc', vz, ec]; push_cast; ring
  · rw [eh]; linarith only [e1]
  · rw [eh]; linarith only [e2]
  · rw [hdf]
    have : (2 : ℝ) ^ e / 2 ^ 27 * (f - (k * 2 ^ 19 + 2 ^ 18)) =
        (((f : ℤ) - (k * 2 ^ 19 + 2 ^ 18) : ℤ) : ℝ) * 2 ^ ((e : ℤ) - (27 : ℕ)) := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; push_cast; ring
    rw [this]
    exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by omega)
  · refine ⟨(f - (k * 2 ^ 19 + 2 ^ 18)) / 2 ^ 18, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 18), div_le_iff₀ (by norm_num)]
      norm_num
      exact hb
    · rw [eh]; linear_combination hdf

/-! ## `acoshf` -/

private theorem frac_lt {f : ℕ} (hf : f < 2 ^ 23) :
    f * 2 ^ 29 < 2 ^ 52 ∧ f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45 < 2 ^ 52 := by
  constructor <;> omega

private theorem word_range {e f : ℕ} (he : e < 3) (hf : f < 2 ^ 23) :
    2 ^ 52 ≤ (1023 + e) * 2 ^ 52 + (f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45) ∧
      (1023 + e) * 2 ^ 52 + (f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45) < 2047 * 2 ^ 52 := by
  constructor <;> omega

/-- The index of the row, 4 words each: `(i >> 15) & 0x3fc`, `i` the word of `x` less that of `1`. -/
def ixC (ux : BitVec 32) : BitVec 32 := ((ux - 0x3f800000#32) >>> 15) &&& 0x3fc#32

/-- The centre of the cell of a binary64 word. -/
def ctrC (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((a &&& 0xffffc00000000000#64) ||| 0x0000200000000000#64).toNat

set_option maxRecDepth 8000 in
/-- **The cell of `x`**, `1 < x < 8`; the cells are those of `t = x - 1`. -/
theorem cellC_spec (m : Mode) {x : Binary32}
    (hi : (F32.wordOf x - 0x3f800000#32 - 1#32).toNat < (0x017fffff#32).toNat) :
    F32.Fin32 x ∧ 1 < F32.val x ∧ F32.val x < 8 ∧
    (∃ k : ℤ, 1 ≤ k ∧ k < 2 ^ 26 ∧ F32.val x - 1 = k / 2 ^ 23) ∧
    ∃ n < 192, (ixC (F32.wordOf x)).toNat = 4 * n ∧
      Fin64 (ctrC (bits64 (extM m x))) ∧ val (ctrC (bits64 (extM m x))) = (cC n : ℝ) + 1 ∧
      (1 / 2 ^ 9 : ℝ) ≤ hC n ∧ (hC n : ℝ) ≤ 1 / 8 ∧
      OnGrid (F32.val x - (cC n + 1)) ∧
      ∃ s : ℝ, |s| ≤ 1 ∧ F32.val x - 1 = cC n + hC n * s := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hw32 : w < 2 ^ 32 := F32.bits32_lt x
  have ha : (F32.wordOf x).toNat = w := F32.wordOf_toNat x
  have c1 : (0x3f800000#32).toNat = 127 * 2 ^ 23 := by decide
  have c2 : (0x017fffff#32).toNat = 3 * 2 ^ 23 - 1 := by decide
  have hsub : (F32.wordOf x - 0x3f800000#32).toNat = w - 127 * 2 ^ 23 ∧
      127 * 2 ^ 23 < w ∧ w < 130 * 2 ^ 23 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, ha, c1, c2, show (1#32).toNat = 1 from rfl] at hi
    rw [BitVec.toNat_sub, ha, c1]
    omega
  obtain ⟨hs, w1, w2⟩ := hsub
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have hm : w % 2 ^ 31 = w := Nat.mod_eq_of_lt (by omega)
  obtain ⟨e, f, he, hf, hwe⟩ : ∃ e f, e < 3 ∧ f < 2 ^ 23 ∧ w = (127 + e) * 2 ^ 23 + f :=
    ⟨w / 2 ^ 23 - 127, w % 2 ^ 23, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  have hd := word_ext m hx (by omega)
  rw [← hw, hm, show w / 2 ^ 23 = 127 + e by omega, show w % 2 ^ 23 = f by omega] at hd
  have hv := F32.abs_val_word hx (by omega)
  rw [← hw, hm, ← wordAbs_ext w, show w / 2 ^ 23 = 127 + e by omega, show w % 2 ^ 23 = f by omega,
    wordAbs_split (e := 127 + e + 896) (f := f * 2 ^ 29) (frac_lt hf).1] at hv
  have h0 : 0 ≤ F32.val x := (F32.val_word_sign x hx).1 (by omega)
  rw [abs_of_nonneg h0] at hv
  obtain ⟨fv, vv⟩ := extM_spec m hx
  have hneg : ExecFloat.Binary.toNatBits (extM m x) < 2 ^ 63 := by
    by_contra h
    have := (sign_word fv (by rw [hd]; omega)).2 (by omega)
    rw [vv] at this; linarith only [this, h0]
  rw [Nat.mod_eq_of_lt hneg] at hd
  have hc := centre_toNat (K := 45) (a := bits64 (extM m x)) (M := 0xffffc00000000000#64)
    (H := 0x0000200000000000#64) (by decide) (by decide)
  rw [sp64_bits, hd] at hc
  have hc' : ((bits64 (extM m x) &&& 0xffffc00000000000#64) ||| 0x0000200000000000#64).toNat =
      (1023 + e) * 2 ^ 52 + (f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45) := by rw [hc]; omega
  have hk : f / 2 ^ 17 < 64 := by omega
  obtain ⟨fz, vz⟩ := word_val
    (a := (1023 + e) * 2 ^ 52 + (f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45)) (word_range he hf).1 (word_range he hf).2
  rw [wordAbs_split (e := 1023 + e) (f := f / 2 ^ 17 * 2 ^ 46 + 2 ^ 45)
    (frac_lt hf).2] at vz
  set k := f / 2 ^ 17 with hkd
  have p52 : (2 : ℝ) ^ (((1023 + e : ℕ) : ℤ) - 1075) = 2 ^ e / 2 ^ 52 := by
    rw [show ((1023 + e : ℕ) : ℤ) - 1075 = (e : ℤ) - (52 : ℕ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have p52' : (2 : ℝ) ^ (((127 + e + 896 : ℕ) : ℤ) - 1075) = 2 ^ e / 2 ^ 52 := by
    rw [← p52]; congr 2; push_cast; ring
  rw [p52] at vz
  rw [p52'] at hv
  have hn1 : (64 * e + k) / 64 = e := by omega
  have hn2 : (64 * e + k) % 64 = k := by omega
  have eh : (hC (64 * e + k) : ℝ) = 2 ^ e / 128 := by unfold hC; rw [hn1]; push_cast; ring
  have ec : (cC (64 * e + k) : ℝ) = 2 ^ e / 128 * (129 + 2 * k) - 1 := by
    unfold cC hC; rw [hn1, hn2]; push_cast; ring
  have e1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have e2 : (2 : ℝ) ^ e ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : F32.val x = 2 ^ e / 2 ^ 23 * (2 ^ 23 + f) := by rw [hv]; push_cast; ring
  have hdf : F32.val x - (cC (64 * e + k) + 1) = 2 ^ e / 2 ^ 23 * (f - (k * 2 ^ 17 + 2 ^ 16)) := by
    rw [hx1, ec]; ring
  have hb := run_bound (f := f) (K := 17) (by norm_num)
  rw [← hkd] at hb
  push_cast at hb
  norm_num only [] at hb
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hf1 : (f : ℝ) ≤ 2 ^ 23 - 1 := by
    have : f + 1 ≤ 2 ^ 23 := hf
    have : (f : ℝ) + 1 ≤ 2 ^ 23 := by exact_mod_cast this
    linarith only [this]
  have hgt : 1 < F32.val x := by
    rw [hx1]
    rcases Nat.eq_zero_or_pos e with h | h
    · have : 1 ≤ f := by omega
      have : (1 : ℝ) ≤ f := by exact_mod_cast this
      rw [h, pow_zero, show (1 : ℝ) / 2 ^ 23 * (2 ^ 23 + f) = 1 + f / 2 ^ 23 by ring]
      linarith only [show 0 < (f : ℝ) / 2 ^ 23 by positivity]
    · have : (2 : ℝ) ^ 1 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 + f / 2 ^ 23 by positivity)
      have e3 : (2 : ℝ) ^ e / 2 ^ 23 * (2 ^ 23 + f) = 2 ^ e * (1 + f / 2 ^ 23) := by ring
      rw [e3]
      linarith only [this, show 0 ≤ (f : ℝ) / 2 ^ 23 by positivity]
  have hlt : F32.val x < 8 := by
    rw [hx1]
    have := mul_le_mul e2 (show (2 : ℝ) ^ 23 + f ≤ 2 ^ 24 - 1 by linarith only [hf1])
      (by positivity) (by norm_num)
    have e3 : (2 : ℝ) ^ e / 2 ^ 23 * (2 ^ 23 + f) = 2 ^ e * (2 ^ 23 + f) / 2 ^ 23 := by ring
    rw [e3, div_lt_iff₀ (by norm_num)]
    refine this.trans_lt ?_
    norm_num
  have hint : F32.val x - 1 = ((2 ^ e * (2 ^ 23 + f) - 2 ^ 23 : ℤ) : ℝ) / 2 ^ 23 := by
    rw [hx1]; push_cast; ring
  refine ⟨hx, hgt, hlt, ⟨2 ^ e * (2 ^ 23 + f) - 2 ^ 23, ?_, ?_, hint⟩, 64 * e + k, by omega, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ) < ((2 ^ e * (2 ^ 23 + f) - 2 ^ 23 : ℤ) : ℝ) / 2 ^ 23 := by
      rw [← hint]; linarith only [hgt]
    have h2 : (0 : ℝ) < ((2 ^ e * (2 ^ 23 + f) - 2 ^ 23 : ℤ) : ℝ) := by
      rwa [lt_div_iff₀ (by norm_num), zero_mul] at h1
    have h3 : (0 : ℤ) < 2 ^ e * (2 ^ 23 + f) - 2 ^ 23 := by exact_mod_cast h2
    exact h3
  · have h1 : ((2 ^ e * (2 ^ 23 + f) - 2 ^ 23 : ℤ) : ℝ) / 2 ^ 23 < 7 := by
      rw [← hint]; linarith only [hlt]
    rw [div_lt_iff₀ (by norm_num)] at h1
    have h2 : ((2 ^ e * (2 ^ 23 + f) - 2 ^ 23 : ℤ) : ℝ) < ((2 ^ 26 : ℤ) : ℝ) :=
      h1.trans (by norm_num)
    exact_mod_cast h2
  · unfold ixC
    have c3 : (0x3fc#32).toNat = (2 ^ 8 - 1) <<< 2 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow, c3]
    have h7 : ∀ a : ℕ, a &&& (2 ^ 8 - 1) <<< 2 = a / 4 % 2 ^ 8 * 4 := by
      intro a
      have : a &&& (2 ^ 8 - 1) <<< 2 = (a >>> 2 &&& (2 ^ 8 - 1)) <<< 2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        rcases Nat.lt_or_ge i 2 with h | h
        · simp [show ¬ 2 ≤ i by omega]
        · simp [h, show 2 + (i - 2) = i by omega]
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [h7]
    omega
  · unfold ctrC; rw [hc']; exact fz
  · unfold ctrC; rw [hc', vz, ec]; push_cast; ring
  · rw [eh]; linarith only [e1]
  · rw [eh]; linarith only [e2]
  · rw [hdf]
    have : (2 : ℝ) ^ e / 2 ^ 23 * (f - (k * 2 ^ 17 + 2 ^ 16)) =
        (((f : ℤ) - (k * 2 ^ 17 + 2 ^ 16) : ℤ) : ℝ) * 2 ^ ((e : ℤ) - (23 : ℕ)) := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; push_cast; ring
    rw [this]
    exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by omega)
  · refine ⟨(f - (k * 2 ^ 17 + 2 ^ 16)) / 2 ^ 16, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16), div_le_iff₀ (by norm_num)]
      norm_num
      exact hb
    · rw [eh]; linear_combination hdf

end Mathri.Asinh.Tab
