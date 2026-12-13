/-
The kernel of the correctly rounded binary64 `hypot`, on `X ≥ Y` with `2^-480 ≤ Y`, `X ≤ 2^424`
and exponent fields at most 26 apart (`hk_spec`): `lo` when `lo = hi`; otherwise the sign of
`X² + Y² - m²` at the midpoint `m = lo + q`, `q = ulp(lo)/2`, read exactly off the words
(`Mathri.Hypot.F64.CR.Test`), picks `lo`, `hi`, or `RN(lo + q)` on a tie.
-/
module

public import Mathri.Hypot.F64.CR.Root
public import Mathri.Hypot.F64.CR.Pick
public import Mathri.Hypot.F64.CR.Test

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `ulp(c)/2` for a normal `c`, from its word. -/
def halfUlpW (wc : BitVec 64) : BitVec 64 := ((wc >>> 52) - 53#64) <<< 52

/-- The cold path, `lo < hi`. -/
def hkHard (X Y lo hi : Binary64) : Binary64 :=
  if (hardD (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo))).toNat < (1#64).toNat then
    lo + ExecFloat.Binary.ofNatBits (halfUlpW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo))).toNat
  else if (hardD (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo))).toNat <
        (0x8000000000000000#64).toNat then hi
  else lo

/-- The kernel. -/
def hkF (nf : Bool) (X Y : Binary64) : Binary64 :=
  if decide (rLo nf X Y < rHi nf X Y) = true then hkHard X Y (rLo nf X Y) (rHi nf X Y) else rLo nf X Y

set_option maxRecDepth 8000 in
/-- A positive normal value from its word. -/
theorem word_of {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) :
    ExecFloat.Binary.toNatBits a < 2 ^ 63 ∧ 1 ≤ ExecFloat.Binary.toNatBits a / 2 ^ 52 ∧
      val a = ((ExecFloat.Binary.toNatBits a % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits a / 2 ^ 52 : ℕ) : ℤ) - 1075) ∧
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits a / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val a ∧
      val a < 2 ^ (((ExecFloat.Binary.toNatBits a / 2 ^ 52 : ℕ) : ℤ) - 1022) := by
  obtain ⟨h63, h52, hv⟩ := pos_word fa ha
  have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits a)
  rw [← hv] at hb
  refine ⟨h63, Nat.one_le_iff_ne_zero.2 (fun h => by
    rw [Nat.div_eq_zero_iff_lt (by norm_num)] at h; omega), ?_, hb.1, hb.2⟩
  rw [hv, wordAbs, Nat.add_comm (2 ^ 52)]

set_option maxRecDepth 8000 in
/-- `q = 2^(fc - 1076)` from the word of `c`. -/
theorem halfUlp_val {n : ℕ} (hn : n < 2 ^ 63) (h54 : 54 ≤ n / 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (halfUlpW (BitVec.ofNat 64 n)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (halfUlpW (BitVec.ofNat 64 n)).toNat : Binary64) =
        2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1076) := by
  have hw : (halfUlpW (BitVec.ofNat 64 n)).toNat = (n / 2 ^ 52 - 53) * 2 ^ 52 := by
    rw [halfUlpW, BitVec.toNat_shiftLeft, BitVec.toNat_sub, fld_toNat n (by omega),
      show (53#64).toNat = 53 by norm_num, Nat.shiftLeft_eq]
    have : n / 2 ^ 52 < 2 ^ 11 := by omega
    rw [show (2 ^ 64 - 53 + n / 2 ^ 52) % 2 ^ 64 = n / 2 ^ 52 - 53 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hw]
  have hlt : (n / 2 ^ 52 - 53) * 2 ^ 52 < 2 ^ 64 := by omega
  have ht := toNatBits_ofNatBits_lt _ hlt
  have hf : Fin64 (ExecFloat.Binary.ofNatBits ((n / 2 ^ 52 - 53) * 2 ^ 52) : Binary64) := by
    unfold Fin64
    rw [fin_iff_word64, ht]
    omega
  refine ⟨hf, ?_⟩
  generalize hW : (n / 2 ^ 52 - 53) * 2 ^ 52 = W at hf ht hlt
  have h1 : W < 2 ^ 63 := by omega
  have h2 : W % 2 ^ 52 = 0 := by omega
  have h3 : W / 2 ^ 52 = n / 2 ^ 52 - 53 := by omega
  have h4 : 53 ≤ n / 2 ^ 52 := by omega
  have hv := val_word hf (by rw [ht, Nat.mod_eq_of_lt h1]; omega)
  rw [hv, ht, ite_eq_left h1, one_mul, Nat.mod_eq_of_lt h1, wordAbs, h2, h3, add_zero,
    show (((2 ^ 52 : ℕ)) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  rw [show (52 : ℤ) + (((n / 2 ^ 52 - 53 : ℕ) : ℤ) - 1075) = ((n / 2 ^ 52 : ℕ) : ℤ) - 1076 by
    rw [Nat.cast_sub h4]; ring]

set_option maxRecDepth 8000 in
/-- **The bound on `D`**: `|D|·2^(2fy-2152) ≤ 362·2^-106·X²` with `X < 2^(fx-1022)`. -/
theorem d_bound {D : ℤ} {X : ℝ} {fx fy : ℕ} (hde : fx - fy ≤ 26)
    (hX : X < 2 ^ ((fx : ℤ) - 1022)) (hX0 : 0 ≤ X)
    (hD : |(D : ℝ)| * 2 ^ (2 * (fy : ℤ) - 2152) ≤ 362 / 2 ^ 106 * X ^ 2) : |D| < 2 ^ 63 := by
  have hA := two_zpow_pos (2 * (fy : ℤ) - 2152)
  have hX2 : X ^ 2 < 2 ^ (2 * (fx : ℤ) - 2044) := by
    rw [show 2 * (fx : ℤ) - 2044 = ((fx : ℤ) - 1022) * 2 by ring, zpow_mul, zpow_two, sq]
    exact mul_self_lt_mul_self hX0 hX
  have hE : (2 : ℝ) ^ (2 * (fx : ℤ) - 2044) ≤ 2 ^ (52 : ℤ) * 2 ^ 108 * 2 ^ (2 * (fy : ℤ) - 2152) := by
    rw [show (2 : ℝ) ^ 108 = 2 ^ (108 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have key : |(D : ℝ)| * 2 ^ (2 * (fy : ℤ) - 2152) <
      (2 : ℝ) ^ 63 * 2 ^ (2 * (fy : ℤ) - 2152) := by
    calc |(D : ℝ)| * 2 ^ (2 * (fy : ℤ) - 2152) ≤ 362 / 2 ^ 106 * X ^ 2 := hD
      _ ≤ 362 / 2 ^ 106 * 2 ^ (2 * (fx : ℤ) - 2044) := by
          exact mul_le_mul_of_nonneg_left hX2.le (by norm_num)
      _ ≤ 362 / 2 ^ 106 * (2 ^ (52 : ℤ) * 2 ^ 108 * 2 ^ (2 * (fy : ℤ) - 2152)) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
      _ < (2 : ℝ) ^ 63 * 2 ^ (2 * (fy : ℤ) - 2152) := by
          rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
          generalize (2 : ℝ) ^ (2 * (fy : ℤ) - 2152) = A at hA ⊢
          nlinarith only [hA]
  have := lt_of_mul_lt_mul_right key hA.le
  rw [← Int.cast_abs] at this
  exact_mod_cast this

/-- The sign of `D` places `h` against the midpoint. -/
theorem sign_pick {h m D A : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ m) (hA : 0 < A)
    (hid : h ^ 2 - m ^ 2 = D * A) :
    (D = 0 → h = m) ∧ (0 < D → m < h) ∧ (D < 0 → h < m) := by
  refine ⟨fun hD => ?_, fun hD => ?_, fun hD => ?_⟩
  · rw [hD, zero_mul, sub_eq_zero] at hid
    exact (pow_left_inj₀ hh hm (by norm_num)).1 hid
  · have : m ^ 2 < h ^ 2 := by nlinarith only [hid, mul_pos hD hA]
    exact (pow_lt_pow_iff_left₀ hm hh (by norm_num)).1 this
  · have : h ^ 2 < m ^ 2 := by nlinarith only [hid, mul_pos (neg_pos.2 hD) hA]
    exact (pow_lt_pow_iff_left₀ hh hm (by norm_num)).1 this

/-- `|h² - m²| ≤ 362·2^-106·X²` for `h, m` in `[lr, hr]`, an interval of width `90·2^-106·h`. -/
theorem mid_sq {h m lr hr X : ℝ} (hh : 0 < h) (hl : lr ≤ h) (hhr : h ≤ hr) (hlm : lr ≤ m)
    (hmr : m ≤ hr) (hw : hr - lr ≤ 90 / 2 ^ 106 * h) (hX : h ^ 2 ≤ 2 * X ^ 2) :
    |h ^ 2 - m ^ 2| ≤ 362 / 2 ^ 106 * X ^ 2 := by
  have h1 : |h - m| ≤ 90 / 2 ^ 106 * h := by
    rw [abs_le]; constructor <;> linarith only [hl, hhr, hlm, hmr, hw]
  have h2 : 0 ≤ h + m := by linarith only [hh, hl, hlm, hmr, hw, hhr]
  have h3 : h + m ≤ 201 / 100 * h := by linarith only [hh, hmr, hl, hw]
  rw [show h ^ 2 - m ^ 2 = (h - m) * (h + m) by ring, abs_mul, abs_of_nonneg h2]
  have := mul_le_mul h1 h3 h2 (by positivity)
  have h4 : 90 / 2 ^ 106 * h * (201 / 100 * h) ≤ 181 / 2 ^ 106 * h ^ 2 := by
    rw [sq]; nlinarith only [mul_pos hh hh]
  linarith only [this, h4, hX]

end Mathri.Hypot.F64
