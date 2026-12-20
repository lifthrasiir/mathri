/-
The integer path of the binary64 `erf` on `|x| < 2^-30` (`Mathri.Erf.e64Tiny`): the significand `mm`
of `x` times `C = round(2/√π·2^63)` in 64-bit halves gives `T ≈ mm·C/2^53` (within 3), whose rounding
to 53 bits is the significand of the result. Within an ulp of `erf x` (`e64Tiny_spec`), in every
mode since it uses no floating-point operation.
-/
module

public import Mathri.Erf.F64.Fn
public import Mathri.F64.EFT
public import FloatLib.Numerics.SpecialFunctions.Erf
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics

/-- `C = round(2/√π·2^63)`. -/
def tC : ℕ := 0x906eba8214db688d

/-- `tinyT` on naturals. -/
def tT (mm : ℕ) : ℕ :=
  32 * (mm / 2 ^ 26 * 0x906eba82) + mm / 2 ^ 26 * 0x14db688d / 2 ^ 27 +
    mm % 2 ^ 26 * 0x906eba82 / 2 ^ 21 + mm % 2 ^ 26 * 0x14db688d / 2 ^ 53

private theorem tn_mul (a b : BitVec 64) : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 :=
  BitVec.toNat_mul a b
private theorem tn_add (a b : BitVec 64) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 :=
  BitVec.toNat_add a b
private theorem tn_shl (a : BitVec 64) (n : ℕ) : (a <<< n).toNat = a.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
private theorem tn_shr (a : BitVec 64) (n : ℕ) : (a >>> n).toNat = a.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem tinyT_toNat (mm : BitVec 64) (h : mm.toNat < 2 ^ 53) : (tinyT mm).toNat = tT mm.toNat := by
  unfold tinyT tC1 tC0 tT
  have hand : mm.toNat &&& 67108863 = mm.toNat % 67108864 := by
    have := Nat.and_two_pow_sub_one_eq_mod mm.toNat 26; simpa using this
  simp only [tn_add, tn_mul, tn_shl, tn_shr, BitVec.toNat_and, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod, hand]
  have ha : mm.toNat / 67108864 < 2 ^ 27 := by omega
  have hb : mm.toNat % 67108864 < 2 ^ 26 := by omega
  generalize mm.toNat / 67108864 = a at *
  generalize mm.toNat % 67108864 = b at *
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  omega

theorem tT_bounds (mm : ℕ) : 2 ^ 53 * tT mm ≤ mm * tC ∧ mm * tC < 2 ^ 53 * (tT mm + 3) := by
  unfold tT tC
  have e : mm = mm / 2 ^ 26 * 2 ^ 26 + mm % 2 ^ 26 := (Nat.div_add_mod' mm _).symm
  generalize mm / 2 ^ 26 = a at *
  generalize mm % 2 ^ 26 = b at *
  subst e
  omega

theorem tT_lt {mm : ℕ} (h : mm < 2 ^ 53) : tT mm < tC := by
  have := (tT_bounds mm).1
  have : mm * tC < 2 ^ 53 * tC := Nat.mul_lt_mul_of_pos_right h (by unfold tC; norm_num)
  omega

/-- The fields of the integer path. -/
def tyE (w : ℕ) : ℕ := w / 2 ^ 52 % 2048
def tyM (w : ℕ) : ℕ := if tyE w = 0 then w % 2 ^ 52 else w % 2 ^ 52 + 2 ^ 52
def tyJ (w : ℕ) : ℕ := tT (tyM w) / 2 ^ 63
def tyN (w : ℕ) : ℕ := (tT (tyM w) + 2 ^ (9 + tyJ w)) / 2 ^ (10 + tyJ w)
def tyX (w : ℕ) : ℕ := if tyE w = 0 then tyJ w else tyE w - 1 + tyJ w

theorem tyM_lt (w : ℕ) : tyM w < 2 ^ 53 := by unfold tyM; split_ifs <;> omega

theorem tyJ_le (w : ℕ) : tyJ w ≤ 1 := by
  have := tT_lt (tyM_lt w); unfold tyJ; unfold tC at this; omega

private theorem sign_toNat (u : BitVec 64) :
    (u &&& 0x8000000000000000#64).toNat = u.toNat / 2 ^ 63 * 2 ^ 63 := by
  have h := sp64_sign_mask u.toNat u.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have hw := u.isLt
  rw [h]; split_ifs with h1
  · simp only [BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_ofNat]; omega

private theorem frac_toNat (u : BitVec 64) : (u &&& 0xfffffffffffff#64).toNat = u.toNat % 2 ^ 52 := by
  have hand : u.toNat &&& 4503599627370495 = u.toNat % 4503599627370496 := by
    have := Nat.and_two_pow_sub_one_eq_mod u.toNat 52; simpa using this
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simpa using hand

theorem tinyWord_toNat (u : BitVec 64) :
    (tinyWord u).toNat = ((u.toNat / 2 ^ 63 * 2 ^ 63 + tyX u.toNat * 2 ^ 52 + tyN u.toNat) % 2 ^ 64) := by
  have hw := u.isLt
  have hE : ((u >>> 52) &&& 0x7ff#64).toNat = tyE u.toNat := by
    have hand : u.toNat / 2 ^ 52 &&& 2047 = u.toNat / 2 ^ 52 % 2048 := by
      have := Nat.and_two_pow_sub_one_eq_mod (u.toNat / 2 ^ 52) 11; simpa using this
    simp only [BitVec.toNat_and, tn_shr, BitVec.toNat_ofNat]
    simp only [Nat.reducePow, Nat.reduceMod]
    unfold tyE; simpa using hand
  have hmm : (if (u >>> 52) &&& 0x7ff#64 = 0#64 then u &&& 0xfffffffffffff#64
      else (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = tyM u.toNat := by
    unfold tyM
    by_cases h0 : tyE u.toNat = 0
    · have : (u >>> 52) &&& 0x7ff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hE, h0]; rfl)
      rw [ite_eq_left this, ite_eq_left h0, frac_toNat]
    · have : ¬ (u >>> 52) &&& 0x7ff#64 = 0#64 := fun e => h0 (by rw [← hE, e]; rfl)
      rw [ite_eq_right this, ite_eq_right h0, BitVec.toNat_or, frac_toNat]
      have : (0x10000000000000#64).toNat = 2 ^ 52 := rfl
      rw [this]
      have h52 : u.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
      exact Nat.or_two_pow_eq_add_of_lt h52
  unfold tinyWord
  dsimp only
  generalize (if (u >>> 52) &&& 0x7ff#64 = 0#64 then u &&& 0xfffffffffffff#64
      else (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) = mmB at hmm ⊢
  have hT := tinyT_toNat mmB (hmm ▸ tyM_lt _)
  rw [hmm] at hT
  generalize tinyT mmB = T at hT ⊢
  generalize (u >>> 52) &&& 0x7ff#64 = E at hE ⊢
  have hj : (T >>> 63).toNat = tyJ u.toNat := by rw [tn_shr, hT]; rfl
  generalize T >>> 63 = j at hj ⊢
  have hj1 := tyJ_le u.toNat
  have hTl : T.toNat < tC := hT ▸ tT_lt (tyM_lt _)
  have hX : (if E = 0#64 then j else E - 1#64 + j).toNat = tyX u.toNat := by
    unfold tyX
    by_cases h0 : tyE u.toNat = 0
    · have : E = 0#64 := BitVec.eq_of_toNat_eq (by rw [hE, h0]; rfl)
      rw [ite_eq_left this, ite_eq_left h0, hj]
    · have : ¬ E = 0#64 := fun e => h0 (by rw [← hE, e]; rfl)
      rw [ite_eq_right this, ite_eq_right h0, tn_add, BitVec.toNat_sub, hE, hj]
      have : tyE u.toNat < 2048 := by unfold tyE; omega
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  have hs1 : j.toNat % 64 = tyJ u.toNat := by omega
  have hs2 : (10#64 + j).toNat % 64 = 10 + tyJ u.toNat := by
    rw [tn_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [tn_add, tn_add, sign_toNat, tn_shl, hX, tn_shr, hs2, tn_add, tn_shl, hs1, hT]
  have h200 : (0x200#64).toNat = 2 ^ 9 := rfl
  rw [h200]
  unfold tyN
  have hT2 : tT (tyM u.toNat) < tC := hT ▸ hTl
  unfold tC at hT2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj1 with h | h <;> rw [h] <;> norm_num <;> omega

/-! ## The rounding of `T` -/

set_option exponentiation.threshold 2000

private theorem pow_e (j : ℕ) (e : ℤ) (k : ℕ) : ((2 : ℝ) ^ (k + j)) * 2 ^ e = 2 ^ ((k : ℤ) + j + e) := by
  rw [zpow_add₀ two_ne_zero, ← zpow_natCast]; push_cast; ring_nf

/-- The rounding of `T` to `N` keeps within an ulp of `y`, `T·2^e` within `8·2^e` of `y`. -/
theorem tiny_round {T N j : ℕ} (e : ℤ) {y : ℝ} (hj : j ≤ 1)
    (hN1 : 2 ^ (10 + j) * N ≤ T + 2 ^ (9 + j)) (hN2 : T + 2 ^ (9 + j) < 2 ^ (10 + j) * (N + 1))
    (hy : |y - T * 2 ^ e| ≤ 8 * 2 ^ e)
    (hcase : (e = -1084 ∧ j = 0) ∨ 2 ^ (62 + j) ≤ T) :
    |(N : ℝ) * 2 ^ (10 + j) * 2 ^ e - y| ≤ ulp y := by
  have he : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have hR : |(N : ℝ) * 2 ^ (10 + j) - T| ≤ 2 ^ (9 + j) := by
    have h1 : ((2 ^ (10 + j) * N : ℕ) : ℝ) ≤ ((T + 2 ^ (9 + j) : ℕ) : ℝ) := by exact_mod_cast hN1
    have h2 : ((T + 2 ^ (9 + j) : ℕ) : ℝ) + 1 ≤ ((2 ^ (10 + j) * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN2
    push_cast at h1 h2
    have h3 : (2 : ℝ) ^ (10 + j) = 2 * 2 ^ (9 + j) := by rw [show 10 + j = (9 + j) + 1 by ring, pow_succ]; ring
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3]
  have key : |(N : ℝ) * 2 ^ (10 + j) * 2 ^ e - y| ≤ (2 ^ (9 + j) + 8) * 2 ^ e := by
    have e1 : (N : ℝ) * 2 ^ (10 + j) * 2 ^ e - y = ((N : ℝ) * 2 ^ (10 + j) - T) * 2 ^ e - (y - T * 2 ^ e) := by
      ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos he]
    have := mul_le_mul_of_nonneg_right hR he.le
    linarith only [this, hy]
  rcases hcase with ⟨rfl, rfl⟩ | hT
  · have : ((2 : ℝ) ^ (9 + 0) + 8) * 2 ^ (-1084 : ℤ) ≤ 2 ^ (-1074 : ℤ) := by norm_num
    exact key.trans (this.trans (ulp64_ge_min y))
  have hB : (512 : ℝ) ≤ 2 ^ (9 + j) := by
    calc (512 : ℝ) = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (9 + j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h10 : (2 : ℝ) ^ (10 + j) = 2 * 2 ^ (9 + j) := by
    rw [show 10 + j = (9 + j) + 1 by ring, pow_succ]; ring
  have h61 : (2 : ℝ) ^ (62 + j) = 2 * 2 ^ (61 + j) := by
    rw [show 62 + j = (61 + j) + 1 by ring, pow_succ]; ring
  have h52 : (2 : ℝ) ^ (61 + j) = 2 ^ 52 * 2 ^ (9 + j) := by
    rw [show 61 + j = 52 + (9 + j) by ring, pow_add]
  have hTr : (2 : ℝ) ^ (62 + j) ≤ T := by exact_mod_cast hT
  by_cases hbig : (2 : ℝ) ^ (62 + j) * 2 ^ e ≤ |y|
  · rw [pow_e j e 62] at hbig
    have hu := ulp_ge_pow hbig
    have : (2 : ℝ) ^ (((62 : ℕ) : ℤ) + j + e - 52) = 2 ^ (10 + j) * 2 ^ e := by
      rw [pow_e j e 10]; congr 1; ring
    rw [this] at hu
    refine key.trans (le_trans ?_ hu)
    rw [h10]
    have := mul_le_mul_of_nonneg_right hB he.le
    linarith only [this, he]
  · replace hbig := not_le.1 hbig
    have hy' := abs_le.1 hy
    have hya : y ≤ |y| := le_abs_self y
    have hlt : (T : ℝ) < 2 ^ (62 + j) + 8 := by
      by_contra hc; replace hc := not_lt.1 hc
      have := mul_le_mul_of_nonneg_right hc he.le
      linarith only [this, hy'.1, hbig, hya]
    have hlt' : T < 2 ^ (62 + j) + 8 := by exact_mod_cast hlt
    have hN : N = 2 ^ 52 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl <;> norm_num at hN1 hN2 hT hlt' <;> omega
    subst hN
    have hlo : (2 : ℝ) ^ (61 + j) * 2 ^ e ≤ |y| := by
      have h8 : (8 : ℝ) ≤ 2 ^ (61 + j) := by rw [h52]; linarith only [hB]
      have p1 := mul_le_mul_of_nonneg_right h8 he.le
      have p2 := mul_le_mul_of_nonneg_right hTr he.le
      have e61 : (2 : ℝ) ^ (62 + j) * 2 ^ e = 2 * (2 ^ (61 + j) * 2 ^ e) := by rw [h61]; ring
      linarith only [p1, p2, e61, hy'.1, hya]
    rw [pow_e j e 61] at hlo
    have hu := ulp_ge_pow hlo
    have : (2 : ℝ) ^ (((61 : ℕ) : ℤ) + j + e - 52) = 2 ^ (9 + j) * 2 ^ e := by
      rw [pow_e j e 9]; congr 1; ring
    rw [this] at hu
    refine le_trans ?_ hu
    have e1 : ((2 ^ 52 : ℕ) : ℝ) * 2 ^ (10 + j) * 2 ^ e - y =
        ((2 : ℝ) ^ (62 + j) - T) * 2 ^ e - (y - T * 2 ^ e) := by
      push_cast; rw [show 62 + j = 52 + (10 + j) by ring, pow_add]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos he, abs_of_nonpos (by linarith only [hTr])]
    have p1 := mul_le_mul_of_nonneg_right hlt.le he.le
    have p2 := mul_le_mul_of_nonneg_right hB he.le
    linarith only [p1, p2, hy, he]

/-! ## The fields -/

theorem tiny_nat {w : ℕ} (ha : w % 2 ^ 63 < 0x3e10000000000000) :
    tyN w ≤ 2 ^ 53 ∧ tyX w + 2 < 2047 ∧ (tyX w = 0 ∨ 2 ^ 52 ≤ tyN w) ∧
      2 ^ (10 + tyJ w) * tyN w ≤ tT (tyM w) + 2 ^ (9 + tyJ w) ∧
      tT (tyM w) + 2 ^ (9 + tyJ w) < 2 ^ (10 + tyJ w) * (tyN w + 1) ∧
      ((tyE w = 0 ∧ tyJ w = 0) ∨ (tyE w ≠ 0 ∧ 2 ^ (62 + tyJ w) ≤ tT (tyM w))) ∧
      tyE w ≤ 992 := by
  have hb := tT_bounds (tyM w)
  have hl := tT_lt (tyM_lt w)
  have hj := tyJ_le w
  have hE : tyE w ≤ 992 := by unfold tyE; omega
  unfold tyN tyX
  unfold tyJ at *
  unfold tyM at *
  unfold tC at hb hl
  generalize tyE w = E at *
  by_cases h0 : E = 0
  · subst h0
    simp only [ite_true] at *
    generalize tT (w % 2 ^ 52) = T at *
    have : T < 2 ^ 63 := by omega
    have hj0 : T / 2 ^ 63 = 0 := by omega
    rw [hj0]; norm_num
    omega
  · simp only [h0, ite_false] at hb hl hj ⊢
    have hm : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    generalize tT (w % 2 ^ 52 + 2 ^ 52) = T at *
    generalize w % 2 ^ 52 = m at *
    have hT62 : 2 ^ 62 ≤ T := by omega
    clear ha hb hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with h | h <;> rw [h] <;> norm_num <;> omega

/-! ## `erf` near zero -/

theorem k0_le : 2 / √Real.pi ≤ 3 / 2 := by
  have hp : (16 : ℝ) / 9 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hs : (4 : ℝ) / 3 ≤ √Real.pi := by
    rw [show (4 : ℝ) / 3 = √((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith only [hp])
  rw [div_le_iff₀ (by positivity)]; linarith only [hs]

theorem erf_lin {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 2 ^ (-30 : ℤ)) :
    |erf a - 2 / √Real.pi * a| ≤ a * (1 / 2 ^ 61) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hs := erf_div_series ha 1
  have hT : pv (erfT 1) (a ^ 2) = 1 := by simp [erfT, pv]
  rw [hT] at hs
  norm_num at hs
  have hk0 : 0 < 2 / √Real.pi := by positivity
  have e : erf a - 2 / √Real.pi * a =
      2 / √Real.pi * a * ((∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1) := by
    unfold erf; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have ha2 : a ^ 2 ≤ 1 / 2 ^ 60 := by
    have : a ^ 2 ≤ (2 ^ (-30 : ℤ)) ^ 2 := pow_le_pow_left₀ ha.le h1 2
    refine this.trans (le_of_eq ?_); norm_num
  have := k0_le
  calc 2 / √Real.pi * a * |(∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1|
      ≤ 3 / 2 * a * (a ^ 2 / 3) := by gcongr
    _ ≤ a * (1 / 2 ^ 61) := by
      have := mul_le_mul_of_nonneg_left ha2 ha.le
      linarith only [this]

set_option maxRecDepth 100000 in
private theorem k0_encl : ((erfK0Encl 80).lo : ℝ) ≥ tC / 2 ^ 63 - 1 / 2 ^ 63 ∧
    ((erfK0Encl 80).hi : ℝ) ≤ tC / 2 ^ 63 + 1 / 2 ^ 63 := by
  have h : (tC : ℚ) / 2 ^ 63 - 1 / 2 ^ 63 ≤ (erfK0Encl 80).lo ∧
      (erfK0Encl 80).hi ≤ (tC : ℚ) / 2 ^ 63 + 1 / 2 ^ 63 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem k0_close : |2 / √Real.pi - tC / 2 ^ 63| ≤ 1 / 2 ^ 63 := by
  have h := erfK0Encl_contains 80
  have := k0_encl
  unfold RationalInterval.Contains at h
  rw [abs_le]; constructor <;> linarith only [h.1, h.2, this.1, this.2]

theorem tiny_y {mm : ℕ} (hmm : mm < 2 ^ 53) (e : ℤ)
    (hx : (mm : ℝ) * 2 ^ 10 * 2 ^ e ≤ 2 ^ (-30 : ℤ)) :
    |erf ((mm : ℝ) * 2 ^ 10 * 2 ^ e) - tT mm * 2 ^ e| ≤ 8 * 2 ^ e := by
  have hE : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  set E : ℝ := 2 ^ e with hEd
  clear_value E
  have ha : 0 ≤ (mm : ℝ) * 2 ^ 10 * E := by positivity
  have h1 := erf_lin ha hx
  have h2 : |2 / √Real.pi * ((mm : ℝ) * 2 ^ 10 * E) - tC / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E)| ≤
      1 / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right k0_close ha
  have hb := tT_bounds mm
  have hb1 : (2 : ℝ) ^ 53 * (tT mm : ℝ) ≤ mm * tC := by exact_mod_cast hb.1
  have hb2 : (mm : ℝ) * tC ≤ 2 ^ 53 * ((tT mm : ℝ) + 3) := by exact_mod_cast hb.2.le
  have h3 : |tC / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E) - tT mm * E| ≤ 3 * E := by
    have e1 : tC / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E) - tT mm * E = ((mm : ℝ) * tC / 2 ^ 53 - tT mm) * E := by
      ring
    rw [e1, abs_mul, abs_of_pos hE]
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    rw [abs_le]; constructor <;> linarith only [hb1, hb2]
  have hm : (mm : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hmm.le
  have hmE : (mm : ℝ) * E ≤ 2 ^ 53 * E := mul_le_mul_of_nonneg_right hm hE.le
  have t1 := abs_sub_le (erf ((mm : ℝ) * 2 ^ 10 * E)) (2 / √Real.pi * ((mm : ℝ) * 2 ^ 10 * E))
    (tT mm * E)
  have t2 := abs_sub_le (2 / √Real.pi * ((mm : ℝ) * 2 ^ 10 * E))
    (tC / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E)) (tT mm * E)
  have s1 : |erf ((mm : ℝ) * 2 ^ 10 * E) - tT mm * E| ≤
      (mm : ℝ) * 2 ^ 10 * E * (1 / 2 ^ 61) + (1 / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E) + 3 * E) :=
    le_trans t1 (add_le_add h1 (le_trans t2 (add_le_add h2 h3)))
  have s2 : (mm : ℝ) * 2 ^ 10 * E * (1 / 2 ^ 61) + 1 / 2 ^ 63 * ((mm : ℝ) * 2 ^ 10 * E) =
      (mm * E) * (5 / 2 ^ 53) := by ring
  have s3 : (mm * E) * (5 / 2 ^ 53) ≤ 2 ^ 53 * E * (5 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_right hmE (by norm_num)
  refine s1.trans ?_
  linarith only [s2, s3]

/-! ## The integer path -/

theorem e64Tiny_spec {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64) :
    Fin64 (e64Tiny x) ∧ |val (e64Tiny x) - erf (val x)| ≤ ulp (erf (val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw : w < 2 ^ 64 := toNatBits_lt64 x
  unfold wTiny64 at ht
  obtain ⟨hN, hX, hXN, hN1, hN2, hc, hE⟩ := tiny_nat ht
  have hword : (tinyWord (bits64 x)).toNat =
      (if w / 2 ^ 63 = 1 then 2 ^ 63 else 0) + tyX w * 2 ^ 52 + tyN w := by
    rw [tinyWord_toNat, sp64_bits, ← hwd]
    have : w / 2 ^ 63 ≤ 1 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · rw [h]; ring
    · rw [show w / 2 ^ 63 = 0 by omega]; ring
  unfold e64Tiny
  rw [hword]
  obtain ⟨hf, hv⟩ := val_ofNatBits_grid (w / 2 ^ 63 = 1) (tyX w) (tyN w) hN hX hXN
  simp only [decide_eq_true_eq] at hf hv
  refine ⟨hf, ?_⟩
  rw [hv]
  -- the input as `σ·mm·2^10·2^e`
  set E1 : ℕ := if tyE w = 0 then 1 else tyE w with hE1
  set e : ℤ := (E1 : ℤ) - 1085 with he
  set σ : ℝ := if w / 2 ^ 63 = 1 then -1 else 1 with hσ
  have hσ2 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hp : ∀ k : ℤ, (2 : ℝ) ^ (k + e) = 2 ^ k * 2 ^ e := fun k => zpow_add₀ two_ne_zero _ _
  have hxv : val x = σ * ((tyM w : ℝ) * 2 ^ 10 * 2 ^ e) := by
    by_cases h0 : tyE w = 0
    · have hv' := val_of_word_sub x (by rw [← hwd]; exact h0)
      rw [← hwd] at hv'
      rw [hv']
      have hm : tyM w = w % 2 ^ 52 := by unfold tyM; rw [ite_eq_left h0]
      have he' : e = -1084 := by rw [he, hE1, ite_eq_left h0]; norm_num
      rw [← hσ, hm, he']; norm_num; ring
    · have hv' := val_of_word x hx (by rw [← hwd]; exact h0)
      rw [← hwd] at hv'
      rw [hv']
      have hm : tyM w = 2 ^ 52 + w % 2 ^ 52 := by unfold tyM; rw [ite_eq_right h0]; ring
      have he' : (2 : ℝ) ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) = 2 ^ (10 : ℤ) * 2 ^ e := by
        rw [← hp]; congr 1; rw [he, hE1, ite_eq_right h0]; unfold tyE; ring
      rw [← hσ, hm, he']; push_cast; ring
  have hres : (σ * (tyN w : ℝ) * 2 ^ ((tyX w : ℤ) - 1074)) =
      σ * ((tyN w : ℝ) * 2 ^ (10 + tyJ w) * 2 ^ e) := by
    have : (tyX w : ℤ) - 1074 = ((10 + tyJ w : ℕ) : ℤ) + e := by
      rw [he, hE1]; unfold tyX; split_ifs with h0 <;> push_cast <;> omega
    rw [this, hp, zpow_natCast]; ring
  rw [hres, hxv]
  -- the sign
  have hodd : erf (σ * ((tyM w : ℝ) * 2 ^ 10 * 2 ^ e)) = σ * erf ((tyM w : ℝ) * 2 ^ 10 * 2 ^ e) := by
    rw [hσ]; split_ifs
    · rw [neg_one_mul, erf_neg, neg_one_mul]
    · rw [one_mul, one_mul]
  have hulp : ulp (σ * erf ((tyM w : ℝ) * 2 ^ 10 * 2 ^ e)) = ulp (erf ((tyM w : ℝ) * 2 ^ 10 * 2 ^ e)) := by
    rw [hσ]; split_ifs
    · rw [neg_one_mul, ulp_neg]
    · rw [one_mul]
  rw [hodd, hulp, ← mul_sub, abs_mul, hσ2, one_mul]
  -- the bound
  have hE9 : E1 ≤ 992 := by rw [hE1]; split_ifs <;> omega
  have hx30 : (tyM w : ℝ) * 2 ^ 10 * 2 ^ e ≤ 2 ^ (-30 : ℤ) := by
    have hm : (tyM w : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (tyM_lt w).le
    have he2 : (2 : ℝ) ^ e ≤ 2 ^ (-93 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by rw [he]; omega)
    calc (tyM w : ℝ) * 2 ^ 10 * 2 ^ e ≤ 2 ^ 53 * 2 ^ 10 * 2 ^ (-93 : ℤ) := by gcongr
      _ = 2 ^ (-30 : ℤ) := by norm_num
  have hy := tiny_y (tyM_lt w) e hx30
  refine tiny_round e (tyJ_le w) hN1 hN2 hy ?_
  rcases hc with ⟨h0, hj0⟩ | ⟨-, hT⟩
  · left; refine ⟨?_, hj0⟩; rw [he, hE1, ite_eq_left h0]; norm_num
  · right; exact hT

end Mathri.Erf
