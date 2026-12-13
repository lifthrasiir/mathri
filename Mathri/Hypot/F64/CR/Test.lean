/-
The exact midpoint test of the correctly rounded binary64 `hypot`. For positive normal `X ≥ Y` and
`c` with exponent fields `fy ≤ fx ≤ fc ≤ fx + 1`, `fx - fy < 32`, and significands (hidden bit
included) `xi`, `yi`, `ci`, the midpoint `m = c + ulp(c)/2` satisfies

    X² + Y² - m² = D·2^(2fy - 2152),   D = (4xi² - ((2ci + 1)·2^(fc-fx))²)·4^(fx-fy) + 4yi²

(`d_real`). The kernel computes `D` modulo `2^64` from the words (`hardD`, `hardD_eq`); when
`|D| < 2^63` its zero test and sign test read off `D` (`dsign`). With `2ci + k` for `2ci + 1`, the
same holds for `c + k·ulp(c)/2` (`hardDk`, `d_realk`): the interval version takes `k = 0`, `c`
itself.
-/
module

public import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats

/-- The significand of a normal word, its hidden bit included. -/
def sigW (w : BitVec 64) : BitVec 64 := (w &&& 0x000fffffffffffff#64) + 0x0010000000000000#64

/-- The shift of `D` by `4^(fx - fy)`: `2·((fx - fy) mod 32)`. -/
def hardSh (wX wY : BitVec 64) : BitVec 64 := (((wX >>> 52) - (wY >>> 52)) &&& 31#64) <<< 1

/-- `D` modulo `2^64` at `c + k·ulp(c)/2`, from the words of `X`, `Y` and `c`. -/
def hardDk (k wX wY wc : BitVec 64) : BitVec 64 :=
  ((4#64 * sigW wX * sigW wX -
      (sigW wc + sigW wc + k) * ((wc >>> 52) - (wX >>> 52) + 1#64) *
        ((sigW wc + sigW wc + k) * ((wc >>> 52) - (wX >>> 52) + 1#64))) <<<
      ((hardSh wX wY).toNat % 64)) +
  4#64 * sigW wY * sigW wY

/-- `D` modulo `2^64` at the midpoint. -/
def hardD (wX wY wc : BitVec 64) : BitVec 64 := hardDk 1#64 wX wY wc

theorem sigW_toNat (w : ℕ) (hw : w < 2 ^ 64) :
    (sigW (BitVec.ofNat 64 w)).toNat = w % 2 ^ 52 + 2 ^ 52 := by
  have hm : (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 := by norm_num
  have hb : (0x0010000000000000#64).toNat = 2 ^ 52 := by norm_num
  rw [sigW, BitVec.toNat_add, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, hb,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  omega

theorem fld_toNat (w : ℕ) (hw : w < 2 ^ 64) : (BitVec.ofNat 64 w >>> 52).toNat = w / 2 ^ 52 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]

/-- **The words compute `D` modulo `2^64`.** -/
theorem hardDk_eq {k wX wY wc : BitVec 64} {kk fx fy fc xi yi ci : ℕ} (hk : k.toNat = kk)
    (hx : (sigW wX).toNat = xi) (hy : (sigW wY).toNat = yi) (hc : (sigW wc).toNat = ci)
    (gx : (wX >>> 52).toNat = fx) (gy : (wY >>> 52).toNat = fy) (gc : (wc >>> 52).toNat = fc)
    (hyx : fy ≤ fx) (hde : fx - fy < 32) (hxc : fx ≤ fc) :
    hardDk k wX wY wc = ((((4 * (xi : ℤ) ^ 2 - ((2 * ci + kk) * ((fc - fx : ℕ) + 1)) ^ 2) *
      4 ^ (fx - fy) + 4 * (yi : ℤ) ^ 2 : ℤ)) : BitVec 64) := by
  have cast_of : ∀ (b : BitVec 64) (n : ℕ), b.toNat = n → b = ((n : ℤ) : BitVec 64) := by
    intro b n h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_intCast, h]
    have := b.isLt
    omega
  have hfx : fx < 2 ^ 64 := gx ▸ (wX >>> 52).isLt
  have hfc : fc < 2 ^ 64 := gc ▸ (wc >>> 52).isLt
  have e1 := cast_of _ _ hx
  have e2 := cast_of _ _ hy
  have e3 := cast_of _ _ hc
  have e0 := cast_of _ _ hk
  have e4 : (wc >>> 52) - (wX >>> 52) = (((fc - fx : ℕ) : ℤ) : BitVec 64) := by
    apply cast_of
    rw [BitVec.toNat_sub, gx, gc]
    omega
  have h4 : 4 ^ (fx - fy) < 2 ^ 64 :=
    calc 4 ^ (fx - fy) < 4 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hde
      _ = 2 ^ 64 := by norm_num
  have hsh : (hardSh wX wY).toNat % 64 = 2 * (fx - fy) := by
    rw [hardSh, BitVec.toNat_shiftLeft, BitVec.toNat_and, show (31#64).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub, gx, gy, Nat.shiftLeft_eq]
    omega
  have e5 : ∀ x : BitVec 64, x <<< ((hardSh wX wY).toNat % 64) =
      x * ((((4 : ℕ) ^ (fx - fy) : ℕ) : ℤ) : BitVec 64) := fun x => by
    rw [← cast_of (BitVec.ofNat 64 (4 ^ (fx - fy))) _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]), hsh]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4,
      Nat.shiftLeft_eq, pow_mul]
    norm_num
  unfold hardDk
  rw [e5, e4, e1, e2, e3, e0]
  push_cast
  simp only [show (1#64) = (1 : BitVec 64) from rfl, show (2#64) = (2 : BitVec 64) from rfl,
    show (4#64) = (4 : BitVec 64) from rfl]
  ring

/-- **The words compute `D` modulo `2^64`**, at the midpoint. -/
theorem hardD_eq {wX wY wc : BitVec 64} {fx fy fc xi yi ci : ℕ}
    (hx : (sigW wX).toNat = xi) (hy : (sigW wY).toNat = yi) (hc : (sigW wc).toNat = ci)
    (gx : (wX >>> 52).toNat = fx) (gy : (wY >>> 52).toNat = fy) (gc : (wc >>> 52).toNat = fc)
    (hyx : fy ≤ fx) (hde : fx - fy < 32) (hxc : fx ≤ fc) :
    hardD wX wY wc = ((((4 * (xi : ℤ) ^ 2 - ((2 * ci + 1) * ((fc - fx : ℕ) + 1)) ^ 2) *
      4 ^ (fx - fy) + 4 * (yi : ℤ) ^ 2 : ℤ)) : BitVec 64) := by
  have := hardDk_eq (k := 1#64) (kk := 1) rfl hx hy hc gx gy gc hyx hde hxc
  rwa [Nat.cast_one] at this

/-- **The sign of `D`**, from its residue modulo `2^64`. -/
theorem dsign {D : ℤ} (hD : |D| < 2 ^ 63) :
    ((D : BitVec 64).toNat < (1#64).toNat ↔ D = 0) ∧
      ((D : BitVec 64).toNat < (0x8000000000000000#64).toNat ↔ 0 ≤ D) := by
  have h := abs_lt.1 hD
  have h1 : (1#64).toNat = 1 := by norm_num
  have h2 : (0x8000000000000000#64).toNat = 2 ^ 63 := by norm_num
  rw [BitVec.toNat_intCast, h1, h2]
  constructor <;> omega

/-- **The identity.** `m = c + k·2^(fc - 1076)` with `c = ci·2^(fc - 1075)`. -/
theorem d_realk (k xi yi ci fx fy fc : ℕ) (hyx : fy ≤ fx) (hxc : fx ≤ fc) (hc1 : fc ≤ fx + 1) :
    ((xi : ℝ) * 2 ^ ((fx : ℤ) - 1075)) ^ 2 + ((yi : ℝ) * 2 ^ ((fy : ℤ) - 1075)) ^ 2 -
        ((ci : ℝ) * 2 ^ ((fc : ℤ) - 1075) + k * 2 ^ ((fc : ℤ) - 1076)) ^ 2 =
      (((4 * (xi : ℤ) ^ 2 - ((2 * ci + k) * ((fc - fx : ℕ) + 1)) ^ 2) * 4 ^ (fx - fy) +
        4 * (yi : ℤ) ^ 2 : ℤ) : ℝ) * 2 ^ (2 * (fy : ℤ) - 2152) := by
  obtain ⟨de, rfl⟩ := Nat.exists_eq_add_of_le hyx
  set P := (2 : ℝ) ^ ((fy : ℤ) - 1076) with hPdef
  have hA : ∀ n k : ℕ, n = fy + k → (2 : ℝ) ^ ((n : ℤ) - 1075) = P * (2 * 2 ^ k) := by
    intro n k hn
    rw [hPdef, ← pow_succ', ← zpow_natCast, ← zpow_add₀ (by norm_num), hn]
    congr 1; push_cast; ring
  have hB : ∀ n k : ℕ, n = fy + k → (2 : ℝ) ^ ((n : ℤ) - 1076) = P * 2 ^ k := by
    intro n k hn
    rw [hPdef, ← zpow_natCast, ← zpow_add₀ (by norm_num), hn]
    congr 1; push_cast; ring
  have hQ : (2 : ℝ) ^ (2 * (fy : ℤ) - 2152) = P * P := by
    rw [hPdef, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have h4 : (4 : ℝ) ^ de = (2 ^ de) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hA (fy + de) de rfl, hA fy 0 (by ring), hQ, Nat.add_sub_cancel_left]
  rcases (show fc = fy + de ∨ fc = fy + de + 1 by omega) with rfl | rfl
  · rw [hA (fy + de) de rfl, hB (fy + de) de rfl, Nat.sub_self]
    push_cast
    rw [h4]; ring
  · rw [hA (fy + de + 1) (de + 1) (by ring), hB (fy + de + 1) (de + 1) (by ring),
      show fy + de + 1 - (fy + de) = 1 by omega]
    push_cast
    rw [h4]; ring

/-- **The identity** at the midpoint `m = c + 2^(fc - 1076)`. -/
theorem d_real (xi yi ci fx fy fc : ℕ) (hyx : fy ≤ fx) (hxc : fx ≤ fc) (hc1 : fc ≤ fx + 1) :
    ((xi : ℝ) * 2 ^ ((fx : ℤ) - 1075)) ^ 2 + ((yi : ℝ) * 2 ^ ((fy : ℤ) - 1075)) ^ 2 -
        ((ci : ℝ) * 2 ^ ((fc : ℤ) - 1075) + 2 ^ ((fc : ℤ) - 1076)) ^ 2 =
      (((4 * (xi : ℤ) ^ 2 - ((2 * ci + 1) * ((fc - fx : ℕ) + 1)) ^ 2) * 4 ^ (fx - fy) +
        4 * (yi : ℤ) ^ 2 : ℤ) : ℝ) * 2 ^ (2 * (fy : ℤ) - 2152) := by
  have := d_realk 1 xi yi ci fx fy fc hyx hxc hc1
  simpa only [Nat.cast_one, one_mul] using this

end Mathri.Hypot.F64
