/-
The values behind the exact path of the correctly rounded binary64 `pow`, for its soundness
(`Mathri.Pow.px_sound`):

* `px_word`: a finite binary64 is `±M·2^(E-1075)` with `M`, `E` from its word (`pxMn`, `pxEn`), and
  `pxXS`, `pxYS` keep `M·2^E` (`pxXS_spec`, `pxYS_spec`);
* `mx = 1`: `x = 2^e` with `e·y = -1075`, so `x^y = 2^-1075`, which rounds to `+0` (`px_caseA`);
* otherwise `y = n/2^kk`, `mx = r^(2^kk)` and `ex - 1075 = 2^kk·(q - c)`, so
  `x^y = r^n·2^((q - c)·n) = m·2^(eb-1075)`, a midpoint, which `px_round` rounds (`px_caseB`).
-/
module

public import Mathri.Pow.F64.CR.ExactArith
public import Mathri.Pow.F64.CR.ExactRound
public import Mathri.Exp2.F64.CR.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The words -/

/-- The significand that the exact path reads from a word. -/
def pxMn (w : ℕ) : ℕ := if w / 2 ^ 52 % 2048 = 0 then w % 2 ^ 52 else w % 2 ^ 52 + 2 ^ 52

/-- The biased exponent that the exact path reads from a word. -/
def pxEn (w : ℕ) : ℕ := if w / 2 ^ 52 % 2048 = 0 then 1 else w / 2 ^ 52 % 2048

set_option maxRecDepth 100000 in
/-- A finite binary64 is `±M·2^(E-1075)`, nonnegative when its sign bit is clear. -/
theorem px_word (x : Binary64) (hx : Fin64 x) :
    |val x| = (pxMn (ExecFloat.Binary.toNatBits x) : ℝ) *
        (2 : ℝ) ^ ((pxEn (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 ≤ val x) := by
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hs : w < 2 ^ 63 → w / 2 ^ 63 = 0 := fun h => Nat.div_eq_of_lt h
  have hs' : ¬ w < 2 ^ 63 → w / 2 ^ 63 = 1 := fun h => by omega
  unfold pxMn pxEn
  by_cases he : w / 2 ^ 52 % 2048 = 0
  · rw [ite_eq_left he, ite_eq_left he]
    have hv := Mathri.F64.val_of_word_sub x he
    rw [← hwd] at hv
    have e1 : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1075) = 2 ^ (-1074 : ℤ) := by norm_num
    rw [e1]
    constructor
    · rw [hv, abs_mul, abs_mul]
      have : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [this, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · intro h; rw [hv, hs h]; simp only [zero_ne_one, ite_false, one_mul]; positivity
  · rw [ite_eq_right he, ite_eq_right he]
    have hv := val_of_word x hx he
    rw [← hwd] at hv
    constructor
    · rw [hv, abs_mul, abs_mul]
      have : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [this, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), add_comm]
    · intro h; rw [hv, hs h]
      simp only [zero_ne_one, ite_false, one_mul]; positivity

private theorem bv_or52 (w : BitVec 64) :
    ((w &&& pxM52) ||| 0x0010000000000000#64).toNat = w.toNat % 2 ^ 52 + 2 ^ 52 := by
  have h1 : (w &&& pxM52).toNat = w.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and, show pxM52.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_or, h1, show (0x0010000000000000#64).toNat = 2 ^ 52 * 1 from rfl, Nat.lor_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]
  ring

private theorem bv_and52 (w : BitVec 64) : (w &&& pxM52).toNat = w.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show pxM52.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv_be (w : BitVec 64) : ((w >>> 52) &&& 0x7ff#64).toNat = w.toNat / 2 ^ 52 % 2048 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 100000 in
/-- `x`'s significand and exponent, stripped, for `ax < 2^63`. -/
theorem pxXS_spec {ax : BitVec 64} (h : ax.toNat < 2 ^ 63) :
    (pxXS ax).1.toNat * 2 ^ (pxXS ax).2.toNat = pxMn ax.toNat * 2 ^ pxEn ax.toNat ∧
      (pxXS ax).2.toNat ≤ 2047 + 63 ∧ (pxXS ax).1.toNat ≤ 2 ^ 53 := by
  have hsh : (ax >>> 52).toNat = ax.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbe : ax.toNat / 2 ^ 52 % 2048 = ax.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  have hsum : pxShifts.sum = 63 := by decide
  unfold pxXS pxMn pxEn
  rw [hbe]
  by_cases hz : ax >>> 52 = 0#64
  · have hz' : ax.toNat / 2 ^ 52 = 0 := by rw [← hsh, hz]; rfl
    simp only [hz, decide_true, ite_true, hz']
    have := pxStripW_spec pxShifts ax 1#64 (by decide) (by rw [hsum]; decide)
    rw [hsum, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : ax.toNat < 2 ^ 52)] at *
    exact ⟨this.1, by omega, by omega⟩
  · have hz' : ax.toNat / 2 ^ 52 ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [hsh, e]; rfl))
    simp only [hz, decide_false, Bool.false_eq_true, ite_false, hz']
    have := pxStripW_spec pxShifts ((ax &&& pxM52) ||| 0x0010000000000000#64) (ax >>> 52)
      (by decide) (by rw [hsum, hsh]; omega)
    rw [hsum, bv_or52, hsh] at this
    exact ⟨this.1, by omega, by have := Nat.mod_lt ax.toNat (show 0 < 2 ^ 52 by positivity); omega⟩

set_option maxRecDepth 100000 in
/-- `|y|`'s significand and exponent, stripped. -/
theorem pxYS_spec (wy : BitVec 64) :
    (pxYS wy).1.toNat * 2 ^ (pxYS wy).2.toNat = pxMn wy.toNat * 2 ^ pxEn wy.toNat ∧
      (pxYS wy).2.toNat ≤ 2047 + 63 ∧ (pxYS wy).1.toNat ≤ 2 ^ 53 := by
  have hsum : pxShifts.sum = 63 := by decide
  unfold pxYS pxMn pxEn
  have hm := Nat.mod_lt wy.toNat (show 0 < 2 ^ 52 by positivity)
  by_cases hz : (wy >>> 52) &&& 0x7ff#64 = 0#64
  · have hz' : wy.toNat / 2 ^ 52 % 2048 = 0 := by rw [← bv_be, hz]; rfl
    simp only [hz, decide_true, ite_true, hz']
    have := pxStripW_spec pxShifts (wy &&& pxM52) 1#64 (by decide) (by rw [hsum]; decide)
    rw [hsum, show (1#64).toNat = 1 from rfl, bv_and52] at this
    exact ⟨this.1, by omega, by omega⟩
  · have hz' : wy.toNat / 2 ^ 52 % 2048 ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [bv_be, e]; rfl))
    simp only [hz, decide_false, Bool.false_eq_true, ite_false, hz']
    have hb := Nat.mod_lt (wy.toNat / 2 ^ 52) (show 0 < 2048 by norm_num)
    have := pxStripW_spec pxShifts ((wy &&& pxM52) ||| 0x0010000000000000#64)
      ((wy >>> 52) &&& 0x7ff#64) (by decide) (by rw [hsum, bv_be]; omega)
    rw [hsum, bv_or52, bv_be] at this
    exact ⟨this.1, by omega, by omega⟩

/-- `m·2^e = M·2^E` as naturals gives it with the bias, as reals. -/
theorem px_real {m e M E : ℕ} (h : m * 2 ^ e = M * 2 ^ E) :
    (m : ℝ) * (2 : ℝ) ^ ((e : ℤ) - 1075) = (M : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  have h' : (m : ℝ) * 2 ^ e = M * 2 ^ E := by exact_mod_cast h
  rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, h']

/-! ## The two cases -/

set_option maxRecDepth 100000 in
/-- **`mx = 1`**: `x = 2^e` with `e·y = -1075`: `x^y = 2^-1075`, which rounds to `+0`. -/
theorem px_caseA {x y e : ℝ} (hx : x = 2 ^ e) (he : e * y = -1075) :
    RN64 (ExecFloat.Binary.ofNatBits 0) (x ^ y) := by
  rw [hx, ← Real.rpow_mul (by norm_num), he]
  have hp : (0 : ℝ) < 2 ^ (-1075 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨fz, vz⟩ := Mathri.F64.zero64_spec
  refine rn64_fin hp.le ?_ fz (by rw [Mathri.Exp2.roundAt_two_rpow_m1075 le_rfl]; exact vz)
  have := Mathri.Exp2.two_rpow_le_m1075 (X := -1075) le_rfl
  have h3 : (2 : ℝ) ^ (-1075 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
  linarith only [this, h3]

/-- **The power of a root**: `(r^(2^k))^(n/2^k) = r^n`. -/
private theorem px_rpow {r : ℝ} (hr : 0 ≤ r) (k n : ℕ) :
    (r ^ (2 ^ k : ℕ)) ^ ((n : ℝ) / 2 ^ k) = r ^ n := by
  rw [← Real.rpow_natCast r (2 ^ k), ← Real.rpow_mul hr,
    show ((2 ^ k : ℕ) : ℝ) * ((n : ℝ) / 2 ^ k) = (n : ℝ) by push_cast; field_simp, Real.rpow_natCast]

/-- **The general case**: `x = (r·2^d)^(2^k)`, `y = n/2^k` and `m = r^n`, `eb - 1075 = d·n`, with
`m` an odd midpoint significand: `x^y` rounds to the word. -/
private theorem px_caseB {x y : ℝ} {r m n k eb : ℕ} {d : ℤ} (hx : x = ((r : ℝ) * 2 ^ d) ^ (2 ^ k : ℕ))
    (hy : y = (n : ℝ) / 2 ^ k) (hm : m = r ^ n) (heb : (eb : ℤ) - 1075 = d * n)
    (hodd : m % 2 = 1) (hm54 : m < 2 ^ 54) (heb2 : eb ≤ 2045) (hn : 2 ^ 53 < m ∨ eb = 0) :
    RN64 (ExecFloat.Binary.ofNatBits (eb * 2 ^ 52 + (m / 2 + m / 2 % 2))) (x ^ y) := by
  have hxy : x ^ y = (m : ℝ) * (2 : ℝ) ^ ((eb : ℤ) - 1075) := by
    rw [hx, hy, px_rpow (by positivity), mul_pow, heb, hm, zpow_mul, zpow_natCast]
    push_cast; ring
  have hm2 : (m : ℝ) = 2 * (m / 2 : ℕ) + 1 := by
    have : m = 2 * (m / 2) + 1 := by omega
    exact_mod_cast this
  rw [hxy, hm2]
  exact px_round (by omega) heb2 (by rcases hn with h | h; left; omega; right; exact h)

/-- **The general case on naturals**: from the stripped `x = mx·2^(ex-1075)`,
`y = my·2^(ey-1075)` and the checked quantities of the exact path. -/
theorem px_caseB_nat {x y : ℝ} {mx ex my ey kk n r5 t q c m A B : ℕ}
    (hx : x = (mx : ℝ) * (2 : ℝ) ^ ((ex : ℤ) - 1075)) (hy : y = (my : ℝ) * (2 : ℝ) ^ ((ey : ℤ) - 1075))
    (hshape : (ey < 1075 ∧ kk = 1075 - ey ∧ kk < 6 ∧ n = my) ∨
      (1075 ≤ ey ∧ kk = 0 ∧ n = my * 2 ^ (ey - 1075)))
    (hroot : r5 ^ 2 ^ kk = mx) (ht : t = ex + 13) (htk : t % 2 ^ kk = 0) (hq : q = t / 2 ^ kk)
    (hc : c = 1088 / 2 ^ kk) (hm : m = r5 ^ n) (hodd : m % 2 = 1) (hm54 : m < 2 ^ 54)
    (hA : A = q * n + 1075) (hB : B = c * n) (hBA : B ≤ A) (heb2 : A - B ≤ 2045)
    (hn : 2 ^ 53 < m ∨ A - B = 0) :
    RN64 (ExecFloat.Binary.ofNatBits ((A - B) * 2 ^ 52 + (m / 2 + m / 2 % 2))) (x ^ y) := by
  have hk5 : kk ≤ 5 := by rcases hshape with h | h <;> omega
  -- `y = n/2^kk`
  have hy' : y = (n : ℝ) / 2 ^ kk := by
    rw [hy]
    rcases hshape with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h4⟩
    · rw [h4, h2, show ((ey : ℤ) - 1075) = -((1075 - ey : ℕ) : ℤ) by push_cast [h1.le]; ring,
        zpow_neg, zpow_natCast, div_eq_mul_inv]
    · rw [h4, h2, show ((ey : ℤ) - 1075) = ((ey - 1075 : ℕ) : ℤ) by push_cast [h1]; ring, zpow_natCast]
      push_cast; ring
  -- `ex - 1075 = 2^kk·(q - c)`
  have hck : 1088 = 2 ^ kk * c := by
    rw [hc]; interval_cases kk <;> norm_num
  have htq : t = 2 ^ kk * q := by rw [hq]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htk)).symm
  set d : ℤ := (q : ℤ) - c with hd
  have hed : (ex : ℤ) - 1075 = 2 ^ kk * d := by
    have : (ex : ℤ) + 13 = 2 ^ kk * q := by exact_mod_cast (ht ▸ htq)
    have h2 : (1088 : ℤ) = 2 ^ kk * c := by exact_mod_cast hck
    rw [hd]; linarith only [this, h2]
  have hx' : x = ((r5 : ℝ) * 2 ^ d) ^ (2 ^ kk : ℕ) := by
    rw [hx, hed, show (2 : ℤ) ^ kk * d = d * ((2 ^ kk : ℕ) : ℤ) by push_cast; ring, zpow_mul,
      zpow_natCast, mul_pow, ← hroot]
    push_cast; ring
  have heb : ((A - B : ℕ) : ℤ) - 1075 = d * n := by
    rw [Nat.cast_sub hBA, hA, hB, hd]; push_cast; ring
  exact px_caseB hx' hy' hm heb hodd hm54 heb2 hn

end Mathri.Pow
