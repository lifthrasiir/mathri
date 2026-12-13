/-
The edges of the core of the correctly rounded binary64 `pow`, where its result is exact with no
kernel: `RN64(x^y)` for `x > 0` finite and `y` finite, `|y| < 2^64`, from `th = RN(y·hn)`
(`Mathri.Pow.pd_crude`: `|y·log2 x - th| ≤ 2^-50·|th| + 2^-100`):

* `pc_one`: `be(y) < 953`, so `|y| < 2^-70` and `|y·log2 x| < 2^-56`: `RN(x^y) = 1`;
* `pc_inf`: `th ≥ 1025`, so `y·log2 x > 1024`: `+∞`;
* `pc_zero`: `th ≤ -1076`, so `y·log2 x < -1075`: `+0`;
* `rn64_mask`: `RN64` of a positive real keeps through clearing the sign bit of its word.
-/
module

import Mathri.Pow.F64.CR.AccOut
import Mathri.Pow.F64.P0.Spec
import Mathri.Exp2.F64.CR.Spec
public import Mathri.F64.Exact
public import Mathri.Pow.F64.Core

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- `be < 953` on the word bounds the word's magnitude. -/
private theorem be_lt_word {n : ℕ} (h : n / 2 ^ 52 % 2048 < 953) : n % 2 ^ 63 < 953 * 2 ^ 52 := by
  rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul]
  have h1 : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have h2 : 2 ^ 52 * (n / 2 ^ 52 % 2048) ≤ 2 ^ 52 * 952 := Nat.mul_le_mul_left _ (by omega)
  calc n % 2 ^ 52 + 2 ^ 52 * (n / 2 ^ 52 % 2048) < 2 ^ 52 + 2 ^ 52 * 952 := by omega
    _ = 953 * 2 ^ 52 := by norm_num

set_option maxRecDepth 100000 in
/-- `|y| < 2^-70` from `be(y) < 953`. -/
private theorem pc_tiny_y {y : Binary64} (fy : Fin64 y)
    (h : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 953) : |val y| < 1 / 2 ^ 70 := by
  have h1 := (word_cmp fy (c := 953 * 2 ^ 52) (by norm_num)).1 (be_lt_word h)
  have h2 : wordAbs (953 * 2 ^ 52) = 1 / 2 ^ 70 := by unfold wordAbs; norm_num
  rwa [h2] at h1

set_option maxRecDepth 100000 in
/-- **`x^y` rounds to `1`** for `|y| < 2^-70`. -/
theorem pc_one {x y : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (fy : Fin64 y)
    (h : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 953) :
    RN64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (val x ^ val y) := by
  have hy := pc_tiny_y fy h
  have hL := Mathri.Log2.abs_logb2_le64 hx hpos
  rw [pd_rpow hpos]
  have hX : |val y * Real.logb 2 (val x)| < 1 / 2 ^ 56 := by
    rw [abs_mul]
    have := mul_le_mul hy.le hL (abs_nonneg _) (by norm_num)
    have h2 : |val y| * |Real.logb 2 (val x)| ≤ 1 / 2 ^ 70 * 1074 := this
    linarith only [h2]
  have h1 := roundAt_two_rpow_tiny64 hX
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hp := Mathri.Real.two_rpow_pos (val y * Real.logb 2 (val x))
  refine rn64_fin hp.le ?_ f1 (by rw [h1]; exact v1)
  have := two_rpow_hi (X := val y * Real.logb 2 (val x)) (by linarith only [(abs_lt.1 hX).2])
  have hov : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) < ovf64 := by rw [ovf64_def]; norm_num
  linarith only [this, hov]

/-- `y·log2 x` next to `th`. -/
private theorem pc_X_near {th X : ℝ} (h : |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90) :
    th - |th| / 2 ^ 40 - 1 / 2 ^ 90 ≤ X ∧ X ≤ th + |th| / 2 ^ 40 + 1 / 2 ^ 90 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith only [h1, h2]

set_option maxRecDepth 100000 in
/-- **`x^y` overflows** from `th ≥ 1025`. -/
theorem pc_inf {X th : ℝ} (h : |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90) (hth : 1025 ≤ th) :
    RN64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ((2 : ℝ) ^ X) := by
  obtain ⟨h1, -⟩ := pc_X_near h
  rw [abs_of_pos (by linarith only [hth])] at h1
  have hX : (1024 : ℤ) ≤ X := by push_cast; linarith only [h1, hth]
  have := Mathri.Real.two_rpow_le hX
  rw [Mathri.Real.two_rpow_int] at this
  refine rn64_inf (le_trans ?_ this)
  rw [ovf64_def]; norm_num

set_option maxRecDepth 100000 in
/-- **`x^y` rounds to `+0`** from `th ≤ -1076`. -/
theorem pc_zero {X th : ℝ} (h : |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90) (hth : th ≤ -1076) :
    RN64 (ExecFloat.Binary.ofNatBits 0) ((2 : ℝ) ^ X) := by
  obtain ⟨-, h2⟩ := pc_X_near h
  rw [abs_of_neg (by linarith only [hth])] at h2
  have hX : X ≤ -1075 := by linarith only [h2, hth]
  obtain ⟨fz, vz⟩ := zero64_spec
  have hp := Mathri.Real.two_rpow_pos X
  refine rn64_fin hp.le ?_ fz (by rw [roundAt_two_rpow_m1075 hX]; exact vz)
  have := two_rpow_le_m1075 hX
  have h3 : (2 : ℝ) ^ (-1075 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
  linarith only [this, h3]

/-- **`RN64` of a positive real keeps through clearing the sign bit** of the word. -/
theorem rn64_mask {w : BitVec 64} {r : ℝ} (hr : 0 < r) (h : RN64 (ofW64 w) r) :
    RN64 (ofW64 (w &&& 0x7fffffffffffffff#64)) r := by
  have hw : word64 (ofW64 w) = w := word64_ofW64 w
  have ha : ofW64 (w &&& 0x7fffffffffffffff#64) = ExecFloat.Binary.abs (ofW64 w) := by
    rw [← ofW64_ax, hw]
  rw [ha]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨f, v⟩ := h1 hlt
    refine ⟨abs_fin f, ?_⟩
    rw [val_abs f, v, abs_of_nonneg]
    have := Model.roundAt_mono fmt hr.le
    simpa using this
  · have hi := h2 hge
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hr.le)]
    decide

end Mathri.Pow
