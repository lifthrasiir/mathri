/-
The reduction of the binary32 `exp2` kernel in any rounding mode `m` (`e2KerM`): for a finite
binary32 `x` with `-150 ≤ x < 128`,

    s = x + SH          is SH + k/64 with |x - k/64| ≤ 1/64: the rounding of x + SH in m lies
                        between the multiples of 1/64 around it
    s - SH              exactly k/64
    r = x - k/64        rounded in m (exact where x - k/64 is a binary64); |r| ≤ 1/63, within
                        2^-58 of x - k/64

`x - k/64` is not exact here: in a directed mode `k/64` may be the multiple of `1/64` on the far
side of a small `x`. The word of `s` holds `k` in its low bits, as in round-to-nearest.
And `two_rpow_sub_one_small56`, for the step from `2^(k/64 + r)` to `2^x`.
-/
module

public import Mathri.Exp2.F32.Red
public import Mathri.Exp2.F32.AnyMode.Fn
import Mathri.Real.Exp
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `|2^d - 1| ≤ 1.4·2^-56` for `|d| ≤ 2^-56`. -/
theorem two_rpow_sub_one_small56 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 56) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 56 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 56 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 56 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 56 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem e2RedM (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 ≤ F32.val x)
    (hhi : F32.val x < 128) :
    ∃ k : ℤ, -9600 ≤ k ∧ k ≤ 8192 ∧
      Fin64 (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) ∧
      |val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH)))| ≤
        1 / 63 ∧
      |val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) -
        (F32.val x - k / 64)| ≤ 1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)) : ℤ) % 4503599627370496 =
        2251799813685248 + k ∧
      (k = ⌊64 * F32.val x⌋ ∨ k = ⌈64 * F32.val x⌉) ∧ |F32.val x - k / 64| ≤ 1 / 64 ∧
      val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) =
        Model.roundAt fmt (F32.val x - k / 64) m := by
  set X := F32.val x with hXd
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  obtain ⟨hSf, hSv⟩ := wSH_spec
  set SH : ℝ := 105553116266496 with hSHd
  -- s, between the multiples of 1/64 around X + SH
  obtain ⟨hsf, hsv0⟩ := addM_spec m hxf hSf (by
    rw [hSv, hxv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  rw [hSv, hxv] at hsv0
  set k0 : ℤ := ⌊64 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X := Int.floor_le _
  have hk0b : 64 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9601 < k0 := by
    have : (-9601 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8192 := by
    have : (k0 : ℝ) < 8192 := by linarith
    exact_mod_cast this
  have hg0 : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 64) := by
    refine ⟨6755399441055744 + (k0 + 1), -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := X + SH) (by linarith)
    (by push_cast; linarith)
  rw [← hsv0] at hb0 hb1
  set s := add64M m (extM m x) (f64w wSH) with hsd
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val s| := by
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    have : (-9601 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h46, abs_of_nonneg (by rw [hSHd] at hb0; linarith)]
    rw [hSHd] at hb0; linarith
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 64 := by
    rw [hm, h64, hkd, hSHd]; push_cast; ring
  have hkX : |X - k / 64| ≤ 1 / 64 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith
    rw [abs_le]; constructor <;> linarith
  have hk1 : -9600 ≤ k := by
    have : (-9601 : ℝ) < k := by
      have h1 : (k0 : ℝ) ≤ k := by rw [hsk] at hb0; linarith
      have : (-9601 : ℝ) < k0 := by exact_mod_cast hk0lo
      linarith
    have : (-9601 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8192 := by
    have : (k : ℝ) ≤ k0 + 1 := by rw [hsk] at hb1; push_cast at hb1; linarith
    have : k ≤ k0 + 1 := by exact_mod_cast this
    omega
  -- k is ⌊64X⌋ or ⌈64X⌉: on a multiple of 1/64, the sum is exact
  have hkfc : k = ⌊64 * X⌋ ∨ k = ⌈64 * X⌉ := by
    have h1 : (k0 : ℝ) ≤ k := by rw [hsk] at hb0; linarith
    have h2 : (k : ℝ) ≤ k0 + 1 := by rw [hsk] at hb1; push_cast at hb1; linarith
    have h1' : k0 ≤ k := by exact_mod_cast h1
    have h2' : k ≤ k0 + 1 := by exact_mod_cast h2
    rcases (show k = k0 ∨ k = k0 + 1 by omega) with h | h
    · exact Or.inl h
    · right
      by_cases hi : 64 * X = k0
      · exfalso
        have hX : X + SH = SH + k0 / 64 := by linarith
        have hs : val s = X + SH := by rw [hsv0, hX, roundAtM_of_onGrid m hg0]
        rw [hsk, h] at hs
        push_cast at hs
        linarith
      · have hlt : (k0 : ℝ) < 64 * X := lt_of_le_of_ne hk0a (Ne.symm hi)
        rw [h, eq_comm, Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9600 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8192 := by exact_mod_cast hk2
      norm_num; linarith) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH) with hkdd
  have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
  -- r = xd - kd, rounded
  have hXk : |val (extM m x) - val kd| ≤ 1 / 64 := by rw [hkdv, hxv]; exact hkX
  obtain ⟨hrf, er⟩ := subM_err m hxf hkdf (hXk.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  rw [hkdv, hxv] at er
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  rw [hu] at er
  set r := sub64M m (extM m x) kd with hrd
  have er' : |val r - (X - k / 64)| ≤ 1 / 2 ^ 58 + 1 / 2 ^ 200 := by
    have : 1 / 2 ^ 52 * |X - k / 64| ≤ 1 / 2 ^ 52 * (1 / 64) :=
      mul_le_mul_of_nonneg_left hkX (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 64) = 1 / 2 ^ 58 := by norm_num
    linarith
  have hrv : val r = Model.roundAt fmt (X - k / 64) m := by
    obtain ⟨-, v⟩ := subM_spec m hxf hkdf (hXk.trans (by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
    rw [hrd, v, hkdv, hxv]
  refine ⟨k, hk1, hk2, hrf, ?_, er'.trans (by norm_num), ?_, hkfc, hkX, hrv⟩
  · have := abs_le_of_sub er'
    have : (1 : ℝ) / 64 + (1 / 2 ^ 58 + 1 / 2 ^ 200) ≤ 1 / 63 := by norm_num
    linarith
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
      (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

end Mathri.Exp2
