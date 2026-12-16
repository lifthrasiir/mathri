/-
The reduction of the short FMA-free binary32 `exp2` (`e2nKerM`), in any rounding mode `m`,
as `Mathri.Exp2.F32.AnyMode.Red` has it for `1/64`: for a finite binary32 `x` with
`-150 ≤ x < 128`,

    s = x + SH7         is SH7 + k/128 with |x - k/128| ≤ 1/128 (the rounding of x + SH7 in m lies
                        between the multiples of 1/128 around it)
    s - SH7             exactly k/128
    r = x - k/128       rounded in m; |r| ≤ 1/127, within 2^-58 of x - k/128

and the word of `s` holds `k` in its low bits (`e2nRedM`), from which `e2n_bits` reads the index
`k mod 128` and the word of `2^⌊k/128⌋`.
-/
module

public import Mathri.Exp2.F32.P0.NoFma.Fn
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

theorem wSH7_spec : Fin64 (f64w wSH7) ∧ val (f64w wSH7) = 52776558133248 := by
  have := of_decodes (w := wSH7) (q := 52776558133248) (by decide +kernel)
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem e2nRedM (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 ≤ F32.val x)
    (hhi : F32.val x < 128) :
    ∃ k : ℤ, -19200 ≤ k ∧ k ≤ 16384 ∧
      Fin64 (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH7)) (f64w wSH7))) ∧
      |val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH7)) (f64w wSH7)))| ≤
        1 / 127 ∧
      |val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH7)) (f64w wSH7))) -
        (F32.val x - k / 128)| ≤ 1 / 2 ^ 58 ∧
      (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH7)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := F32.val x with hXd
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  obtain ⟨hSf, hSv⟩ := wSH7_spec
  set SH : ℝ := 52776558133248 with hSHd
  -- s, between the multiples of 1/128 around X + SH
  obtain ⟨hsf, hsv0⟩ := addM_spec m hxf hSf (by
    rw [hSv, hxv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  rw [hSv, hxv] at hsv0
  set k0 : ℤ := ⌊128 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 128 * X := Int.floor_le _
  have hk0b : 128 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -19201 < k0 := by
    have : (-19201 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 16384 := by
    have : (k0 : ℝ) < 16384 := by linarith
    exact_mod_cast this
  have hg0 : OnGrid (SH + k0 / 128) := by
    refine ⟨6755399441055744 + k0, -7, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 128) := by
    refine ⟨6755399441055744 + (k0 + 1), -7, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := X + SH) (by linarith)
    (by push_cast; linarith)
  rw [← hsv0] at hb0 hb1
  set s := add64M m (extM m x) (f64w wSH7) with hsd
  have hsbig : (2 : ℝ) ^ (45 : ℤ) ≤ |val s| := by
    have h45 : (2 : ℝ) ^ (45 : ℤ) = 35184372088832 := by norm_num
    have : (-19201 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h45, abs_of_nonneg (by rw [hSHd] at hb0; linarith)]
    rw [hSHd] at hb0; linarith
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 45 hsbig
  rw [show (45 : ℤ) - 52 = -7 by norm_num] at hm
  have h128 : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 128 := by
    rw [hm, h128, hkd, hSHd]; push_cast; ring
  have hkX : |X - k / 128| ≤ 1 / 128 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith
    rw [abs_le]; constructor <;> linarith
  have hk1 : -19200 ≤ k := by
    have : (-19201 : ℝ) < k := by
      have h1 : (k0 : ℝ) ≤ k := by rw [hsk] at hb0; linarith
      have : (-19201 : ℝ) < k0 := by exact_mod_cast hk0lo
      linarith
    have : (-19201 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 16384 := by
    have : (k : ℝ) ≤ k0 + 1 := by rw [hsk] at hb1; push_cast at hb1; linarith
    have : k ≤ k0 + 1 := by exact_mod_cast this
    omega
  -- kd = s - SH = k/128, exactly
  have hkg : OnGrid ((k : ℝ) / 128) :=
    ⟨k, -7, by rw [h128]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH7) = k / 128 := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-19200 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 16384 := by exact_mod_cast hk2
      norm_num; linarith) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH7) with hkdd
  have hkdv : val kd = k / 128 := by rw [hkdv0, hsSH]
  -- r = xd - kd, rounded
  have hXk : |val (extM m x) - val kd| ≤ 1 / 128 := by rw [hkdv, hxv]; exact hkX
  obtain ⟨hrf, er⟩ := subM_err m hxf hkdf (hXk.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  rw [hkdv, hxv] at er
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  rw [hu] at er
  set r := sub64M m (extM m x) kd with hrd
  have er' : |val r - (X - k / 128)| ≤ 1 / 2 ^ 59 + 1 / 2 ^ 200 := by
    have : 1 / 2 ^ 52 * |X - k / 128| ≤ 1 / 2 ^ 52 * (1 / 128) :=
      mul_le_mul_of_nonneg_left hkX (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 128) = 1 / 2 ^ 59 := by norm_num
    linarith
  refine ⟨k, hk1, hk2, hrf, ?_, er'.trans (by norm_num), ?_⟩
  · have := abs_le_of_sub er'
    have : (1 : ℝ) / 128 + (1 / 2 ^ 59 + 1 / 2 ^ 200) ≤ 1 / 127 := by norm_num
    linarith
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-7)
      (by rw [hsk, h128, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

/-- The index and the power of two read off the word `w` of `s`: `k = 128·e + j`. -/
theorem e2n_bits (w : ℕ) (hw : w < 2 ^ 64) (k : ℤ) (hk1 : -20480 ≤ k) (hk2 : k ≤ 16640)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + k) :
    ∃ e : ℤ, k = 128 * e + (w % 128 : ℕ) ∧ -160 ≤ e ∧ e ≤ 130 ∧
      ((((BitVec.ofNat 64 w) >>> 7) <<< 52) + wBias).toNat = (e + 1023).toNat * 2 ^ 52 ∧
      ((BitVec.ofNat 64 w).setWidth 32).toNat % 128 = w % 128 := by
  have ha : (((BitVec.ofNat 64 w) >>> 7) <<< 52).toNat = (w / 128 % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  have hb : ((((BitVec.ofNat 64 w) >>> 7) <<< 52) + wBias).toNat =
      ((w / 128 % 4096 + 1023) % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_add, ha, show wBias.toNat = 1023 * 2 ^ 52 from rfl, ← add_mul,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  have hj : ((BitVec.ofNat 64 w).setWidth 32).toNat % 128 = w % 128 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 128 ∣ 2 ^ 32)]
  have h := (show k = 128 * ((k - (w % 128 : ℕ)) / 128) + (w % 128 : ℕ) ∧
      -160 ≤ (k - (w % 128 : ℕ)) / 128 ∧ (k - (w % 128 : ℕ)) / 128 ≤ 130 ∧
      (w / 128 % 4096 + 1023) % 4096 = ((k - (w % 128 : ℕ)) / 128 + 1023).toNat by omega)
  exact ⟨_, h.1, h.2.1, h.2.2.1, by rw [hb, h.2.2.2], hj⟩

end Mathri.Exp2
