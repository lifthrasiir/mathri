/-
The reduction of the binary32 `exp` kernel in any rounding mode `m` (`efKerM`): for a finite
binary32 `x` with `-150 < x/log 2 < 129`,

    t = x·IH                    exactly (24 + 29 bits, in any mode)
    s = t + SH                  is SH + k/64 with |t - k/64| ≤ 1/64: the rounding of t + SH in m
                                lies between the multiples of 1/64 around it
    s - SH                      exactly k/64
    r = (t - k/64) + x·IL       three roundings; |r| ≤ 1/63, within 2^-56 of x/log 2 - k/64

`t - k/64` is not exact here: in a directed mode `k/64` may be the multiple of `1/64` on the far
side of a small `t`. The word of `s` holds `k` in its low bits, as in round-to-nearest.
-/
module

public import Mathri.Exp.F32.Red
public import Mathri.Exp.F32.AnyMode.Fn
import Mathri.Exp2.F32.Red
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 2000000 in
/-- **The reduction in any mode.** -/
theorem efRedM (m : Mode) {E : EfWords} {n : ℕ} {il : ℚ} (hI : EfRedInst E n il) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    ∃ k : ℤ, -9601 ≤ k ∧ k ≤ 8257 ∧
      Fin64 (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL))) ∧
      |val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL)))| ≤ 1 / 63 ∧
      |val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL))) - (F32.val x / Real.log 2 - k / 64)| ≤ 1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) : ℤ) %
        4503599627370496 = 2251799813685248 + k := by
  set X := F32.val x with hXd
  set L := Real.log 2 with hLd
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  obtain ⟨hSf, hSv⟩ := wSH_spec
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIH, vIH⟩ := of_decodes hdec.1
  obtain ⟨fIL, vIL⟩ := of_decodes hdec.2
  push_cast at vIH
  have hL0 := Mathri.Real.log2_pos
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hX1 : X < 129 * L := by
    have := (div_lt_iff₀ hL0).1 hhi; linarith
  have hX2 : -150 * L < X := by
    have := (lt_div_iff₀ hL0).1 hlo; linarith
  have hXa : |X| ≤ 105 := by rw [abs_le]; constructor <;> nlinarith
  -- t, exactly
  have hn : (n : ℝ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
  have hIH : |val (f64w E.wIH)| ≤ 2 := by
    rw [vIH, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]; linarith
  have htg : OnGrid (val (extM m x) * val (f64w E.wIH)) := by
    obtain ⟨mm, e, hXm, hm, he⟩ := F32.onGrid_val hx
    refine ⟨mm * n, e - 28, ?_, ?_, by omega⟩
    · rw [hxv, vIH, hXm, zpow_sub₀ (by norm_num)]; push_cast; ring
    · rw [abs_mul, Int.abs_natCast]
      have : (n : ℤ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
      calc |mm| * (n : ℤ) ≤ |mm| * (2 ^ 29 - 1) := by
            apply mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
        _ < 2 ^ 53 := by
            have : |mm| ≤ 2 ^ 24 - 1 := by omega
            nlinarith
  obtain ⟨htf, htv0⟩ := mulM_exact m hxf fIH (by
    rw [hxv, abs_mul]
    calc |X| * |val (f64w E.wIH)| ≤ 105 * 2 := mul_le_mul hXa hIH (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) htg
  set t := mul64M m (extM m x) (f64w E.wIH) with htd
  have htv : val t = X * ((n : ℝ) / 2 ^ 28) := by rw [htv0, hxv, vIH]
  set T := val t with hTd
  have hinv := efInv_real hI.inv
  have hil : |(il : ℝ)| ≤ 1 / 2 ^ 30 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.il_le; push_cast at this; exact this
  have hTd2 : |T + X * il - X / L| ≤ 105 / 2 ^ 80 := by
    have e : T + X * il - X / L = X * ((n : ℝ) / 2 ^ 28 + il - 1 / L) := by rw [htv]; ring
    rw [e, abs_mul]
    calc |X| * |(n : ℝ) / 2 ^ 28 + il - 1 / L| ≤ 105 * (1 / 2 ^ 80) :=
          mul_le_mul hXa hinv (abs_nonneg _) (by norm_num)
      _ = 105 / 2 ^ 80 := by ring
  have hXil : |X * il| ≤ 105 / 2 ^ 30 := by
    rw [abs_mul]
    calc |X| * |(il : ℝ)| ≤ 105 * (1 / 2 ^ 30) := mul_le_mul hXa hil (abs_nonneg _) (by norm_num)
      _ = 105 / 2 ^ 30 := by ring
  have hTX : |T - X / L| ≤ 1 / 2 ^ 23 := by
    have := abs_sub_le T (X / L + -(X * il)) (X / L)
    have e1 : T - (X / L + -(X * il)) = T + X * il - X / L := by ring
    have e2 : X / L + -(X * il) - X / L = -(X * il) := by ring
    rw [e1, e2, abs_neg] at this
    have : (105 : ℝ) / 2 ^ 80 + 105 / 2 ^ 30 ≤ 1 / 2 ^ 23 := by norm_num
    linarith
  obtain ⟨hTX1, hTX2⟩ := abs_le.1 hTX
  have hXL1 : X / L < 129 := hhi
  have hXL2 : -150 < X / L := hlo
  set SH : ℝ := 105553116266496 with hSHd
  -- s, between the multiples of 1/64 around T + SH
  obtain ⟨hsf, hsv0⟩ := addM_spec m htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  rw [hSv] at hsv0
  set k0 : ℤ := ⌊64 * T⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T := Int.floor_le _
  have hk0b : 64 * T < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9602 < k0 := by
    have : (-9602 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8257 := by
    have : (k0 : ℝ) < 8257 := by linarith
    exact_mod_cast this
  have hg0 : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 64) := by
    refine ⟨6755399441055744 + (k0 + 1), -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := T + SH) (by linarith)
    (by push_cast; linarith)
  rw [← hsv0] at hb0 hb1
  set s := add64M m t (f64w wSH) with hsd
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val s| := by
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    have : (-9602 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h46, abs_of_nonneg (by rw [hSHd] at hb0; linarith)]
    rw [hSHd] at hb0; linarith
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 64 := by
    rw [hm, h64, hkd, hSHd]; push_cast; ring
  have hkT : |T - k / 64| ≤ 1 / 64 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith
    rw [abs_le]; constructor <;> linarith
  have hk1 : -9601 ≤ k := by
    have : (-9602 : ℝ) < k := by have := (abs_le.1 hkT).2; linarith
    have : (-9602 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8257 := by
    have : (k : ℝ) < 8258 := by have := (abs_le.1 hkT).1; linarith
    have : k < (8258 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9601 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8257 := by exact_mod_cast hk2
      norm_num; linarith) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH) with hkdd
  have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
  -- rh = t - kd, rounded
  have hTk : |T - val kd| ≤ 1 / 64 := by rw [hkdv]; exact hkT
  obtain ⟨hrhf, erh⟩ := subM_err m htf hkdf (hTk.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  rw [hkdv] at erh
  set rh := sub64M m t kd with hrhd
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  rw [hu] at erh
  have erh' : |val rh - (T - k / 64)| ≤ 1 / 2 ^ 58 + 1 / 2 ^ 200 := by
    have : 1 / 2 ^ 52 * |T - k / 64| ≤ 1 / 2 ^ 52 * (1 / 64) :=
      mul_le_mul_of_nonneg_left hkT (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 64) = 1 / 2 ^ 58 := by norm_num
    linarith
  have hrha : |val rh| ≤ 1 / 64 + 1 / 2 ^ 57 := by
    have := abs_le_of_sub erh'
    have : (1 : ℝ) / 64 + (1 / 2 ^ 58 + 1 / 2 ^ 200) ≤ 1 / 64 + 1 / 2 ^ 57 := by norm_num
    linarith
  -- p = x·IL, rounded
  have hILa : |val (f64w E.wIL)| ≤ 1 / 2 ^ 30 := by rw [vIL]; exact hil
  have hxa : |val (extM m x)| ≤ 105 := by rw [hxv]; exact hXa
  obtain ⟨gp, ep, -⟩ := rm_mul m hxf fIL hxa hILa (by norm_num)
  rw [hxv, vIL, hu] at ep
  set p := mul64M m (extM m x) (f64w E.wIL) with hpd
  have hep : |val p - X * il| ≤ 1 / 2 ^ 74 := by
    have : 1 / 2 ^ 52 * |X * il| ≤ 1 / 2 ^ 52 * (105 / 2 ^ 30) :=
      mul_le_mul_of_nonneg_left hXil (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (105 / 2 ^ 30) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 74 := by norm_num
    linarith
  have hpa : |val p| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub hep
    have : (105 : ℝ) / 2 ^ 30 + 1 / 2 ^ 74 ≤ 1 / 2 ^ 23 := by norm_num
    linarith
  -- r = rh + p, rounded
  obtain ⟨gr, er, -⟩ := rm_add m hrhf gp hrha hpa (by norm_num)
  rw [hu] at er
  have hsum : |val rh + val p| ≤ 1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 23 :=
    (abs_add_le _ _).trans (by linarith)
  have her : |val (add64M m rh p) - (val rh + val p)| ≤ 1 / 2 ^ 57 := by
    have : 1 / 2 ^ 52 * |val rh + val p| ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 23) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 23) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 57 := by
      norm_num
    linarith
  refine ⟨k, hk1, hk2, gr, ?_, ?_, ?_⟩
  · have := abs_le_of_sub her
    have : (1 : ℝ) / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 23 + 1 / 2 ^ 57 ≤ 1 / 63 := by norm_num
    linarith
  · have e : val (add64M m rh p) - (X / L - k / 64) =
        (val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)) + (val p - X * il) +
          (T + X * il - X / L) := by ring
    rw [e]
    have := abs_add_le ((val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)) +
      (val p - X * il)) (T + X * il - X / L)
    have := abs_add_le ((val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)))
      (val p - X * il)
    have := abs_add_le (val (add64M m rh p) - (val rh + val p)) (val rh - (T - k / 64))
    have : (1 : ℝ) / 2 ^ 57 + (1 / 2 ^ 58 + 1 / 2 ^ 200) + 1 / 2 ^ 74 + 105 / 2 ^ 80 ≤ 1 / 2 ^ 56 := by
      norm_num
    linarith
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
      (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

end Mathri.Exp
