/-
The reduction of the binary32 `exp10` kernels in any rounding mode `m`: the kernel of the binary32
`exp` (`Mathri.Exp.efKerM`, `efKerFmaM`, the reduction of `efKerIR`) with `log2 10 ≈ IH + IL` in
place of `1/log 2`. For a finite binary32 `x` with `-150 < x·log2 10 < 129`,

    t = x·IH                    exactly (24 + 29 bits, in any mode)
    s = t + SH                  is SH + k/64 with |t - k/64| ≤ 1/64 (SH = 1.5·2^46)
    s - SH                      exactly k/64
    r = (t - k/64) + x·IL       three roundings; |r| ≤ 1/63, within 2^-56 of x·log2 10 - k/64

and the word of `s` holds `k` in its low bits (`e10RedM`). The obligations on
`log2 10 ≈ IH + IL` (`E10RedInst`): `IH = n/2^27` with `n < 2^29`, `|IL| ≤ 2^-28`, and `IH + IL`
within `2^-80` of both ends of the enclosure of `log2 10`, from those of `log 10` and `log 2`.
-/
module

public import Mathri.Exp10.Real
public import Mathri.Exp.F32.AnyMode.Fn
import Mathri.Exp.F32.Red
import Mathri.Exp2.F32.Red
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The obligations on `log2 10 ≈ IH + IL`, with `IH = n/2^27` and `IL = il`. -/
structure E10RedInst (E : EfWords) (n : ℕ) (il : ℚ) : Prop where
  dec : (decodes E.wIH ((n : ℚ) / 2 ^ 27) && decodes E.wIL il) = true
  n_lt : n < 2 ^ 29
  il_le : |il| ≤ 1 / 2 ^ 28
  inv : ln10Hi / Mathri.Real.ln2Lo - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 27 + il ∧
    (n : ℚ) / 2 ^ 27 + il ≤ ln10Lo / Mathri.Real.ln2Hi + 1 / 2 ^ 80

/-- `IH + IL` against `log2 10`. -/
theorem e10Inv_real {n : ℕ} {il : ℚ}
    (h : ln10Hi / Mathri.Real.ln2Lo - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 27 + il ∧
      (n : ℚ) / 2 ^ 27 + il ≤ ln10Lo / Mathri.Real.ln2Hi + 1 / 2 ^ 80) :
    |(n : ℝ) / 2 ^ 27 + il - Real.log 10 / Real.log 2| ≤ 1 / 2 ^ 80 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hL0 : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
  have ht0 : (0 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
  have a1 : (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ Real.log 10 / Real.log 2 :=
    div_le_div₀ (ht0.trans t1) t1 hL0 l2
  have a2 : Real.log 10 / Real.log 2 ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo :=
    div_le_div₀ (ht0.trans (t1.trans t2)) t2 hl0 l1
  have h1' : (ln10Hi : ℝ) / Mathri.Real.ln2Lo - 1 / 2 ^ 80 ≤ (n : ℝ) / 2 ^ 27 + il := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have h2' : (n : ℝ) / 2 ^ 27 + il ≤ (ln10Lo : ℝ) / Mathri.Real.ln2Hi + 1 / 2 ^ 80 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  rw [abs_le]; constructor <;> linarith only [a2, h1', a1, h2']

/-- `|x| ≤ 46` where `-150 < x·log2 10 < 129`. -/
theorem e10_abs_le {X : ℝ} (hlo : -150 < X * (Real.log 10 / Real.log 2))
    (hhi : X * (Real.log 10 / Real.log 2) < 129) : |X| ≤ 46 := by
  obtain ⟨b1, b2⟩ := log2_10_mem
  rw [abs_le]; constructor <;> nlinarith only [hlo, hhi, b1, b2]

set_option maxHeartbeats 2000000 in
/-- The first steps of the reduction in any mode: `t = x·IH` exactly, `s = t + SH` and
`kd = s - SH = k/64` with `|t - k/64| ≤ 1/64`. -/
private theorem e10RedK (m : Mode) {E : EfWords} {n : ℕ} {il : ℚ} (hI : E10RedInst E n il)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x * (Real.log 10 / Real.log 2))
    (hhi : F32.val x * (Real.log 10 / Real.log 2) < 129) :
    ∃ k : ℤ, -9601 ≤ k ∧ k ≤ 8257 ∧ Fin64 (mul64M m (extM m x) (f64w E.wIH)) ∧
      val (mul64M m (extM m x) (f64w E.wIH)) = F32.val x * ((n : ℝ) / 2 ^ 27) ∧
      Fin64 (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)) ∧
      val (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)) =
        k / 64 ∧
      |val (mul64M m (extM m x) (f64w E.wIH)) - k / 64| ≤ 1 / 64 ∧
      (ExecFloat.Binary.toNatBits (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) : ℤ) %
        4503599627370496 = 2251799813685248 + k := by
  set X := F32.val x with hXd
  set L := Real.log 10 / Real.log 2 with hLd
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  obtain ⟨hSf, hSv⟩ := wSH_spec
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIH, vIH⟩ := of_decodes hdec.1
  obtain ⟨fIL, vIL⟩ := of_decodes hdec.2
  push_cast at vIH
  have hXa : |X| ≤ 46 := e10_abs_le hlo hhi
  -- t, exactly
  have hn : (n : ℝ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
  have hIH : |val (f64w E.wIH)| ≤ 4 := by
    rw [vIH, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]; linarith only [hn]
  have htg : OnGrid (val (extM m x) * val (f64w E.wIH)) := by
    obtain ⟨mm, e, hXm, hm, he⟩ := F32.onGrid_val hx
    refine ⟨mm * n, e - 27, ?_, ?_, by omega⟩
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
    calc |X| * |val (f64w E.wIH)| ≤ 46 * 4 := mul_le_mul hXa hIH (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) htg
  set t := mul64M m (extM m x) (f64w E.wIH) with htd
  have htv : val t = X * ((n : ℝ) / 2 ^ 27) := by rw [htv0, hxv, vIH]
  set T := val t with hTd
  have hinv := e10Inv_real hI.inv
  have hil : |(il : ℝ)| ≤ 1 / 2 ^ 28 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.il_le; push_cast at this; exact this
  have hTd2 : |T + X * il - X * L| ≤ 46 / 2 ^ 80 := by
    have e : T + X * il - X * L = X * ((n : ℝ) / 2 ^ 27 + il - L) := by rw [htv]; ring
    rw [e, abs_mul]
    calc |X| * |(n : ℝ) / 2 ^ 27 + il - L| ≤ 46 * (1 / 2 ^ 80) :=
          mul_le_mul hXa hinv (abs_nonneg _) (by norm_num)
      _ = 46 / 2 ^ 80 := by ring
  have hXil : |X * il| ≤ 46 / 2 ^ 28 := by
    rw [abs_mul]
    calc |X| * |(il : ℝ)| ≤ 46 * (1 / 2 ^ 28) := mul_le_mul hXa hil (abs_nonneg _) (by norm_num)
      _ = 46 / 2 ^ 28 := by ring
  have hTX : |T - X * L| ≤ 1 / 2 ^ 22 := by
    have := abs_sub_le T (X * L + -(X * il)) (X * L)
    have e1 : T - (X * L + -(X * il)) = T + X * il - X * L := by ring
    have e2 : X * L + -(X * il) - X * L = -(X * il) := by ring
    rw [e1, e2, abs_neg] at this
    have c : (46 : ℝ) / 2 ^ 80 + 46 / 2 ^ 28 ≤ 1 / 2 ^ 22 := by norm_num
    linarith only [this, c, hTd2, hXil]
  obtain ⟨hTX1, hTX2⟩ := abs_le.1 hTX
  set SH : ℝ := 105553116266496 with hSHd
  -- s, between the multiples of 1/64 around T + SH
  obtain ⟨hsf, hsv0⟩ := addM_spec m htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith only [hlo, hTX1]
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith only [hhi, hTX2])
  rw [hSv] at hsv0
  set k0 : ℤ := ⌊64 * T⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T := Int.floor_le _
  have hk0b : 64 * T < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9602 < k0 := by
    have : (-9602 : ℝ) < k0 := by linarith only [hlo, hTX1, hk0b]
    exact_mod_cast this
  have hk0hi : k0 < 8257 := by
    have : (k0 : ℝ) < 8257 := by linarith only [hhi, hTX2, hk0a]
    exact_mod_cast this
  have hg0 : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 64) := by
    refine ⟨6755399441055744 + (k0 + 1), -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := T + SH) (by linarith only [hk0a])
    (by push_cast; linarith only [hk0b])
  rw [← hsv0] at hb0 hb1
  set s := add64M m t (f64w wSH) with hsd
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val s| := by
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    have : (-9602 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h46, abs_of_nonneg (by rw [hSHd] at hb0; linarith only [hb0, this])]
    rw [hSHd] at hb0; linarith only [hb0, this]
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 64 := by
    rw [hm, h64, hkd, hSHd]; push_cast; ring
  have hkT : |T - k / 64| ≤ 1 / 64 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
    rw [abs_le]; constructor <;> linarith only [hk0a, h2, hk0b, h1]
  have hk1 : -9601 ≤ k := by
    have : (-9602 : ℝ) < k := by have := (abs_le.1 hkT).2; linarith only [hlo, hTX1, this]
    have : (-9602 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8257 := by
    have : (k : ℝ) < 8258 := by have := (abs_le.1 hkT).1; linarith only [hhi, hTX2, this]
    have : k < (8258 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have a1 : (-9601 : ℝ) ≤ k := by exact_mod_cast hk1
      norm_num; linarith only [a1]
    · have : (k : ℝ) ≤ 8257 := by exact_mod_cast hk2
      norm_num; linarith only [this]) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH) with hkdd
  have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
  refine ⟨k, hk1, hk2, htf, htv, hkdf, hkdv, hkT, ?_⟩
  have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  rw [hbits]; ring

set_option maxHeartbeats 2000000 in
/-- **The reduction in any mode.** -/
theorem e10RedM (m : Mode) {E : EfWords} {n : ℕ} {il : ℚ} (hI : E10RedInst E n il) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : -150 < F32.val x * (Real.log 10 / Real.log 2))
    (hhi : F32.val x * (Real.log 10 / Real.log 2) < 129) :
    ∃ k : ℤ, -9601 ≤ k ∧ k ≤ 8257 ∧
      Fin64 (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL))) ∧
      |val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL)))| ≤ 1 / 63 ∧
      |val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL))) -
          (F32.val x * (Real.log 10 / Real.log 2) - k / 64)| ≤ 1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) : ℤ) %
        4503599627370496 = 2251799813685248 + k := by
  set X := F32.val x with hXd
  set L := Real.log 10 / Real.log 2 with hLd
  obtain ⟨k, hk1, hk2, htf, htv, hkdf, hkdv, hkT, hbits⟩ := e10RedK m hI hx hlo hhi
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIL, vIL⟩ := of_decodes hdec.2
  have hXa : |X| ≤ 46 := e10_abs_le hlo hhi
  set t := mul64M m (extM m x) (f64w E.wIH) with htd
  set T := val t with hTd
  have hinv := e10Inv_real hI.inv
  have hil : |(il : ℝ)| ≤ 1 / 2 ^ 28 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.il_le; push_cast at this; exact this
  have hTd2 : |T + X * il - X * L| ≤ 46 / 2 ^ 80 := by
    have e : T + X * il - X * L = X * ((n : ℝ) / 2 ^ 27 + il - L) := by rw [htv]; ring
    rw [e, abs_mul]
    calc |X| * |(n : ℝ) / 2 ^ 27 + il - L| ≤ 46 * (1 / 2 ^ 80) :=
          mul_le_mul hXa hinv (abs_nonneg _) (by norm_num)
      _ = 46 / 2 ^ 80 := by ring
  have hXil : |X * il| ≤ 46 / 2 ^ 28 := by
    rw [abs_mul]
    calc |X| * |(il : ℝ)| ≤ 46 * (1 / 2 ^ 28) := mul_le_mul hXa hil (abs_nonneg _) (by norm_num)
      _ = 46 / 2 ^ 28 := by ring
  set kd := sub64M m (add64M m t (f64w wSH)) (f64w wSH) with hkdd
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
    have a1 : 1 / 2 ^ 52 * |T - k / 64| ≤ 1 / 2 ^ 52 * (1 / 64) :=
      mul_le_mul_of_nonneg_left hkT (by norm_num)
    have a2 : (1 : ℝ) / 2 ^ 52 * (1 / 64) = 1 / 2 ^ 58 := by norm_num
    linarith only [a1, a2, erh, hη]
  have hrha : |val rh| ≤ 1 / 64 + 1 / 2 ^ 57 := by
    have a1 := abs_le_of_sub erh'
    have a2 : (1 : ℝ) / 64 + (1 / 2 ^ 58 + 1 / 2 ^ 200) ≤ 1 / 64 + 1 / 2 ^ 57 := by norm_num
    linarith only [a1, a2, hkT]
  -- p = x·IL, rounded
  have hILa : |val (f64w E.wIL)| ≤ 1 / 2 ^ 28 := by rw [vIL]; exact hil
  have hxa : |val (extM m x)| ≤ 46 := by rw [hxv]; exact hXa
  obtain ⟨gp, ep, -⟩ := rm_mul m hxf fIL hxa hILa (by norm_num)
  rw [hxv, vIL, hu] at ep
  set p := mul64M m (extM m x) (f64w E.wIL) with hpd
  have hep : |val p - X * il| ≤ 1 / 2 ^ 74 := by
    have a1 : 1 / 2 ^ 52 * |X * il| ≤ 1 / 2 ^ 52 * (46 / 2 ^ 28) :=
      mul_le_mul_of_nonneg_left hXil (by norm_num)
    have a2 : (1 : ℝ) / 2 ^ 52 * (46 / 2 ^ 28) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 74 := by norm_num
    linarith only [a1, a2, ep, hη]
  have hpa : |val p| ≤ 1 / 2 ^ 22 := by
    have a1 := abs_le_of_sub hep
    have a2 : (46 : ℝ) / 2 ^ 28 + 1 / 2 ^ 74 ≤ 1 / 2 ^ 22 := by norm_num
    linarith only [a1, a2, hXil]
  -- r = rh + p, rounded
  obtain ⟨gr, er, -⟩ := rm_add m hrhf gp hrha hpa (by norm_num)
  rw [hu] at er
  have hsum : |val rh + val p| ≤ 1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 22 :=
    (abs_add_le _ _).trans (by linarith only [hrha, hpa])
  have her : |val (add64M m rh p) - (val rh + val p)| ≤ 1 / 2 ^ 57 := by
    have a1 : 1 / 2 ^ 52 * |val rh + val p| ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 22) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have a2 : (1 : ℝ) / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 22) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 57 := by
      norm_num
    linarith only [a1, a2, er, hη]
  refine ⟨k, hk1, hk2, gr, ?_, ?_, ?_⟩
  · have a1 := abs_le_of_sub her
    have a2 : (1 : ℝ) / 64 + 1 / 2 ^ 57 + 1 / 2 ^ 22 + 1 / 2 ^ 57 ≤ 1 / 63 := by norm_num
    linarith only [a1, a2, hsum]
  · have e : val (add64M m rh p) - (X * L - k / 64) =
        (val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)) + (val p - X * il) +
          (T + X * il - X * L) := by ring
    rw [e]
    have a1 := abs_add_le ((val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)) +
      (val p - X * il)) (T + X * il - X * L)
    have a2 := abs_add_le ((val (add64M m rh p) - (val rh + val p)) + (val rh - (T - k / 64)))
      (val p - X * il)
    have a3 := abs_add_le (val (add64M m rh p) - (val rh + val p)) (val rh - (T - k / 64))
    have a4 : (1 : ℝ) / 2 ^ 57 + (1 / 2 ^ 58 + 1 / 2 ^ 200) + 1 / 2 ^ 74 + 46 / 2 ^ 80 ≤
        1 / 2 ^ 56 := by
      norm_num
    linarith only [a1, a2, a3, a4, her, erh', hep, hTd2]
  · exact hbits

end Mathri.Exp10
