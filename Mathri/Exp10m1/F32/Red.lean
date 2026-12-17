/-
The reduction of the binary32 `exp10m1` kernel in any rounding mode `m` (`x1RedM`): for a finite
binary32 `x` with `1/64 ≤ |x|` and `-8 ≤ x ≤ 39`, `Λ = log2 10`,

    t = x·IH                    exactly (24 + 29 bits)
    s = t + SH                  SH + k/64, with |t - k/64| ≤ 1/64
    s - SH                      exactly k/64
    t - k/64                    exactly: both are multiples of 2^-56 (`|x| ≥ 2^-6`), and it is small
    r = (t - k/64) + x·IL       two roundings; |r| ≤ 1/63, within 2^-52·|ρ| + 2^-70 of
                                ρ = x·Λ - k/64

The word of `s` holds `k` in its low bits.
-/
module

public import Mathri.Exp10m1.F32.Fn
public import Mathri.Exp10m1.Real
public import Mathri.Real.Exp2
public import Mathri.Real.Exp
import Mathri.F64.Err
import Mathri.Exp2.F32.Red
import Mathri.F64.Bits
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The words `IH = n/2^27` and `IL = il` of an instance. -/
structure X1RedInst (W : X1Words) (n : ℕ) (il : ℚ) : Prop where
  dec : (decodes W.wIH ((n : ℚ) / 2 ^ 27) && decodes W.wIL il) = true
  n_lt : n < 2 ^ 29
  il_le : |il| ≤ 1 / 2 ^ 28
  inv : ln10Lo / Mathri.Real.ln2Hi - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 27 + il ∧
    (n : ℚ) / 2 ^ 27 + il ≤ ln10Hi / Mathri.Real.ln2Lo + 1 / 2 ^ 80

/-- `log2 10 = log 10 / log 2`. -/
noncomputable def lam : ℝ := Real.log 10 / Real.log 2

/-- `10^x = 2^(x·log2 10)`. -/
theorem rpow10_eq_two (x : ℝ) : (10 : ℝ) ^ x = (2 : ℝ) ^ (x * lam) := by
  rw [rpow10_eq, Mathri.Real.two_rpow_eq, lam]
  have : Real.log 2 ≠ 0 := Mathri.Real.log2_pos.ne'
  congr 1; field_simp

private theorem lam_width : (ln10Hi : ℝ) / Mathri.Real.ln2Lo - ln10Lo / Mathri.Real.ln2Hi ≤
    1 / 2 ^ 100 := by
  unfold ln10Hi ln10Lo Mathri.Real.ln2Lo Mathri.Real.ln2Hi l10N l54N Mathri.Real.ln2N256
  norm_num

/-- `IH + IL` against `log2 10`. -/
theorem lam_approx {n : ℕ} {il : ℚ}
    (h : ln10Lo / Mathri.Real.ln2Hi - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 27 + il ∧
      (n : ℚ) / 2 ^ 27 + il ≤ ln10Hi / Mathri.Real.ln2Lo + 1 / 2 ^ 80) :
    |(n : ℝ) / 2 ^ 27 + il - lam| ≤ 1 / 2 ^ 79 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨m1, m2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hm0 : (0 : ℝ) ≤ ln10Lo := by unfold ln10Lo; positivity
  have a1 : (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ lam := by
    unfold lam
    exact div_le_div₀ (by linarith only [m1, hm0]) m1 Mathri.Real.log2_pos l2
  have a2 : lam ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo := by
    unfold lam
    exact div_le_div₀ (by linarith only [m1, m2, hm0]) m2 hl0 l1
  have b1 : ((ln10Lo / Mathri.Real.ln2Hi - 1 / 2 ^ 80 : ℚ) : ℝ) ≤ (n : ℝ) / 2 ^ 27 + il := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this ⊢; exact this
  have b2 : (n : ℝ) / 2 ^ 27 + il ≤ ((ln10Hi / Mathri.Real.ln2Lo + 1 / 2 ^ 80 : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this ⊢; exact this
  push_cast at b1 b2
  have w := lam_width
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, w]

/-- A binary32 at least `1/64` in magnitude has a representation with exponent `≥ -29`. -/
private theorem onGrid_ge {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 64 ≤ |F32.val x|) :
    ∃ mm e : ℤ, F32.val x = mm * 2 ^ e ∧ |mm| < 2 ^ 24 ∧ -29 ≤ e := by
  obtain ⟨mm, e, hXm, hm, he⟩ := F32.onGrid_val hx
  refine ⟨mm, e, hXm, hm, ?_⟩
  by_contra hc
  push Not at hc
  have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : |(mm : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have h4 : |F32.val x| < 2 ^ 24 * 2 ^ (-30 : ℤ) := by
    rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    calc |(mm : ℝ)| * 2 ^ e ≤ |(mm : ℝ)| * 2 ^ (-30 : ℤ) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ < 2 ^ 24 * 2 ^ (-30 : ℤ) := mul_lt_mul_of_pos_right h3 (by positivity)
  have : (2 : ℝ) ^ 24 * 2 ^ (-30 : ℤ) = 1 / 64 := by norm_num
  rw [this] at h4
  linarith only [h, h4]

/-- `t - k/64` is a binary64: both are multiples of `2^-56`, and it is at most `1/64`. -/
private theorem rh_grid {T X : ℝ} {n : ℕ} {mm e k : ℤ} (htv : T = X * ((n : ℝ) / 2 ^ 27))
    (hXm : X = mm * 2 ^ e) (he : -29 ≤ e) (hkT : |T - k / 64| ≤ 1 / 64) :
    OnGrid (T - k / 64) := by
  rw [htv, hXm]
  refine ⟨mm * n * 2 ^ (e + 29).toNat - k * 2 ^ 50, -56, ?_, ?_, by norm_num⟩
  · have he' : ((2 : ℤ) ^ (e + 29).toNat : ℝ) = 2 ^ (e + 29) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    rw [show ((2 : ℝ) ^ (e + 29).toNat) = 2 ^ (e + 29) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [show (2 : ℝ) ^ e = 2 ^ (e + 29) * 2 ^ (-29 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; ring_nf]
    have : (2 : ℝ) ^ (-56 : ℤ) = 2 ^ (-29 : ℤ) / 2 ^ 27 := by norm_num
    rw [this]
    have : (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 := by norm_num
    rw [this]
    field_simp
    ring
  · -- |T - k/64| ≤ 1/64 = 2^50·2^-56
    have hreal : |((mm * n * 2 ^ (e + 29).toNat - k * 2 ^ 50 : ℤ) : ℝ)| ≤ 2 ^ 50 := by
      have hv : ((mm * n * 2 ^ (e + 29).toNat - k * 2 ^ 50 : ℤ) : ℝ) =
          (T - k / 64) * 2 ^ 56 := by
        rw [htv, hXm]
        push_cast
        rw [show ((2 : ℝ) ^ (e + 29).toNat) = 2 ^ (e + 29) by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
        rw [zpow_add₀ (by norm_num)]
        field_simp
        ring
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 56)]
      calc |T - k / 64| * 2 ^ 56 ≤ 1 / 64 * 2 ^ 56 :=
            mul_le_mul_of_nonneg_right hkT (by positivity)
        _ = 2 ^ 50 := by norm_num
    have : |(mm * n * 2 ^ (e + 29).toNat - k * 2 ^ 50 : ℤ)| ≤ 2 ^ 50 := by
      have h' : ((|(mm * n * 2 ^ (e + 29).toNat - k * 2 ^ 50 : ℤ)| : ℤ) : ℝ) ≤ 2 ^ 50 := by
        push_cast at hreal ⊢; exact hreal
      exact_mod_cast h'
    omega

/-- `r = (t - k/64) + x·IL`, two roundings, against `ρ = x·Λ - k/64`. -/
private theorem red_tail (m : Mode) {W : X1Words} {il : ℚ} {x : Binary32} {X T : ℝ} {k : ℤ}
    (hxf : Fin64 (extM m x)) (hxv : val (extM m x) = X) (fIL : Fin64 (f64w W.wIL))
    (vIL : val (f64w W.wIL) = il) (hXa : |X| ≤ 39) (hil : |(il : ℝ)| ≤ 1 / 2 ^ 28)
    (hXil : |X * il| ≤ 39 / 2 ^ 28) (hTd2 : |T + X * il - X * lam| ≤ 39 / 2 ^ 79)
    (hTX : |T - X * lam| ≤ 1 / 2 ^ 21) (hkT : |T - k / 64| ≤ 1 / 64) {rh : Binary64}
    (hrhf : Fin64 rh) (hrhv : val rh = T - k / 64) :
    Fin64 (add64M m rh (mul64M m (extM m x) (f64w W.wIL))) ∧
      |val (add64M m rh (mul64M m (extM m x) (f64w W.wIL)))| ≤ 1 / 63 ∧
      |X * lam - k / 64| ≤ 1 / 63 ∧
      |val (add64M m rh (mul64M m (extM m x) (f64w W.wIL))) - (X * lam - k / 64)| ≤
        |X * lam - k / 64| / 2 ^ 52 + 1 / 2 ^ 70 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by unfold η; positivity
  -- p = x·IL, rounded
  have hILa : |val (f64w W.wIL)| ≤ 1 / 2 ^ 28 := by rw [vIL]; exact hil
  have hxa : |val (extM m x)| ≤ 39 := by rw [hxv]; exact hXa
  obtain ⟨gp, ep, -⟩ := rm_mul m hxf fIL hxa hILa (by norm_num)
  rw [hxv, vIL, hu] at ep
  set p := mul64M m (extM m x) (f64w W.wIL) with hpd
  have hep : |val p - X * il| ≤ 1 / 2 ^ 74 := by
    have : 1 / 2 ^ 52 * |X * il| ≤ 1 / 2 ^ 52 * (39 / 2 ^ 28) :=
      mul_le_mul_of_nonneg_left hXil (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (39 / 2 ^ 28) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 74 := by norm_num
    linarith
  have hpa : |val p| ≤ 1 / 2 ^ 21 := by
    have := abs_le_of_sub hep
    have : (39 : ℝ) / 2 ^ 28 + 1 / 2 ^ 74 ≤ 1 / 2 ^ 21 := by norm_num
    linarith
  have hrha : |val rh| ≤ 1 / 64 := by rw [hrhv]; exact hkT
  -- r = rh + p, rounded
  obtain ⟨gr, er, -⟩ := rm_add m hrhf gp hrha hpa (by norm_num)
  rw [hu] at er
  set ρ := X * lam - k / 64 with hρd
  have hsumρ : |val rh + val p - ρ| ≤ 1 / 2 ^ 72 := by
    have e : val rh + val p - ρ = (val p - X * il) + (T + X * il - X * lam) := by
      rw [hrhv, hρd]; ring
    rw [e]
    have := abs_add_le (val p - X * il) (T + X * il - X * lam)
    have : (1 : ℝ) / 2 ^ 74 + 39 / 2 ^ 79 ≤ 1 / 2 ^ 72 := by norm_num
    linarith
  have hsum : |val rh + val p| ≤ |ρ| + 1 / 2 ^ 72 := by
    have := abs_sub_abs_le_abs_sub (val rh + val p) ρ; linarith only [hsumρ, this]
  have hρ : |ρ| ≤ 1 / 64 + 1 / 2 ^ 20 := by
    have e : ρ = (T - k / 64) - (T - X * lam) := by rw [hρd]; ring
    rw [e]
    have := abs_sub (T - k / 64) (T - X * lam)
    have : (1 : ℝ) / 2 ^ 21 ≤ 1 / 2 ^ 20 := by norm_num
    linarith
  have her : |val (add64M m rh p) - ρ| ≤ |ρ| / 2 ^ 52 + 1 / 2 ^ 70 := by
    have e : val (add64M m rh p) - ρ = (val (add64M m rh p) - (val rh + val p)) +
        (val rh + val p - ρ) := by ring
    rw [e]
    have := abs_add_le (val (add64M m rh p) - (val rh + val p)) (val rh + val p - ρ)
    have : 1 / 2 ^ 52 * |val rh + val p| ≤ 1 / 2 ^ 52 * (|ρ| + 1 / 2 ^ 72) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 72) + 1 / 2 ^ 200 + 1 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
    have : 1 / 2 ^ 52 * (|ρ| + 1 / 2 ^ 72) = |ρ| / 2 ^ 52 + 1 / 2 ^ 52 * (1 / 2 ^ 72) := by ring
    linarith
  refine ⟨gr, ?_, hρ.trans (by norm_num), her⟩
  have := abs_le_of_sub her
  have : |ρ| / 2 ^ 52 ≤ (1 / 64 + 1 / 2 ^ 20) / 2 ^ 52 := by gcongr
  have : (1 : ℝ) / 64 + 1 / 2 ^ 20 + (1 / 64 + 1 / 2 ^ 20) / 2 ^ 52 + 1 / 2 ^ 70 ≤ 1 / 63 := by
    norm_num
  linarith

/-- `s = t + SH` and `s - SH = k/64`, exactly, with `|t - k/64| ≤ 1/64`; the word of `s` holds `k`. -/
private theorem red_s (m : Mode) {t : Binary64} (htf : Fin64 t) {T : ℝ} (htv : val t = T)
    (hTX1 : -8 * (33222 / 10000) - 1 / 2 ^ 21 ≤ T) (hTX2 : T ≤ 39 * (33222 / 10000) + 1 / 2 ^ 21) :
    ∃ k : ℤ, -10240 ≤ k ∧ k ≤ 8320 ∧ |T - k / 64| ≤ 1 / 64 ∧
      Fin64 (sub64M m (add64M m t (f64w wSH)) (f64w wSH)) ∧
      val (sub64M m (add64M m t (f64w wSH)) (f64w wSH)) = k / 64 ∧
      (ExecFloat.Binary.toNatBits (add64M m t (f64w wSH)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨hSf, hSv⟩ := wSH_spec
  subst htv
  set T := val t with hTd
  set SH : ℝ := 105553116266496 with hSHd
  -- s, between the multiples of 1/64 around T + SH
  obtain ⟨hsf, hsv0⟩ := addM_spec m htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith only [hTX1]
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith only [hTX2])
  rw [hSv] at hsv0
  set k0 : ℤ := ⌊64 * T⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T := Int.floor_le _
  have hk0b : 64 * T < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -10241 < k0 := by
    have : (-10241 : ℝ) < k0 := by linarith only [hk0b, hTX1]
    exact_mod_cast this
  have hk0hi : k0 < 8320 := by
    have : (k0 : ℝ) < 8320 := by linarith only [hk0a, hTX2]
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
    have : (-10241 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h46, abs_of_nonneg (by rw [hSHd] at hb0; linarith only [hb0, this])]
    rw [hSHd] at hb0; linarith only [hb0, this]
  obtain ⟨mk, hmk⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hmk
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := mk - 6755399441055744 with hkd
  have hsk : val s = SH + k / 64 := by
    rw [hmk, h64, hkd, hSHd]; push_cast; ring
  have hkT : |T - k / 64| ≤ 1 / 64 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
    rw [abs_le]; constructor <;> linarith only [h1, h2, hk0a, hk0b]
  have hk1 : -10240 ≤ k := by
    have : (-10241 : ℝ) < k := by
      have := (abs_le.1 hkT).2; linarith only [this, hTX1]
    have : (-10241 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8320 := by
    have : (k : ℝ) < 8321 := by
      have := (abs_le.1 hkT).1; linarith only [this, hTX2]
    have : k < (8321 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-10240 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8320 := by exact_mod_cast hk2
      norm_num; linarith only [this]) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH) with hkdd
  have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
  refine ⟨k, hk1, hk2, hkT, hkdf, hkdv, ?_⟩
  have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  rw [hbits]; ring

set_option maxHeartbeats 2000000 in
/-- **The reduction in any mode.** -/
theorem x1RedM_spec (m : Mode) {W : X1Words} {n : ℕ} {il : ℚ} (hI : X1RedInst W n il)
    {x : Binary32} (hx : F32.Fin32 x) (hs : 1 / 64 ≤ |F32.val x|) (hlo : -8 ≤ F32.val x)
    (hhi : F32.val x ≤ 39) :
    ∃ k : ℤ, -10240 ≤ k ∧ k ≤ 8320 ∧ Fin64 (x1RedM m W x) ∧ |val (x1RedM m W x)| ≤ 1 / 63 ∧
      |F32.val x * lam - k / 64| ≤ 1 / 63 ∧
      |val (x1RedM m W x) - (F32.val x * lam - k / 64)| ≤
        |F32.val x * lam - k / 64| / 2 ^ 52 + 1 / 2 ^ 70 ∧
      (ExecFloat.Binary.toNatBits (add64M m (mul64M m (extM m x) (f64w W.wIH)) (f64w wSH)) : ℤ) %
        4503599627370496 = 2251799813685248 + k := by
  set X := F32.val x with hXd
  obtain ⟨hxf, hxv⟩ := extM_spec m hx
  rw [← hXd] at hxv
  obtain ⟨hSf, hSv⟩ := wSH_spec
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIH, vIH⟩ := of_decodes hdec.1
  obtain ⟨fIL, vIL⟩ := of_decodes hdec.2
  push_cast at vIH
  have hXa : |X| ≤ 39 := by rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  have hLam := lam_approx hI.inv
  have hlam1 : 3 ≤ lam ∧ lam ≤ 33222 / 10000 := by
    have := Mathri.Real.log2_pos
    obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
    have a1 := ln10_gt
    have a2 := ln10_lt
    have b1 : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
    have b2 : (6931 / 10000 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    unfold lam
    constructor
    · rw [le_div_iff₀ this]; linarith only [a1, l2, b1]
    · rw [div_le_iff₀ this]; linarith only [a2, l1, b2]
  -- t, exactly
  have hn : (n : ℝ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
  have hIH : |val (f64w W.wIH)| ≤ 4 := by
    rw [vIH, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]; linarith only [hn]
  obtain ⟨mm, e, hXm, hm, he⟩ := onGrid_ge hx hs
  rw [← hXd] at hXm
  have htg : OnGrid (val (extM m x) * val (f64w W.wIH)) := by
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
    calc |X| * |val (f64w W.wIH)| ≤ 39 * 4 := mul_le_mul hXa hIH (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) htg
  set t := mul64M m (extM m x) (f64w W.wIH) with htd
  have htv : val t = X * ((n : ℝ) / 2 ^ 27) := by rw [htv0, hxv, vIH]
  set T := val t with hTd
  have hil : |(il : ℝ)| ≤ 1 / 2 ^ 28 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.il_le; push_cast at this; exact this
  have hTd2 : |T + X * il - X * lam| ≤ 39 / 2 ^ 79 := by
    have e : T + X * il - X * lam = X * ((n : ℝ) / 2 ^ 27 + il - lam) := by rw [htv]; ring
    rw [e, abs_mul]
    calc |X| * |(n : ℝ) / 2 ^ 27 + il - lam| ≤ 39 * (1 / 2 ^ 79) :=
          mul_le_mul hXa hLam (abs_nonneg _) (by norm_num)
      _ = 39 / 2 ^ 79 := by ring
  have hXil : |X * il| ≤ 39 / 2 ^ 28 := by
    rw [abs_mul]
    calc |X| * |(il : ℝ)| ≤ 39 * (1 / 2 ^ 28) := mul_le_mul hXa hil (abs_nonneg _) (by norm_num)
      _ = 39 / 2 ^ 28 := by ring
  have hTX : |T - X * lam| ≤ 1 / 2 ^ 21 := by
    have := abs_sub_le T (X * lam + -(X * il)) (X * lam)
    have e1 : T - (X * lam + -(X * il)) = T + X * il - X * lam := by ring
    have e2 : X * lam + -(X * il) - X * lam = -(X * il) := by ring
    rw [e1, e2, abs_neg] at this
    have : (39 : ℝ) / 2 ^ 79 + 39 / 2 ^ 28 ≤ 1 / 2 ^ 21 := by norm_num
    linarith only [this, hTd2, hXil, ‹|T - X * lam| ≤ _›]
  obtain ⟨hTX1, hTX2⟩ := abs_le.1 hTX
  have hXL1 : X * lam ≤ 39 * (33222 / 10000) := by
    rcases le_or_gt 0 X with h0 | h0
    · exact mul_le_mul hhi hlam1.2 (by linarith only [hlam1.1]) (by norm_num)
    · nlinarith only [h0, hlam1.1]
  have hXL2 : -8 * (33222 / 10000) ≤ X * lam := by nlinarith only [hlo, hlam1.1, hlam1.2]
  obtain ⟨k, hk1, hk2, hkT, hkdf, hkdv, hbits⟩ := red_s m htf rfl
    (by linarith only [hTX1, hXL2]) (by linarith only [hTX2, hXL1])
  set kd := sub64M m (add64M m t (f64w wSH)) (f64w wSH) with hkdd
  -- rh = t - kd, exactly
  have hrg : OnGrid (T - val kd) := by
    rw [hkdv]; exact rh_grid htv hXm he hkT
  obtain ⟨hrhf, hrhv⟩ := subM_exact m htf hkdf (by
    rw [hkdv]; exact hkT.trans (by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)) hrg
  rw [hkdv] at hrhv
  set rh := sub64M m t kd with hrhd
  have hr0 : x1RedM m W x = add64M m rh (mul64M m (extM m x) (f64w W.wIL)) := rfl
  obtain ⟨gr, hra, hρ, her⟩ := red_tail m hxf hxv fIL vIL hXa hil hXil hTd2 hTX hkT hrhf hrhv
  exact ⟨k, hk1, hk2, hr0 ▸ gr, hr0 ▸ hra, hρ, hr0 ▸ her, hbits⟩

end Mathri.Exp10m1
