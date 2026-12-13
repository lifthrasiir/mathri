/-
The reduction of the binary32 `exp` kernel (`Mathri.Exp.efKerF`): for a finite binary32 `x` with
`-150 < x/log 2 < 130`,

    t = x·IH                    exactly (24 + 29 bits)
    s = t + SH                  is SH + k/64 with |t - k/64| ≤ 1/128 (`SH = 1.5·2^46`)
    t - (s - SH)                exactly t - k/64
    r = (t - k/64) + RN(x·IL)   within 2^-59 of x/log 2 - k/64, and |r| ≤ 1/127

and the word of `s` holds `k` in its low bits, as in `exp2` (`ef_red`). The obligations on
`1/log 2 ≈ IH + IL` (`EfRedInst`): `IH = n/2^28` with `n < 2^29`, `|IL| ≤ 2^-30`, and `IH + IL`
within `2^-80` of `1/log 2`, checked against the enclosure of `log 2`.
-/
module

public import Mathri.Exp.F32.Fn
import Mathri.Exp2.F32.Red
public import Mathri.Real.Exp
import Mathri.Sin.F32.CR.Kernel
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations on `1/log 2 ≈ IH + IL`, with `IH = n/2^28` and `IL = il`. -/
structure EfRedInst (E : EfWords) (n : ℕ) (il : ℚ) : Prop where
  dec : (decodes E.wIH ((n : ℚ) / 2 ^ 28) && decodes E.wIL il) = true
  n_lt : n < 2 ^ 29
  il_le : |il| ≤ 1 / 2 ^ 30
  inv : 1 / Mathri.Real.ln2Lo - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 28 + il ∧
    (n : ℚ) / 2 ^ 28 + il ≤ 1 / Mathri.Real.ln2Hi + 1 / 2 ^ 80

/-- `IH + IL` against `1/log 2`. -/
theorem efInv_real {n : ℕ} {il : ℚ}
    (h : 1 / Mathri.Real.ln2Lo - 1 / 2 ^ 80 ≤ (n : ℚ) / 2 ^ 28 + il ∧
      (n : ℚ) / 2 ^ 28 + il ≤ 1 / Mathri.Real.ln2Hi + 1 / 2 ^ 80) :
    |(n : ℝ) / 2 ^ 28 + il - 1 / Real.log 2| ≤ 1 / 2 ^ 80 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have a1 : 1 / (Mathri.Real.ln2Hi : ℝ) ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le Mathri.Real.log2_pos l2
  have a2 : 1 / Real.log 2 ≤ 1 / (Mathri.Real.ln2Lo : ℝ) := one_div_le_one_div_of_le hl0 l1
  have h1' : 1 / (Mathri.Real.ln2Lo : ℝ) - 1 / 2 ^ 80 ≤ (n : ℝ) / 2 ^ 28 + il := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have h2' : (n : ℝ) / 2 ^ 28 + il ≤ 1 / (Mathri.Real.ln2Hi : ℝ) + 1 / 2 ^ 80 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  rw [abs_le]; constructor <;> linarith

/-- `X - k/64` is a binary64 value when `X` is and `|X - k/64| ≤ 1/128` (then `X` is a multiple of
`2^-59` unless `k = 0`). -/
theorem onGrid_sub_k64 {X : ℝ} (hX : OnGrid X) (k : ℤ) (hkX : |X - k / 64| ≤ 1 / 128) :
    OnGrid (X - k / 64) := by
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [Int.cast_zero, zero_div, sub_zero]; exact hX
  obtain ⟨m, e, hXm, hm, he⟩ := hX
  have hXa : 1 / 128 ≤ |X| := by
    have hk1' : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have := abs_sub_abs_le_abs_sub (k / 64 : ℝ) X
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_sub_comm] at this
    linarith
  have he59 : -59 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : |X| < 2 ^ 53 * 2 ^ e := by
      rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [← Int.cast_abs]; exact_mod_cast hm
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 53 * 2 ^ (-60 : ℤ) = 1 / 128 := by norm_num
    have h3 : (2 : ℝ) ^ 53 * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-60 : ℤ) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    exact absurd (lt_of_lt_of_le h1 (h3.trans this.le)) (not_lt.2 hXa)
  set N : ℤ := m * 2 ^ (e + 59).toNat - k * 2 ^ 53 with hN
  have hXN : X - k / 64 = N * 2 ^ (-59 : ℤ) := by
    have hz : (2 : ℝ) ^ e = 2 ^ ((e + 59).toNat : ℕ) * 2 ^ (-59 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hXm, hz, hN]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; ring
  refine ⟨N, -59, hXN, ?_, by norm_num⟩
  have : |(N : ℝ)| ≤ 2 ^ 52 := by
    have h1 : |(N : ℝ)| * 2 ^ (-59 : ℤ) ≤ 1 / 128 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-59 : ℤ)), ← abs_mul, ← hXN]
      exact hkX
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num] at h1
    norm_num at h1 ⊢; linarith
  have : |N| ≤ 2 ^ 52 := by
    have h := this; rw [← Int.cast_abs] at h; exact_mod_cast h
  omega

/-- `t = x·IH` is exact. -/
private theorem ef_t {E : EfWords} {n : ℕ} {il : ℚ} (hI : EfRedInst E n il) {x : Binary32}
    (hx : F32.Fin32 x) (hX : |F32.val x| ≤ 105) :
    Fin64 (extF x * f64w E.wIH) ∧ val (extF x * f64w E.wIH) = F32.val x * ((n : ℝ) / 2 ^ 28) := by
  obtain ⟨hxf, hxv⟩ := ext_spec hx
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIH, vIH⟩ := of_decodes hdec.1
  push_cast at vIH
  have hn : (n : ℝ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
  have hIH : |val (f64w E.wIH)| ≤ 2 := by
    rw [vIH, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hf : Fin64 (extF x * f64w E.wIH) := mul_fin hxf fIH (by
    rw [hxv, abs_mul]
    calc |F32.val x| * |val (f64w E.wIH)| ≤ 105 * 2 :=
          mul_le_mul hX hIH (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  refine ⟨hf, ?_⟩
  rw [← hxv, ← vIH]
  apply mul_exact hf
  obtain ⟨m, e, hXm, hm, he⟩ := F32.onGrid_val hx
  refine ⟨m * n, e - 28, ?_, ?_, by omega⟩
  · rw [hxv, vIH, hXm, zpow_sub₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul, Int.abs_natCast]
    have : (n : ℤ) < 2 ^ 29 := by exact_mod_cast hI.n_lt
    calc |m| * (n : ℤ) ≤ |m| * (2 ^ 29 - 1) := by
          apply mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
      _ < 2 ^ 53 := by
          have : |m| ≤ 2 ^ 24 - 1 := by omega
          nlinarith

set_option maxHeartbeats 2000000 in
/-- **The reduction.** -/
theorem ef_red {E : EfWords} {n : ℕ} {il : ℚ} (hI : EfRedInst E n il) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 130) :
    ∃ k : ℤ, -9600 ≤ k ∧ k ≤ 8320 ∧
      Fin64 (extF x * f64w E.wIH - (extF x * f64w E.wIH + f64w wSH - f64w wSH) +
        extF x * f64w E.wIL) ∧
      |val (extF x * f64w E.wIH - (extF x * f64w E.wIH + f64w wSH - f64w wSH) +
        extF x * f64w E.wIL)| ≤ 1 / 127 ∧
      |val (extF x * f64w E.wIH - (extF x * f64w E.wIH + f64w wSH - f64w wSH) +
        extF x * f64w E.wIL) - (F32.val x / Real.log 2 - k / 64)| ≤ 1 / 2 ^ 59 ∧
      (ExecFloat.Binary.toNatBits (extF x * f64w E.wIH + f64w wSH) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := F32.val x with hXd
  set L := Real.log 2 with hLd
  obtain ⟨hxf, hxv⟩ := ext_spec hx
  obtain ⟨hSf, hSv⟩ := wSH_spec
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fIL, vIL⟩ := of_decodes hdec.2
  have hL0 := Mathri.Real.log2_pos
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  -- `|x| ≤ 105`
  have hX1 : X < 130 * L := by
    have := (div_lt_iff₀ hL0).1 hhi; linarith
  have hX2 : -150 * L < X := by
    have := (lt_div_iff₀ hL0).1 hlo; linarith
  have hXa : |X| ≤ 105 := by rw [abs_le]; constructor <;> nlinarith
  -- t
  obtain ⟨htf, htv⟩ := ef_t hI hx hXa
  set t := extF x * f64w E.wIH with htd
  set T := val t with hTd
  have hinv := efInv_real hI.inv
  have hil : |(il : ℝ)| ≤ 1 / 2 ^ 30 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.il_le; push_cast at this; exact this
  -- `t` against `x/log 2`: `T + X·il - X/L = X·(IH + il - 1/L)`
  have hXL : X / L = X * (1 / L) := by ring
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
  set SH : ℝ := 105553116266496 with hSHd
  -- s
  have hsf : Fin64 (t + f64w wSH) := add_fin htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (t + f64w wSH) = Model.roundAt fmt (T + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/64
  set k0 : ℤ := ⌊64 * T + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T + 1 / 2 := Int.floor_le _
  have hk0b : 64 * T + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9601 < k0 := by
    have : (-9601 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8321 := by
    have : (k0 : ℝ) < 8321 := by linarith
    exact_mod_cast this
  have hg : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (T + SH)
  have hgz : |SH + k0 / 64 - (T + SH)| ≤ 1 / 128 := by
    rw [show SH + k0 / 64 - (T + SH) = k0 / 64 - T by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (t + f64w wSH) - (T + SH)| ≤ 1 / 128 := hnear.trans hgz
  -- `s` is a multiple of `1/64`
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val (t + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    rw [h46, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨m, hm⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (T + SH)) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := m - 6755399441055744 with hkd
  have hsk : val (t + f64w wSH) = SH + k / 64 := by
    rw [hm, h64, hkd, hSHd]; push_cast; ring
  have hkT : |T - k / 64| ≤ 1 / 128 := by
    rw [hsk, show SH + k / 64 - (T + SH) = -(T - k / 64) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -9600 ≤ k := by
    have : (-9601 : ℝ) < k := by have := (abs_le.1 hkT).2; linarith
    have : (-9601 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8320 := by
    have : (k : ℝ) < 8321 := by have := (abs_le.1 hkT).1; linarith
    have : k < (8321 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (t + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 64 - SH = (k : ℝ) / 64 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9600 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8320 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (t + f64w wSH - f64w wSH) = k / 64 := by
    have : val (t + f64w wSH) - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- rh = t - kd, exactly
  have hrhf : Fin64 (t - (t + f64w wSH - f64w wSH)) := sub_fin htf hkdf (by
    rw [hkdv]
    refine hkT.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrhv : val (t - (t + f64w wSH - f64w wSH)) = T - k / 64 := by
    rw [sub_exact hrhf (by rw [hkdv]; exact onGrid_sub_k64 (onGrid_val htf) k hkT), hkdv]
  -- p = x·IL and r = rh + p
  have hILa : |val (f64w E.wIL)| ≤ 1 / 2 ^ 30 := by rw [vIL]; exact hil
  have hxa : |val (extF x)| ≤ 105 := by rw [hxv]; exact hXa
  obtain ⟨gp, ep, -⟩ := rn_mul hxf fIL hxa hILa (by norm_num)
  rw [hxv, vIL] at ep
  set p := extF x * f64w E.wIL with hpd
  have hu := u_eq
  have hη : η ≤ 1 / 2 ^ 200 := η_le.trans (by norm_num)
  have hη0 : (0 : ℝ) ≤ η := by positivity
  rw [hu] at ep
  have hep : |val p - X * il| ≤ 1 / 2 ^ 75 := by
    have : 1 / 9007199254740992 * |X * il| ≤ 1 / 9007199254740992 * (105 / 2 ^ 30) :=
      mul_le_mul_of_nonneg_left hXil (by norm_num)
    linarith
  have hpa : |val p| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub hep
    have : (105 : ℝ) / 2 ^ 30 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 23 := by norm_num
    linarith
  have hrha : |val (t - (t + f64w wSH - f64w wSH))| ≤ 1 / 128 := by rw [hrhv]; exact hkT
  obtain ⟨gr, er, -⟩ := rn_add hrhf gp hrha hpa (by norm_num)
  rw [hu] at er
  set rh := t - (t + f64w wSH - f64w wSH) with hrhd
  have hsum : |val rh + val p| ≤ 1 / 128 + 1 / 2 ^ 23 := (abs_add_le _ _).trans (by linarith)
  have her : |val (rh + p) - (val rh + val p)| ≤ 1 / 2 ^ 60 + 1 / 2 ^ 75 := by
    have : 1 / 9007199254740992 * |val rh + val p| ≤ 1 / 9007199254740992 * (1 / 128 + 1 / 2 ^ 23) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have : (1 : ℝ) / 9007199254740992 * (1 / 128 + 1 / 2 ^ 23) + 1 / 2 ^ 200 ≤
        1 / 2 ^ 60 + 1 / 2 ^ 75 := by norm_num
    linarith
  refine ⟨k, hk1, hk2, gr, ?_, ?_, ?_⟩
  · have := abs_le_of_sub her
    have : (1 : ℝ) / 128 + 1 / 2 ^ 23 + (1 / 2 ^ 60 + 1 / 2 ^ 75) ≤ 1 / 127 := by norm_num
    linarith
  · have e : val (rh + p) - (X / L - k / 64) =
        (val (rh + p) - (val rh + val p)) + (val p - X * il) + (T + X * il - X / L) := by
      rw [hrhv]; ring
    rw [e]
    have := abs_add_le ((val (rh + p) - (val rh + val p)) + (val p - X * il)) (T + X * il - X / L)
    have := abs_add_le (val (rh + p) - (val rh + val p)) (val p - X * il)
    have : (1 : ℝ) / 2 ^ 60 + 1 / 2 ^ 75 + 1 / 2 ^ 75 + 105 / 2 ^ 80 ≤ 1 / 2 ^ 59 := by norm_num
    linarith
  · have hbits := toNatBits_mod_normal (t + f64w wSH) hsf (6755399441055744 + k) (-6)
      (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

end Mathri.Exp
