/-
The reduction of the binary64 `exp10_p1` (`Mathri.Exp10.e10P1Fast`): for a finite binary64 `x` with
`|x| < 304`,

    s  = fma(x, INV, SH)         is SH + n with |x·256·log2 10 - n| ≤ 1/2 + 2^-35 (`SH = 1.5·2^52`)
    n  = s - SH                  exactly
    zh = fma(-n, L2H, x)         exactly x - n·L2H
    z  = fma(-n, L2L, zh)        within 2^-64 + 2^-97 of x - n·log10 2/256

and the word of `s` ends in `n` (`e10P1_red`): the reduction of the binary64 `exp_p1`
(`Mathri.Exp.efP1_red`) with `log10 2` in place of `log 2`. `zh` is exact because `L2H` is a
multiple of `2^-62` and `x` one of `2^-63` unless `n = 0`. The obligations on the constants
(`E10P1RedInst`) are checked against the enclosures of `log 10` and `log 2`.
-/
module

public import Mathri.Exp10.F64.P1.Fn
public import Mathri.Exp10.Real
public import Mathri.Exp.F64.Red
import Mathri.Exp10.F64.Red
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52 wSH52_spec)

set_option exponentiation.threshold 2000

/-- The obligations on `INV ≈ 256·log2 10` and `L2H + L2L ≈ log10 2/256`, with `L2H = M/2^62`. -/
structure E10P1RedInst (V : E10P1Words) (inv : ℚ) (M : ℕ) (l2l : ℚ) : Prop where
  dec : (decodes V.wInv inv && decodes V.wL2H ((M : ℚ) / 2 ^ 62) && decodes V.wL2L l2l) = true
  M_lt : M < 2 ^ 53
  inv : 256 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 44 ≤ inv ∧
    inv ≤ 256 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 44
  l2 : Mathri.Real.ln2Hi / (256 * ln10Lo) - 1 / 2 ^ 116 ≤ (M : ℚ) / 2 ^ 62 + l2l ∧
    (M : ℚ) / 2 ^ 62 + l2l ≤ Mathri.Real.ln2Lo / (256 * ln10Hi) + 1 / 2 ^ 116
  l2l_le : |l2l| ≤ 1 / 2 ^ 66

/-- The constants against `log2 10` and `log10 2`. -/
private theorem e10P1_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
    (hinv : 256 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 44 ≤ inv ∧
      inv ≤ 256 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 44)
    (hl2 : Mathri.Real.ln2Hi / (256 * ln10Lo) - 1 / 2 ^ 116 ≤ (M : ℚ) / 2 ^ 62 + l2l ∧
      (M : ℚ) / 2 ^ 62 + l2l ≤ Mathri.Real.ln2Lo / (256 * ln10Hi) + 1 / 2 ^ 116) :
    |(inv : ℝ) - 256 * (Real.log 10 / Real.log 2)| ≤ 1 / 2 ^ 44 ∧
      |(M : ℝ) / 2 ^ 62 + l2l - Real.log 2 / Real.log 10 / 256| ≤ 1 / 2 ^ 116 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have ht0 : (0 : ℝ) < ln10Lo := by unfold ln10Lo; norm_num
  have hL0 : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
  have a1 : (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ Real.log 10 / Real.log 2 :=
    div_le_div₀ (ht0.le.trans t1) t1 hL0 l2
  have a2 : Real.log 10 / Real.log 2 ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo :=
    div_le_div₀ (ht0.le.trans (t1.trans t2)) t2 hl0 l1
  have b1 : (Mathri.Real.ln2Lo : ℝ) / (256 * ln10Hi) ≤ Real.log 2 / Real.log 10 / 256 := by
    rw [div_div]; exact div_le_div₀ hL0.le l1 (by positivity) (by linarith only [t2])
  have b2 : Real.log 2 / Real.log 10 / 256 ≤ (Mathri.Real.ln2Hi : ℝ) / (256 * ln10Lo) := by
    rw [div_div]; exact div_le_div₀ (hl0.le.trans (l1.trans l2)) l2 (by positivity)
      (by linarith only [t1])
  have i1 : 256 * ((ln10Hi : ℝ) / Mathri.Real.ln2Lo) - 1 / 2 ^ 44 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 256 * ((ln10Lo : ℝ) / Mathri.Real.ln2Hi) + 1 / 2 ^ 44 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / (256 * ln10Lo) - 1 / 2 ^ 116 ≤ (M : ℝ) / 2 ^ 62 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (M : ℝ) / 2 ^ 62 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (256 * ln10Hi) + 1 / 2 ^ 116 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, b2]
    · linarith only [j2, b1]

set_option maxHeartbeats 1000000 in
/-- `s = RN(x·c + SH)` is `SH + n` with `n` an integer nearest to `x·c`. -/
private theorem e10P1_s {x c : Binary64} {X C : ℝ} (hx : Fin64 x) (hc : Fin64 c) (hXv : val x = X)
    (hCv : val c = C) (hX : |X| ≤ 304) (hC : |C| ≤ 851) :
    ∃ n : ℤ, -259072 ≤ n ∧ n ≤ 259072 ∧ |(n : ℝ) - X * C| ≤ 1 / 2 ∧
      Fin64 (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) ∧
      val (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) = n ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x c (d64 wSH52)) : ℤ) % 4503599627370496 =
        2251799813685248 + n := by
  obtain ⟨hSf, hSv⟩ := wSH52_spec
  have hXC : |X * C| ≤ 259000 := (pm hX hC).trans (by norm_num)
  have hsf : Fin64 (ExecFloat.Binary.fma x c (d64 wSH52)) := fma_fin hx hc hSf (by
    rw [hSv, hXv, hCv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]
    have hb : (259000 : ℝ) + 6755399441055744 ≤ 2 ^ (1023 : ℤ) :=
      le_trans (by norm_num : (259000 : ℝ) + 6755399441055744 ≤ 2 ^ (64 : ℤ))
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    linarith only [hXC, hb])
  set p := X * C with hpd
  have hpa' := abs_le.1 hXC
  set SH : ℝ := 6755399441055744 with hSHd
  have hsv : val (ExecFloat.Binary.fma x c (d64 wSH52)) = Model.roundAt fmt (p + SH) := by
    rw [fma_val hsf, hSv, hXv, hCv]
  -- the nearest integer
  set k0 : ℤ := ⌊p + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ p + 1 / 2 := Int.floor_le _
  have hk0b : p + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -259002 < k0 := by
    have : (-259002 : ℝ) < k0 := by linarith only [hk0b, hpa'.1]
    exact_mod_cast this
  have hk0hi : k0 < 259002 := by
    have : (k0 : ℝ) < 259002 := by linarith only [hk0a, hpa'.2]
    exact_mod_cast this
  have hg : OnGrid (SH + k0) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have hnear := round_nearest hg (p + SH)
  have hgz : |SH + k0 - (p + SH)| ≤ 1 / 2 := by
    rw [show SH + k0 - (p + SH) = k0 - p by ring, abs_le]
    constructor <;> linarith only [hk0a, hk0b]
  rw [← hsv] at hnear
  have hs1 : |val (ExecFloat.Binary.fma x c (d64 wSH52)) - (p + SH)| ≤ 1 / 2 := hnear.trans hgz
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (ExecFloat.Binary.fma x c (d64 wSH52))| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at this; linarith only [this, hpa'.1])]
    rw [hSHd] at this; linarith only [this, hpa'.1]
  obtain ⟨m, hm⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (p + SH)) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hm
  set n : ℤ := m - 6755399441055744 with hnd
  have hsn : val (ExecFloat.Binary.fma x c (d64 wSH52)) = SH + n := by
    rw [hm, hnd, hSHd]; push_cast; ring
  have hnp : |(n : ℝ) - p| ≤ 1 / 2 := by
    rw [hsn, show SH + n - (p + SH) = (n : ℝ) - p by ring] at hs1; exact hs1
  have hna : |(n : ℝ)| ≤ 259001 := by
    have := abs_le_of_sub hnp; linarith only [this, hXC]
  have hn1 : -259072 ≤ n := by
    have : (-259001 : ℝ) ≤ n := (abs_le.1 hna).1
    have : (-259001 : ℤ) ≤ n := by exact_mod_cast this
    omega
  have hn2 : n ≤ 259072 := by
    have : (n : ℝ) ≤ 259001 := (abs_le.1 hna).2
    have : n ≤ (259001 : ℤ) := by exact_mod_cast this
    omega
  -- n = s - SH, exactly
  have hndf : Fin64 (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) := sub_fin hsf hSf (by
    rw [hsn, hSv, show SH + n - 6755399441055744 = (n : ℝ) by rw [hSHd]; ring,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    refine hna.trans ?_; norm_num)
  have hndv : val (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) = n := by
    have e : val (ExecFloat.Binary.fma x c (d64 wSH52)) - val (d64 wSH52) = n := by
      rw [hsn, hSv, hSHd]; ring
    rw [sub_exact hndf (by rw [e]; exact onGrid_int n (by rw [abs_lt]; constructor <;> omega)), e]
  refine ⟨n, hn1, hn2, hnp, hndf, hndv, ?_⟩
  have := toNatBits_mod_normal (ExecFloat.Binary.fma x c (d64 wSH52)) hsf m 0
    (by rw [hm, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
  rw [this]; omega

set_option maxRecDepth 20000 in
/-- `x - n·L2H` is a binary64 value: `L2H` is a multiple of `2^-62`, and `x` one of `2^-63`
unless `n = 0`. -/
theorem e10P1_zh_grid {X : ℝ} (hX : OnGrid X) (n : ℤ) (M : ℕ)
    (hlt : |-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X| < 1 / 1024)
    (hbig : n ≠ 0 → 1 / 2048 ≤ |X|) :
    OnGrid (-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X) := by
  by_cases hn0 : n = 0
  · rw [hn0]; simpa using hX
  obtain ⟨m, hm⟩ := exists_int_of_le hX (-11)
    (by rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 by norm_num]; exact hbig hn0)
  rw [show (-11 : ℤ) - 52 = -63 by norm_num] at hm
  set N : ℤ := m - 2 * n * M with hN
  have h63 : (2 : ℝ) ^ (-63 : ℤ) = 1 / 2 ^ 63 := by norm_num
  have e : -(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X = N * 2 ^ (-63 : ℤ) := by
    rw [hm, hN, h63]; push_cast; ring
  refine ⟨N, -63, e, ?_, by norm_num⟩
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-63 : ℤ)), h63] at hlt
  have hN53 : |(N : ℝ)| < 2 ^ 53 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 63)
    norm_num at this hlt; linarith only [this, hlt]
  rw [← Int.cast_abs] at hN53; exact_mod_cast hN53

/-- The real part of the reduction: `zt = x - n·log10 2/256` and the bounds on it. -/
theorem e10P1_zt {X L Y : ℝ} {n : ℤ} (hL1 : 30102 / 100000 < L) (hL2 : L < 30103 / 100000)
    (hY : X = L * Y) (hn : |(n : ℝ) - 256 * Y| ≤ 1 / 2 + 1 / 2 ^ 29) :
    |X - n * L / 256| ≤ 58795 / 10 ^ 8 ∧ (n ≠ 0 → 1 / 2048 ≤ |X|) := by
  have e : X - n * L / 256 = L / 256 * (256 * Y - n) := by rw [hY]; ring
  constructor
  · rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 256), abs_sub_comm]
    have := mul_le_mul (show L / 256 ≤ 30103 / 100000 / 256 by linarith only [hL2]) hn
      (abs_nonneg _) (by norm_num)
    linarith only [this]
  · intro hn0
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 : 1 / 2 - 1 / 2 ^ 29 ≤ |256 * Y| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (256 * Y); linarith only [this, hn1, hn]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at h1
    rw [hY, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have := mul_le_mul hL1.le (show (1 / 2 - 1 / 2 ^ 29) / 256 ≤ |Y| by linarith only [h1])
      (by norm_num) (by linarith only [hL1])
    linarith only [this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem e10P1_red {V : E10P1Words} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : E10P1RedInst V inv M l2l)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    ∃ n : ℤ, -259072 ≤ n ∧ n ≤ 259072 ∧
      Fin64 (e10P1Z V x (ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52))) ∧
      |val (e10P1Z V x (ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52))) -
          (val x - n * (Real.log 2 / Real.log 10) / 256)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / Real.log 10) / 256| ≤ 58795 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52)) : ℤ) %
        4503599627370496 = 2251799813685248 + n := by
  set X := val x with hXd
  set L := Real.log 2 / Real.log 10 with hLd
  obtain ⟨hL1, hL2⟩ := log10_2_mem
  obtain ⟨g1, g2⟩ := log2_10_mem
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, hl2⟩ := e10P1_consts hR.inv hR.l2
  rw [show Real.log 2 / Real.log 10 / 256 = L / 256 by rw [hLd]] at hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 66 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hXa : |X| ≤ 304 := hxa.le
  have hIa : |(inv : ℝ)| ≤ 851 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, g1, g2]
  obtain ⟨n, hn1, hn2, hnXC, hndf, hndv, hmod⟩ := e10P1_s hx fI rfl vI hXa hIa
  set nd := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52) - d64 wSH52 with hndd
  have hna : |(n : ℝ)| ≤ 259072 := by
    rw [abs_le]; constructor
    · have : (-259072 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith only [this]
    · exact_mod_cast hn2
  -- n against X·log2 10
  set Y := X * (Real.log 10 / Real.log 2) with hYd
  have hY : X = L * Y := by
    rw [hYd, hLd]
    have : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    field_simp
  have hn : |(n : ℝ) - 256 * Y| ≤ 1 / 2 + 1 / 2 ^ 35 := by
    have h1 : |X * inv - X * (256 * (Real.log 10 / Real.log 2))| ≤ 304 * (1 / 2 ^ 44) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (n : ℝ) - 256 * Y = ((n : ℝ) - X * inv) +
        (X * inv - X * (256 * (Real.log 10 / Real.log 2))) := by rw [hYd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hnXC, h1]
  obtain ⟨hzt, hbig⟩ := e10P1_zt hL1 hL2 hY (hn.trans (by norm_num))
  -- zh = x - n·L2H, exactly
  have hndn : val (-nd) = -n := by rw [val_neg hndf, hndv]
  have hdl : |(n : ℝ) * (L / 256 - ((M : ℝ) / 2 ^ 62 + l2l))| ≤ 259072 * (1 / 2 ^ 116) := by
    refine pm hna ?_; rw [abs_sub_comm]; exact hl2
  have hdh : |(n : ℝ) * (L / 256 - (M : ℝ) / 2 ^ 62)| ≤ 259072 * (1 / 2 ^ 66 + 1 / 2 ^ 116) := by
    refine pm hna ?_
    have e : L / 256 - (M : ℝ) / 2 ^ 62 = -((M : ℝ) / 2 ^ 62 + l2l - L / 256) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : -(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X =
      (X - n * L / 256) + n * (L / 256 - (M : ℝ) / 2 ^ 62) := by ring
  have hzha : |-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X| < 1 / 1024 := by
    rw [ezh]; refine lt_of_le_of_lt (abs_add_le _ _) ?_; linarith only [hzt, hdh]
  have hzhf : Fin64 (ExecFloat.Binary.fma (-nd) (d64 V.wL2H) x) :=
    fma_fin (neg_fin hndf) fH hx (by
      rw [hndn, vH]; refine hzha.le.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hzhv : val (ExecFloat.Binary.fma (-nd) (d64 V.wL2H) x) =
      -(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X := by
    rw [fma_exact hzhf (by rw [hndn, vH]; exact e10P1_zh_grid (onGrid_val hx) n M hzha hbig),
      hndn, vH]
  -- z
  set zh := ExecFloat.Binary.fma (-nd) (d64 V.wL2H) x with hzhd
  have ez : -(n : ℝ) * l2l + (-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X) =
      (X - n * L / 256) + n * (L / 256 - ((M : ℝ) / 2 ^ 62 + l2l)) := by ring
  have hza : |-(n : ℝ) * l2l + (-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X)| ≤ 2 ^ ((-11 : ℤ) + 1) := by
    rw [ez, show (2 : ℝ) ^ ((-11 : ℤ) + 1) = 1 / 1024 by norm_num]
    refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdl]
  have hzf : Fin64 (ExecFloat.Binary.fma (-nd) (d64 V.wL2L) zh) :=
    fma_fin (neg_fin hndf) fL hzhf (by
      rw [hndn, vL, hzhv]; refine hza.trans ?_
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hzv := fma_val hzf
  rw [hndn, vL, hzhv] at hzv
  have hr := rnd_binade _ (-11) (by norm_num) hza
  rw [← hzv, show (2 : ℝ) ^ ((-11 : ℤ) - 53) = 1 / 2 ^ 64 by norm_num] at hr
  have hη : η ≤ 1 / 2 ^ 98 := by
    rw [show (1 : ℝ) / 2 ^ 98 = 2 ^ (-98 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨n, hn1, hn2, hzf, ?_, hzt, hmod⟩
  have e : val (ExecFloat.Binary.fma (-nd) (d64 V.wL2L) zh) - (X - n * L / 256) =
      (val (ExecFloat.Binary.fma (-nd) (d64 V.wL2L) zh) -
        (-(n : ℝ) * l2l + (-(n : ℝ) * ((M : ℝ) / 2 ^ 62) + X))) +
        n * (L / 256 - ((M : ℝ) / 2 ^ 62 + l2l)) := by rw [ez]; ring
  show |val (ExecFloat.Binary.fma (-nd) (d64 V.wL2L) zh) - (X - n * L / 256)| ≤ _
  rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hr, hdl, hη]

end Mathri.Exp10
