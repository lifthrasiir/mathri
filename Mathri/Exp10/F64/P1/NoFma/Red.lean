/-
The reduction of the binary64 `exp10_p1` without FMA (`Mathri.Exp10.e10P1nFast`): for a finite
binary64 `x` with `|x| < 304`,

    s  = RN(RN(x·INV) + SH)      is SH + n with |x·256·log2 10 - n| ≤ 1/2 + 2^-29 (`SH = 1.5·2^52`)
    n  = s - SH                  exactly
    zh = x - n·L2H               exact: L2H = N/2^42 has 33 bits and |n| < 2^18, and x - n·L2H is
                                 a multiple of 2^-63 below 2^-10
    z  = zh - n·L2L              within 2^-64 + 2^-72 of x - n·log10 2/256

and the word of `s` ends in `n` (`e10P1n_red`): the reduction of the binary64 `exp_p1` without FMA
(`Mathri.Exp.efP1n_red`) with `log10 2` in place of `log 2`. `L2L` is at most `2^-41`, so `n·L2L`
is below `2^-23` and its rounding below `2^-76`; `L2H + L2L` is within `2^-94` of `log10 2/256`
(`E10P1nRedInst`, checked against the enclosures of `log 10` and `log 2`).
-/
module

public import Mathri.Exp10.F64.P1.NoFma.Fn
public import Mathri.Exp10.F64.P1.Red
import Mathri.Exp10.F64.Red
import Mathri.Exp2.F64.Err
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52 ef64_s)

set_option exponentiation.threshold 2000

/-- The obligations on `INV ≈ 256·log2 10` and `L2H + L2L ≈ log10 2/256`, with a 33-bit
`L2H = N/2^42`. -/
structure E10P1nRedInst (V : E10P1Words) (inv : ℚ) (N : ℕ) (l2l : ℚ) : Prop where
  dec : (decodes V.wInv inv && decodes V.wL2H ((N : ℚ) / 2 ^ 42) && decodes V.wL2L l2l) = true
  N_lt : N < 2 ^ 33
  inv : 256 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 44 ≤ inv ∧
    inv ≤ 256 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 44
  l2 : Mathri.Real.ln2Hi / (256 * ln10Lo) - 1 / 2 ^ 94 ≤ (N : ℚ) / 2 ^ 42 + l2l ∧
    (N : ℚ) / 2 ^ 42 + l2l ≤ Mathri.Real.ln2Lo / (256 * ln10Hi) + 1 / 2 ^ 94
  l2l_le : |l2l| ≤ 1 / 2 ^ 41

/-- The constants against `log2 10` and `log10 2`. -/
private theorem e10P1n_consts {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hinv : 256 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 44 ≤ inv ∧
      inv ≤ 256 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 44)
    (hl2 : Mathri.Real.ln2Hi / (256 * ln10Lo) - 1 / 2 ^ 94 ≤ (N : ℚ) / 2 ^ 42 + l2l ∧
      (N : ℚ) / 2 ^ 42 + l2l ≤ Mathri.Real.ln2Lo / (256 * ln10Hi) + 1 / 2 ^ 94) :
    |(inv : ℝ) - 256 * (Real.log 10 / Real.log 2)| ≤ 1 / 2 ^ 44 ∧
      |(N : ℝ) / 2 ^ 42 + l2l - Real.log 2 / Real.log 10 / 256| ≤ 1 / 2 ^ 94 := by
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
  have j1 : (Mathri.Real.ln2Hi : ℝ) / (256 * ln10Lo) - 1 / 2 ^ 94 ≤ (N : ℝ) / 2 ^ 42 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (N : ℝ) / 2 ^ 42 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (256 * ln10Hi) + 1 / 2 ^ 94 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, b2]
    · linarith only [j2, b1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem e10P1n_red {V : E10P1Words} {inv : ℚ} {N : ℕ} {l2l : ℚ} (hR : E10P1nRedInst V inv N l2l)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    ∃ n : ℤ, -259072 ≤ n ∧ n ≤ 259072 ∧
      Fin64 (e10P1nZ V x) ∧
      |val (e10P1nZ V x) - (val x - n * (Real.log 2 / Real.log 10) / 256)| ≤
        1 / 2 ^ 64 + 1 / 2 ^ 72 ∧
      |val x - n * (Real.log 2 / Real.log 10) / 256| ≤ 58795 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits (x * d64 V.wInv + d64 wSH52) : ℤ) % 4503599627370496 =
        2251799813685248 + n := by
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
  obtain ⟨hinv, hl2⟩ := e10P1n_consts hR.inv hR.l2
  rw [show Real.log 2 / Real.log 10 / 256 = L / 256 by rw [hLd]] at hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 41 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hN33 : (N : ℝ) < 2 ^ 33 := by exact_mod_cast hR.N_lt
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hXa : |X| ≤ 304 := hxa.le
  have hIa : |(inv : ℝ)| ≤ 851 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, g1, g2]
  obtain ⟨n, -, hnXC, hndf, hndv, hmod⟩ :=
    ef64_s hx fI rfl vI (hXa.trans (by norm_num)) (hIa.trans (by norm_num))
  set nd := x * d64 V.wInv + d64 wSH52 - d64 wSH52 with hndd
  have hXC : |X * inv| ≤ 259000 := (pm hXa hIa).trans (by norm_num)
  have hna : |(n : ℝ)| ≤ 259072 := by
    have := abs_le_of_sub hnXC; linarith only [this, hXC]
  have hn1 : -259072 ≤ n := by
    have : (-259072 : ℝ) ≤ n := (abs_le.1 hna).1
    exact_mod_cast this
  have hn2 : n ≤ 259072 := by
    have : (n : ℝ) ≤ 259072 := (abs_le.1 hna).2
    exact_mod_cast this
  -- n against X·log2 10
  set Y := X * (Real.log 10 / Real.log 2) with hYd
  have hY : X = L * Y := by
    rw [hYd, hLd]
    have : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    field_simp
  have hn : |(n : ℝ) - 256 * Y| ≤ 1 / 2 + 1 / 2 ^ 29 := by
    have h1 : |X * inv - X * (256 * (Real.log 10 / Real.log 2))| ≤ 304 * (1 / 2 ^ 44) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (n : ℝ) - 256 * Y = ((n : ℝ) - X * inv) +
        (X * inv - X * (256 * (Real.log 10 / Real.log 2))) := by rw [hYd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hnXC, h1]
  obtain ⟨hzt, hbig⟩ := e10P1_zt hL1 hL2 hY hn
  -- p1 = nd·L2H, exact
  have hnN : |(n : ℝ) * N| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hN0]
    have := mul_le_mul hna hN33.le hN0 (by norm_num); linarith only [this]
  have gp1 : OnGrid ((n : ℝ) * ((N : ℝ) / 2 ^ 42)) := by
    have hnN' : |((n * N : ℤ) : ℝ)| ≤ 2 ^ 53 := by push_cast; exact hnN
    rw [← Int.cast_abs] at hnN'
    have := onGrid_of_int_le (n * N) (-42) (by exact_mod_cast hnN') (by norm_num)
    rw [show ((n * N : ℤ) : ℝ) * 2 ^ (-42 : ℤ) = (n : ℝ) * ((N : ℝ) / 2 ^ 42) by
      push_cast; ring] at this
    exact this
  have hp1a : |(n : ℝ) * ((N : ℝ) / 2 ^ 42)| ≤ 2 ^ 11 := by
    rw [show (n : ℝ) * ((N : ℝ) / 2 ^ 42) = n * N / 2 ^ 42 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 42)]
    rw [div_le_iff₀ (by norm_num)]; linarith only [hnN]
  have fp1 : Fin64 (nd * d64 V.wL2H) := mul_fin hndf fH (by
    rw [hndv, vH]; refine hp1a.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have vp1 : val (nd * d64 V.wL2H) = n * ((N : ℝ) / 2 ^ 42) := by
    rw [mul_exact fp1 (by rw [hndv, vH]; exact gp1), hndv, vH]
  -- zh = x - p1, exact
  have hdh : |(n : ℝ) * (L / 256 - (N : ℝ) / 2 ^ 42)| ≤ 259072 * (1 / 2 ^ 41 + 1 / 2 ^ 94) := by
    refine pm hna ?_
    have e : L / 256 - (N : ℝ) / 2 ^ 42 = -((N : ℝ) / 2 ^ 42 + l2l - L / 256) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : -(n : ℝ) * (((N * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 62) + X =
      (X - n * L / 256) + n * (L / 256 - (N : ℝ) / 2 ^ 42) := by push_cast; ring
  have hzha : |-(n : ℝ) * (((N * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 62) + X| < 1 / 1024 := by
    rw [ezh]; refine lt_of_le_of_lt (abs_add_le _ _) ?_; linarith only [hzt, hdh]
  have ezh' : X - n * ((N : ℝ) / 2 ^ 42) = -(n : ℝ) * (((N * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 62) + X := by
    push_cast; ring
  have fzh : Fin64 (x - nd * d64 V.wL2H) := sub_fin hx fp1 (by
    rw [vp1, ezh']; refine hzha.le.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have vzh : val (x - nd * d64 V.wL2H) = X - n * ((N : ℝ) / 2 ^ 42) := by
    rw [sub_exact fzh (by rw [vp1, ezh']; exact e10P1_zh_grid (onGrid_val hx) n _ hzha hbig), vp1]
  -- p2 = RN(nd·L2L)
  obtain ⟨fp2, ep2, -⟩ := rn_mul (A := 259072) (B := 1 / 2 ^ 41) hndf fL
    (by rw [hndv]; exact hna) (by rw [vL]; exact hl2l) (by norm_num)
  rw [hndv, vL] at ep2
  have hp2r : |(n : ℝ) * l2l| ≤ 259072 * (1 / 2 ^ 41) := pm hna hl2l
  have ep2' : |val (nd * d64 V.wL2L) - n * l2l| ≤ 1 / 2 ^ 75 := by
    have h1 : 1 / 2 ^ 53 * |(n : ℝ) * l2l| ≤ 1 / 2 ^ 53 * (259072 * (1 / 2 ^ 41)) :=
      mul_le_mul_of_nonneg_left hp2r (by norm_num)
    rw [u_val] at ep2
    linarith only [ep2, h1, η_le]
  -- z = RN(zh - p2)
  have ezz : X - n * ((N : ℝ) / 2 ^ 42) - n * l2l - (X - n * L / 256) =
      n * (L / 256 - ((N : ℝ) / 2 ^ 42 + l2l)) := by ring
  have hdl : |(n : ℝ) * (L / 256 - ((N : ℝ) / 2 ^ 42 + l2l))| ≤ 259072 * (1 / 2 ^ 94) := by
    refine pm hna ?_; rw [abs_sub_comm]; exact hl2
  have hzp : |val (x - nd * d64 V.wL2H) - val (nd * d64 V.wL2L) - (X - n * L / 256)| ≤
      1 / 2 ^ 75 + 259072 * (1 / 2 ^ 94) := by
    rw [vzh, show X - n * ((N : ℝ) / 2 ^ 42) - val (nd * d64 V.wL2L) - (X - n * L / 256) =
      -(val (nd * d64 V.wL2L) - n * l2l) + (X - n * ((N : ℝ) / 2 ^ 42) - n * l2l -
        (X - n * L / 256)) by ring, ezz]
    refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [ep2', hdl]
  have hza : |val (x - nd * d64 V.wL2H) - val (nd * d64 V.wL2L)| ≤ 2 ^ ((-11 : ℤ) + 1) := by
    rw [show (2 : ℝ) ^ ((-11 : ℤ) + 1) = 1 / 1024 by norm_num]
    have := abs_le_of_sub hzp; linarith only [this, hzt]
  have fz : Fin64 ((x - nd * d64 V.wL2H) - nd * d64 V.wL2L) := sub_fin fzh fp2 (by
    refine hza.trans ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hr := rnd_binade _ (-11) (by norm_num) hza
  rw [← sub_val fz, show (2 : ℝ) ^ ((-11 : ℤ) - 53) = 1 / 2 ^ 64 by norm_num] at hr
  have hη : η ≤ 1 / 2 ^ 98 := by
    rw [show (1 : ℝ) / 2 ^ 98 = 2 ^ (-98 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨n, hn1, hn2, fz, ?_, hzt, hmod⟩
  show |val ((x - nd * d64 V.wL2H) - nd * d64 V.wL2L) - (X - n * L / 256)| ≤ _
  rw [show val ((x - nd * d64 V.wL2H) - nd * d64 V.wL2L) - (X - n * L / 256) =
    (val ((x - nd * d64 V.wL2H) - nd * d64 V.wL2L) -
      (val (x - nd * d64 V.wL2H) - val (nd * d64 V.wL2L))) +
      (val (x - nd * d64 V.wL2H) - val (nd * d64 V.wL2L) - (X - n * L / 256)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hr, hzp, hη]

end Mathri.Exp10
