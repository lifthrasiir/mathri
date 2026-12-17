/-
The reduction of the binary64 `exp10` without FMA (`Mathri.Exp10.e10nKer64`): `e10_red64`'s, with
`log10 2/4096` split as `L2H + L2L` where `L2H = N/2^43` has 30 bits, so that `kd·L2H` is exact:

    s  = RN(RN(x·INV) + SH),  kd = s - SH = k      as in `e10_red64`, |k| ≤ 4408863 < 2^23
    zh = x - kd·L2H                                exact: k·N < 2^53, and x - k·L2H is a
                                                    multiple of 2^-67 below 2^-14
    z  = zh - kd·L2L                                within 2^-68 + 2^-72 of x - k·log10 2/4096

(`e10n_z`). `L2L` is at most `2^-43`, so `kd·L2L` is below `2^-20` and its rounding below
`2^-73`; `L2H + L2L` is within `2^-96` of `log10 2/4096` (`E10nRedInst`).
-/
module

public import Mathri.Exp10.F64.Red
import Mathri.Exp2.F64.Err
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of the kernel without FMA: the FMA kernel's, and `L2H + L2L ≈ log10 2/4096` with a
30-bit `L2H`. -/
structure E10nWords where
  E : E10Words
  wL2H : Nat
  wL2L : Nat

/-- The obligations on `L2H = N/2^43` and `L2L`. -/
structure E10nRedInst (En : E10nWords) (N : ℕ) (l2l : ℚ) : Prop where
  dec : (decodes En.wL2H ((N : ℚ) / 2 ^ 43) && decodes En.wL2L l2l) = true
  N_lt : N < 2 ^ 30
  l2 : Mathri.Real.ln2Hi / (4096 * ln10Lo) - 1 / 2 ^ 96 ≤ (N : ℚ) / 2 ^ 43 + l2l ∧
    (N : ℚ) / 2 ^ 43 + l2l ≤ Mathri.Real.ln2Lo / (4096 * ln10Hi) + 1 / 2 ^ 96
  l2l_le : |l2l| ≤ 1 / 2 ^ 43

/-- The reduced argument without FMA. -/
def e10nZ (En : E10nWords) (x : Binary64) : Binary64 :=
  let kd := x * d64 En.E.wInv + d64 Mathri.Exp.wSH52 - d64 Mathri.Exp.wSH52
  (x - kd * d64 En.wL2H) - kd * d64 En.wL2L

/-- `log10 2/4096` between the ends of the enclosures. -/
theorem log10_2_lohi : (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) ≤
    Real.log 2 / Real.log 10 / 4096 ∧
    Real.log 2 / Real.log 10 / 4096 ≤ (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have ht0 : (0 : ℝ) < ln10Lo := by unfold ln10Lo; norm_num
  constructor
  · rw [div_div]; exact div_le_div₀ (hl0.le.trans l1) l1 (by positivity) (by linarith only [t2])
  · rw [div_div]; exact div_le_div₀ (hl0.le.trans (l1.trans l2)) l2 (by positivity)
      (by linarith only [t1])

set_option maxRecDepth 8000 in
/-- The last steps of the reduction, on the integer `k`: `zh` exact and `z` within
`2^-68 + 2^-72` of `x - k·log10 2/4096`. -/
theorem e10n_z {En : E10nWords} {N : ℕ} {l2l : ℚ} (hN : E10nRedInst En N l2l) {x kd : Binary64}
    {k : ℤ} (hx : Fin64 x) (hkdf : Fin64 kd) (hkdv : val kd = k) (hka : |(k : ℝ)| ≤ 4408863)
    (hzt : |val x - k * (Real.log 2 / Real.log 10) / 4096| ≤
      30103 / 100000 / 4096 * (1 / 2 + 1 / 2 ^ 29))
    (hbig : k ≠ 0 → 1 / 32768 ≤ |val x|) :
    Fin64 ((x - kd * d64 En.wL2H) - kd * d64 En.wL2L) ∧
      |val ((x - kd * d64 En.wL2H) - kd * d64 En.wL2L) -
        (val x - k * (Real.log 2 / Real.log 10) / 4096)| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 72 := by
  set X := val x with hXd
  set L := Real.log 2 / Real.log 10 with hLd
  have hdec := hN.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨d1, d2⟩ := hdec
  obtain ⟨fH, vH⟩ := of_decodes d1
  obtain ⟨fL, vL⟩ := of_decodes d2
  push_cast at vH
  -- the constants against `log10 2`
  have hl2 : |(N : ℝ) / 2 ^ 43 + l2l - L / 4096| ≤ 1 / 2 ^ 96 := by
    obtain ⟨b1, b2⟩ := log10_2_lohi
    have j1 : (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) - 1 / 2 ^ 96 ≤ (N : ℝ) / 2 ^ 43 + l2l := by
      have := (Rat.cast_le (K := ℝ)).2 hN.l2.1; push_cast at this; exact this
    have j2 : (N : ℝ) / 2 ^ 43 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) + 1 / 2 ^ 96 := by
      have := (Rat.cast_le (K := ℝ)).2 hN.l2.2; push_cast at this; exact this
    rw [abs_le]; constructor <;> linarith only [j1, j2, b1, b2]
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hN.l2l_le; push_cast at this; exact this
  have hN30 : (N : ℝ) < 2 ^ 30 := by exact_mod_cast hN.N_lt
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- p1 = kd·L2H, exact
  have hkN : |(k : ℝ) * N| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hN0]
    have := mul_le_mul hka hN30.le hN0 (by norm_num); linarith only [this]
  have gp1 : OnGrid ((k : ℝ) * ((N : ℝ) / 2 ^ 43)) := by
    have hkN' : |((k * N : ℤ) : ℝ)| ≤ 2 ^ 53 := by push_cast; exact hkN
    rw [← Int.cast_abs] at hkN'
    have := onGrid_of_int_le (k * N) (-43) (by exact_mod_cast hkN') (by norm_num)
    rw [show ((k * N : ℤ) : ℝ) * 2 ^ (-43 : ℤ) = (k : ℝ) * ((N : ℝ) / 2 ^ 43) by
      push_cast; ring] at this
    exact this
  have hp1a : |(k : ℝ) * ((N : ℝ) / 2 ^ 43)| ≤ 2 ^ 11 := by
    rw [show (k : ℝ) * ((N : ℝ) / 2 ^ 43) = k * N / 2 ^ 43 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 43)]
    rw [div_le_iff₀ (by norm_num)]; linarith only [hkN]
  have fp1 : Fin64 (kd * d64 En.wL2H) := mul_fin hkdf fH (by
    rw [hkdv, vH]; refine hp1a.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have vp1 : val (kd * d64 En.wL2H) = k * ((N : ℝ) / 2 ^ 43) := by
    rw [mul_exact fp1 (by rw [hkdv, vH]; exact gp1), hkdv, vH]
  -- zh = x - p1, exact
  have hdh : |(k : ℝ) * (L / 4096 - (N : ℝ) / 2 ^ 43)| ≤ 4408863 * (1 / 2 ^ 43 + 1 / 2 ^ 96) := by
    refine pm hka ?_
    have e : L / 4096 - (N : ℝ) / 2 ^ 43 = -((N : ℝ) / 2 ^ 43 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : -(k : ℝ) * (((N * 2 ^ 23 : ℕ) : ℝ) / 2 ^ 66) + X =
      (X - k * L / 4096) + k * (L / 4096 - (N : ℝ) / 2 ^ 43) := by push_cast; ring
  have hzha : |-(k : ℝ) * (((N * 2 ^ 23 : ℕ) : ℝ) / 2 ^ 66) + X| < 1 / 16384 := by
    rw [ezh]; refine lt_of_le_of_lt (abs_add_le _ _) ?_; linarith only [hzt, hdh]
  have ezh' : X - k * ((N : ℝ) / 2 ^ 43) = -(k : ℝ) * (((N * 2 ^ 23 : ℕ) : ℝ) / 2 ^ 66) + X := by
    push_cast; ring
  have fzh : Fin64 (x - kd * d64 En.wL2H) := sub_fin hx fp1 (by
    rw [vp1, ezh']; refine hzha.le.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have vzh : val (x - kd * d64 En.wL2H) = X - k * ((N : ℝ) / 2 ^ 43) := by
    rw [sub_exact fzh (by rw [vp1, ezh']; exact e10_zh_grid (onGrid_val hx) k _ hzha hbig), vp1]
  -- p2 = RN(kd·L2L)
  have hp2r : |(k : ℝ) * l2l| ≤ 4408863 * (1 / 2 ^ 43) := pm hka hl2l
  obtain ⟨fp2, ep2, -⟩ := rn_mul (A := 4408863) (B := 1 / 2 ^ 43) hkdf fL
    (by rw [hkdv]; exact hka) (by rw [vL]; exact hl2l) (by norm_num)
  rw [hkdv, vL] at ep2
  replace ep2 : |val (kd * d64 En.wL2L) - k * l2l| ≤ u * |(k : ℝ) * l2l| + η := ep2
  have ep2' : |val (kd * d64 En.wL2L) - k * l2l| ≤ 1 / 2 ^ 73 := by
    have h1 : 1 / 2 ^ 53 * |(k : ℝ) * l2l| ≤ 1 / 2 ^ 53 * (4408863 * (1 / 2 ^ 43)) :=
      mul_le_mul_of_nonneg_left hp2r (by norm_num)
    rw [u_val] at ep2
    linarith only [ep2, h1, η_le]
  -- z = RN(zh - p2)
  have ezz : X - k * ((N : ℝ) / 2 ^ 43) - k * l2l - (X - k * L / 4096) =
      k * (L / 4096 - ((N : ℝ) / 2 ^ 43 + l2l)) := by ring
  have hdl : |(k : ℝ) * (L / 4096 - ((N : ℝ) / 2 ^ 43 + l2l))| ≤ 4408863 * (1 / 2 ^ 96) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have hzp : |val (x - kd * d64 En.wL2H) - val (kd * d64 En.wL2L) - (X - k * L / 4096)| ≤
      1 / 2 ^ 73 + 4408863 * (1 / 2 ^ 96) := by
    rw [vzh, show X - k * ((N : ℝ) / 2 ^ 43) - val (kd * d64 En.wL2L) - (X - k * L / 4096) =
      -(val (kd * d64 En.wL2L) - k * l2l) + (X - k * ((N : ℝ) / 2 ^ 43) - k * l2l -
        (X - k * L / 4096)) by ring, ezz]
    refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [ep2', hdl]
  have hza : |val (x - kd * d64 En.wL2H) - val (kd * d64 En.wL2L)| ≤ 1 / 16384 := by
    have := abs_le_of_sub hzp; linarith only [this, hzt]
  have fz : Fin64 ((x - kd * d64 En.wL2H) - kd * d64 En.wL2L) := sub_fin fzh fp2 (by
    refine hza.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  refine ⟨fz, ?_⟩
  have hr := rnd_m14 hza
  rw [← sub_val fz] at hr
  rw [show val ((x - kd * d64 En.wL2H) - kd * d64 En.wL2L) - (X - k * L / 4096) =
    (val ((x - kd * d64 En.wL2H) - kd * d64 En.wL2L) -
      (val (x - kd * d64 En.wL2H) - val (kd * d64 En.wL2L))) +
      (val (x - kd * d64 En.wL2H) - val (kd * d64 En.wL2L) - (X - k * L / 4096)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hr, hzp]

end Mathri.Exp10
