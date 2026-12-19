/-
The fast path of the binary32 `exp10f_p6` and `exp10f_p16` without FMA, on `|x| < 37.5`, all in
binary32: that of `expf_p6` without FMA (`Mathri.Exp.epFastN`) with the constants of base 10:

    t  = x·L2T + 1.5·2^23           -- 1.5·2^23 + n, n = round(RN(x·L2T)) ∈ [-125, 125]
    n  = t - 1.5·2^23               -- exact
    r  = (x - n·LG2H) - n·LG2L      -- n·LG2H and x - n·LG2H exact; within 2^-26 of x - n·log10 2
    s  = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^n (`Mathri.Exp2.e2pScale`)
    p·s                             -- p = K(r) ≈ 10^r (the kernel), exact

`LG2H = 0x1.344p-2` has 11 significant bits, so `n·LG2H` is exact for `|n| < 2^13`, and
`x - n·LG2H` is a multiple of `2^-26` below `0.16`; `LG2H + LG2L` is within `2^-43` of `log10 2`.
The rounding of `x·L2T` moves `n` by at most `2^-17` off `x·log2 10 ± 1/2`, so `|r| ≤ 0.15052` as
with FMA. The fast path is within `εk + 2^-24` of `10^x`, relatively (`e10pFastN_spec`): the
reduction's `2^-26` moves `10^r` by less than `2^-24`.
-/
module

public import Mathri.Exp10.F32.PnRed

@[expose] public section

namespace Mathri.Exp10

open Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `LG2H = 0x1.344p-2`, 11 significant bits. -/
def cLG2HN : Binary32 := ExecFloat.Binary.ofNatBits 0x3e9a2000
/-- `LG2L = 0x1.3509f8p-18`: `LG2H + LG2L ≈ log10 2`. -/
def cLG2LN : Binary32 := ExecFloat.Binary.ofNatBits 0x369a84fc

/-- The fast path on `|x| < 37.5`, on the kernel `K`, without FMA. -/
def e10pFastN (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := x * cL2T + Mathri.Pi.c15
  let n := t - Mathri.Pi.c15
  K ((x - n * cLG2HN) - n * cLG2LN) * e2pScale t

private theorem cLG2HN_dec : Fin32 cLG2HN ∧ val cLG2HN = 1233 / 4096 := by
  have h := Mathri.F32.of_decodes (w := 0x3e9a2000) (q := 1233 / 4096) (by decide +kernel)
  push_cast at h; exact h

private theorem cLG2LN_dec : Fin32 cLG2LN ∧ val cLG2LN = 2531647 / 549755813888 := by
  have h := Mathri.F32.of_decodes (w := 0x369a84fc) (q := 2531647 / 549755813888)
    (by decide +kernel)
  push_cast at h; exact h

/-- The facts on `log10 2` the reduction uses. -/
private theorem lg_factsN :
    |1233 / 4096 + 2531647 / 549755813888 - Real.log 2 / Real.log 10| ≤ 1 / 2 ^ 43 ∧
      |1233 / 4096 - Real.log 2 / Real.log 10| ≤ 1 / 200000 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have h0 := log10_pos
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  unfold ln10Lo at t1
  unfold ln10Hi at t2
  push_cast at l1 l2 t1 t2
  have e1 : 1233 / 4096 + 2531647 / 549755813888 - Real.log 2 / Real.log 10 =
      ((1233 / 4096 + 2531647 / 549755813888) * Real.log 10 - Real.log 2) / Real.log 10 := by
    field_simp
  have e2 : 1233 / 4096 - Real.log 2 / Real.log 10 =
      (1233 / 4096 * Real.log 10 - Real.log 2) / Real.log 10 := by field_simp
  rw [e1, e2, abs_div, abs_div, abs_of_pos h0, div_le_iff₀ h0, div_le_iff₀ h0]
  constructor
  · rw [abs_le]; constructor <;> nlinarith only [l1, l2, t1, t2]
  · rw [abs_le]; constructor <;> nlinarith only [l1, l2, t1, t2]

/-! ## The reduction -/

/-- `t` and `n`: `t = 1.5·2^23 + n` with `|x·L2T - n| ≤ 1/2 + 2^-17` and `|n| ≤ 125`. -/
private theorem e10pRedN_t {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    ∃ n : ℤ, |n| ≤ 125 ∧ |val x * (1741647 / 524288) - n| ≤ 1 / 2 + 1 / 2 ^ 17 ∧
      Fin32 (x * cL2T + Mathri.Pi.c15) ∧ val (x * cL2T + Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) ∧
      val (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) = n := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hIf, hIv⟩ := cL2T_dec
  set X := val x with hXd
  have hXI : |X * (1741647 / 524288)| < 125 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 524288)]
    calc |X| * (1741647 / 524288) < 75 / 2 * (1741647 / 524288) :=
          mul_lt_mul_of_pos_right h (by norm_num)
      _ < 125 := by norm_num
  -- `a = RN(x·L2T)`
  have haf : Fin32 (x * cL2T) := mul_fin hx hIf (by
    rw [hIv]; exact hXI.le.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hae := mul_err haf
  rw [hIv] at hae
  have hea : |val (x * cL2T) - X * (1741647 / 524288)| ≤ 1 / 2 ^ 17 := by
    have h1 : u * |X * (1741647 / 524288)| ≤ u * 125 :=
      mul_le_mul_of_nonneg_left hXI.le (by positivity)
    have : u * 125 + η ≤ 1 / 2 ^ 17 := by rw [u_eq, η_eq]; norm_num
    linarith only [hae, h1, this]
  set a := val (x * cL2T) with had
  have hea' := abs_le.1 hea
  have hXI' := abs_lt.1 hXI
  obtain ⟨m, hm, hd, -, -⟩ := Mathri.Pi.round_int (y := a + 12582912) 0 le_rfl
    (by norm_num; linarith only [hXI'.1, hea'.1]) (by norm_num; linarith only [hXI'.2, hea'.2])
  rw [zpow_zero, mul_one, mul_one] at hm
  have htf : Fin32 (x * cL2T + Mathri.Pi.c15) := add_fin haf c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [hXI'.1, hXI'.2, hea'.1, hea'.2])
  have htv : val (x * cL2T + Mathri.Pi.c15) = m := by rw [add_val htf, c15v, ← had, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hnX : |X * (1741647 / 524288) - n| ≤ 1 / 2 + 1 / 2 ^ 17 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2, hea'.1, hea'.2]
  have hnX' := abs_le.1 hnX
  have hn : |n| ≤ 125 := by
    have h1 : (n : ℝ) < 126 := by linarith only [hnX'.1, hXI'.2]
    have h2 : (-126 : ℝ) < n := by linarith only [hnX'.2, hXI'.1]
    have h1' : n < 126 := by exact_mod_cast h1
    have h2' : -126 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hnR : |(n : ℝ)| ≤ 125 := by exact_mod_cast hn
  have hnnf : Fin32 (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) := sub_fin htf c15f (by
    rw [htv, c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnR.trans (by norm_num))
  have hnnv : val (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) = n := by
    have hg := onGrid_of_int n 0 (lt_of_le_of_lt hn (by norm_num)) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hnnf (by rw [htv, c15v, ← hnr]; exact hg), htv, c15v, hnr]
  exact ⟨n, hn, hnX, htf, by rw [htv, hnr]; ring, hnnf, hnnv⟩

/-- **The reduction**: `t = 1.5·2^23 + n` exactly with `|n| ≤ 125`, and `r` within `2^-26` of
`x - n·log10 2`, `|r| ≤ 0.15052`. -/
theorem e10pRedN_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    ∃ n : ℤ, |n| ≤ 125 ∧
      Fin32 (x * cL2T + Mathri.Pi.c15) ∧ val (x * cL2T + Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 ((x - (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2HN) -
        (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2LN) ∧
      |val ((x - (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2HN) -
        (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2LN) -
          (val x - n * (Real.log 2 / Real.log 10))| ≤ 1 / 2 ^ 26 ∧
      |val ((x - (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2HN) -
        (x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15) * cLG2LN)| ≤ 3763 / 25000 := by
  obtain ⟨n, hn, hnX, htf, htv, hnnf, hnnv⟩ := e10pRedN_t hx h
  obtain ⟨hHf, hHv⟩ := cLG2HN_dec
  obtain ⟨hLf, hLv⟩ := cLG2LN_dec
  obtain ⟨hLHL, hLH⟩ := lg_factsN
  obtain ⟨hIL, -⟩ := lg_facts
  obtain ⟨hL1, hL2⟩ := lg2_lohi
  set nn := x * cL2T + Mathri.Pi.c15 - Mathri.Pi.c15 with hnnd
  set L := Real.log 2 / Real.log 10 with hLd
  set X := val x with hXd
  have hnR : |(n : ℝ)| ≤ 125 := by exact_mod_cast hn
  -- `x - n·log10 2`
  have hrt : |X - n * L| ≤ 150519 / 1000000 := by
    have e : X - n * L = X * (1 - 1741647 / 524288 * L) +
        L * (X * (1741647 / 524288) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have h1 : |X| * |1 - 1741647 / 524288 * L| ≤ 75 / 2 * (1 / 2 ^ 25) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (1741647 / 524288) - n| ≤ 301030 / 1000000 * (1 / 2 + 1 / 2 ^ 17) :=
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  -- `p1 = n·LG2H`, exact
  have hp1g : OnGrid ((n : ℝ) * (1233 / 4096)) := by
    have hg := onGrid_of_int (n * 1233) (-12) (by
      have : |n * 1233| ≤ 125 * 1233 := by rw [abs_mul]; norm_num; omega
      have := abs_le.1 this
      rw [abs_lt]; constructor <;> omega) (by norm_num)
    have e : ((n * 1233 : ℤ) : ℝ) * 2 ^ (-12 : ℤ) = (n : ℝ) * (1233 / 4096) := by
      push_cast; norm_num; ring
    rwa [e] at hg
  have hnH : |(n : ℝ) * (1233 / 4096)| ≤ 38 := by
    rw [abs_mul]
    calc |(n : ℝ)| * |(1233 / 4096 : ℝ)| ≤ 125 * (1233 / 4096) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1233 / 4096)]
          exact mul_le_mul_of_nonneg_right hnR (by norm_num)
      _ ≤ 38 := by norm_num
  have hp1f : Fin32 (nn * cLG2HN) := mul_fin hnnf hHf (by
    rw [hnnv, hHv]; exact hnH.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hp1v : val (nn * cLG2HN) = n * (1233 / 4096) := by
    rw [mul_val hp1f, hnnv, hHv, roundAt_of_onGrid hp1g]
  -- `r1 = x - n·LG2H`, exact
  have hHn : |(n : ℝ) * (1233 / 4096 - L)| ≤ 1 / 1000 := by
    rw [abs_mul]
    calc |(n : ℝ)| * |1233 / 4096 - L| ≤ 125 * (1 / 200000) :=
          mul_le_mul hnR hLH (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hr1b : |X - n * (1233 / 4096)| ≤ 4 / 25 := by
    have e : X - n * (1233 / 4096) = (X - n * L) - n * (1233 / 4096 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hrt, hHn]
  have hgrid : OnGrid (X - n * (1233 / 4096)) := by
    by_cases hx8 : 1 / 8 ≤ |X|
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-3) (by norm_num; exact hx8)
      have e : X - n * (1233 / 4096) = ((k - n * 20201472 : ℤ) : ℝ) * 2 ^ (-26 : ℤ) := by
        rw [hXd, hk]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hr1b
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-26 : ℤ))] at hb
      have : |((k - n * 20201472 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
        rw [e2] at hb
        generalize |((k - n * 20201472 : ℤ) : ℝ)| = z at hb ⊢
        have h7 := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 26)
        rw [mul_assoc, show (1 / 2 ^ 26 * 2 ^ 26 : ℝ) = 1 by norm_num] at h7
        linarith only [h7]
      exact_mod_cast this
    · push Not at hx8
      have hn0 : n = 0 := by
        have hx8' := abs_lt.1 hx8
        have hnX' := abs_le.1 hnX
        have h1 : (n : ℝ) < 1 := by linarith only [hnX'.1, hx8'.2]
        have h2 : (-1 : ℝ) < n := by linarith only [hnX'.2, hx8'.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hn0]; simpa using onGrid_val hx
  have hr1f : Fin32 (x - nn * cLG2HN) := sub_fin hx hp1f (by
    rw [hp1v]; exact hr1b.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hr1v : val (x - nn * cLG2HN) = X - n * (1233 / 4096) := by
    rw [sub_exact hr1f (by rw [hp1v]; exact hgrid), hp1v]
  -- `p2 = RN(n·LG2L)`
  have hnL : |(n : ℝ) * (2531647 / 549755813888)| ≤ 1 / 1000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2531647 / 549755813888)]
    calc |(n : ℝ)| * (2531647 / 549755813888) ≤ 125 * (2531647 / 549755813888) :=
          mul_le_mul_of_nonneg_right hnR (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hp2f : Fin32 (nn * cLG2LN) := mul_fin hnnf hLf (by
    rw [hnnv, hLv]; exact hnL.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hp2e := mul_err hp2f
  rw [hnnv, hLv] at hp2e
  have hp2 : |val (nn * cLG2LN) - n * (2531647 / 549755813888)| ≤ 1 / 2 ^ 33 := by
    have h1 : u * |(n : ℝ) * (2531647 / 549755813888)| ≤ u * (1 / 1000) :=
      mul_le_mul_of_nonneg_left hnL (by positivity)
    have : u * (1 / 1000) + η ≤ 1 / 2 ^ 33 := by rw [u_eq, η_eq]; norm_num
    linarith only [hp2e, h1, this]
  -- `r = r1 - p2`
  set D := X - n * (1233 / 4096) - n * (2531647 / 549755813888) with hDd
  have hDt : |D - (X - n * L)| ≤ 125 / 2 ^ 43 := by
    have e : D - (X - n * L) = -(n * (1233 / 4096 + 2531647 / 549755813888 - L)) := by
      rw [hDd]; ring
    rw [e, abs_neg, abs_mul]
    exact (mul_le_mul hnR hLHL (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hza : |val (x - nn * cLG2HN) - val (nn * cLG2LN)| ≤ 4 / 25 := by
    rw [hr1v]
    have e : X - n * (1233 / 4096) - val (nn * cLG2LN) =
        D - (val (nn * cLG2LN) - n * (2531647 / 549755813888)) := by rw [hDd]; ring
    rw [e]
    have hDa : |D| ≤ 150519 / 1000000 + 125 / 2 ^ 43 := by
      have := abs_sub_abs_le_abs_sub D (X - n * L); linarith only [this, hDt, hrt]
    have t1 := abs_sub D (val (nn * cLG2LN) - n * (2531647 / 549755813888))
    have hb : (150519 : ℝ) / 1000000 + 125 / 2 ^ 43 + 1 / 2 ^ 33 ≤ 4 / 25 := by norm_num
    linarith only [t1, hDa, hp2, hb]
  have hrf : Fin32 (x - nn * cLG2HN - nn * cLG2LN) := sub_fin hr1f hp2f
    (hza.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hre : |val (x - nn * cLG2HN - nn * cLG2LN) -
      (val (x - nn * cLG2HN) - val (nn * cLG2LN))| ≤
      u * |val (x - nn * cLG2HN) - val (nn * cLG2LN)| + η :=
    (ExecFloat.Binary.abs_toReal_sub_sub_le hrf).trans (halfUlp_le _)
  have hrd : |val (x - nn * cLG2HN - nn * cLG2LN) - (X - n * L)| ≤ 1 / 2 ^ 26 := by
    have h1 : u * |val (x - nn * cLG2HN) - val (nn * cLG2LN)| ≤ u * (4 / 25) :=
      mul_le_mul_of_nonneg_left hza (by positivity)
    have hb : u * (4 / 25) + η + 1 / 2 ^ 33 + 125 / 2 ^ 43 ≤ 1 / 2 ^ 26 := by
      rw [u_eq, η_eq]; norm_num
    have e : val (x - nn * cLG2HN - nn * cLG2LN) - (X - n * L) =
        (val (x - nn * cLG2HN - nn * cLG2LN) - (val (x - nn * cLG2HN) - val (nn * cLG2LN))) -
          (val (nn * cLG2LN) - n * (2531647 / 549755813888)) + (D - (X - n * L)) := by
      rw [hr1v, hDd]; ring
    rw [e]
    have t1 := abs_add_le
      ((val (x - nn * cLG2HN - nn * cLG2LN) - (val (x - nn * cLG2HN) - val (nn * cLG2LN))) -
        (val (nn * cLG2LN) - n * (2531647 / 549755813888))) (D - (X - n * L))
    have t2 := abs_sub (val (x - nn * cLG2HN - nn * cLG2LN) - (val (x - nn * cLG2HN) -
      val (nn * cLG2LN))) (val (nn * cLG2LN) - n * (2531647 / 549755813888))
    generalize u * |val (x - nn * cLG2HN) - val (nn * cLG2LN)| = A at h1 hre
    generalize u = U at h1 hb
    generalize η = H at hre hb
    linarith only [t1, t2, hre, h1, hp2, hDt, hb]
  refine ⟨n, hn, htf, htv, hrf, hrd, ?_⟩
  have hab := abs_sub_abs_le_abs_sub (val (x - nn * cLG2HN - nn * cLG2LN)) (X - n * L)
  have : (150519 : ℝ) / 1000000 + 1 / 2 ^ 26 ≤ 3763 / 25000 := by norm_num
  linarith only [hab, hrd, hrt, this]

/-! ## The fast path -/

/-- **The fast path without FMA**: within `εk + 2^-24` of `10^x`, relatively, `εk ≤ 2^-8` the
kernel's relative error on `|r| ≤ 0.15052`. -/
theorem e10pFastN_spec {K : Binary32 → Binary32} {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - (10 : ℝ) ^ val r| ≤ εk * (10 : ℝ) ^ val r)
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (e10pFastN K x) ∧
      |val (e10pFastN K x) - (10 : ℝ) ^ val x| ≤ (εk + 1 / 2 ^ 24) * (10 : ℝ) ^ val x := by
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb⟩ := e10pRedN_spec hx h
  exact e10pMul_spec hε0 hε hK hn htf htv hrf hrd hrb (by norm_num) (by norm_num)

end Mathri.Exp10
