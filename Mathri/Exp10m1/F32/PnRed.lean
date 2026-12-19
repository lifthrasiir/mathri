/-
The reductions of the binary32 `exp10m1f` tiers, on `|x| < 37.5`: `t = 1.5·2^23 + n`,
`n = t - 1.5·2^23`, and

    r = fma(n, LG2L, fma(n, -LG2H, x))      two terms of log10 2, with FMA (`e10m1R2`)
    r = fma(n, -LG2H, x)                    one term, with FMA (that of `exp10f_p7`, `e10m1R1`)
    r = (x - n·LG2H') - n·LG2L'             without FMA (that of `exp10f_p6`, `e10m1RN`)

`E10m1Red T R Δ`: on `|x| < 37.5`, `|n| ≤ 125`, `r` within `Δ` of `x - n·log10 2`,
`|r| ≤ 0.15052`, and `r = x` at `n = 0`, which keeps the relative accuracy of `10^x - 1` near `0`.

The two-term reduction: `LG2H = 0x1.344136p-2` (`Mathri.Exp10.cMLG2H`), `-LG2L = 0x1.ec10cp-27`
(`LG2L < 0`), `LG2H + LG2L` within `2^-49` of `log10 2`. `x - n·LG2H` is exact (as in
`Mathri.Exp10.e10pRedL_spec`), so `r` has one rounding: within `2^-26` of `x - n·log10 2`.
-/
module

public import Mathri.Exp10.F32.NoFma.PnRed
public import Mathri.IR

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F32 Mathri.Exp2 Mathri.Exp10 FloatLib.Floats

/-- What the fast path needs of a reduction: `t = T x`, `r = R (t - 1.5·2^23) x`. -/
def E10m1Red (T : Binary32 → Binary32) (R : Binary32 → Binary32 → Binary32) (Δ : ℝ) : Prop :=
  ∀ x : Binary32, Fin32 x → |val x| < 75 / 2 → ∃ n : ℤ, |n| ≤ 125 ∧
    Fin32 (T x) ∧ val (T x) = 12582912 + n ∧
    Fin32 (R (T x - Mathri.Pi.c15) x) ∧
    |val (R (T x - Mathri.Pi.c15) x) - (val x - n * (Real.log 2 / Real.log 10))| ≤ Δ ∧
    |val (R (T x - Mathri.Pi.c15) x)| ≤ 3763 / 25000 ∧
    (n = 0 → val (R (T x - Mathri.Pi.c15) x) = val x)

/-! ## The reductions -/

/-- `-LG2L = 0x1.ec10cp-27`. -/
def cLG2L2 : Binary32 := ExecFloat.Binary.ofNatBits 0x32760860

/-- `t` with FMA. -/
def e10m1TF (x : Binary32) : Binary32 := ExecFloat.Binary.fma x cL2T Mathri.Pi.c15
/-- `t` without FMA. -/
def e10m1TN (x : Binary32) : Binary32 := x * cL2T + Mathri.Pi.c15
/-- `r` with FMA and two terms of `log10 2`. -/
def e10m1R2 (n x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma n cLG2L2 (ExecFloat.Binary.fma n cMLG2H x)
/-- `r` with FMA and one term. -/
def e10m1R1 (n x : Binary32) : Binary32 := ExecFloat.Binary.fma n cMLG2H x
/-- `r` without FMA. -/
def e10m1RN (n x : Binary32) : Binary32 := (x - n * cLG2HN) - n * cLG2LN

private theorem cMLG2H_dec' : Fin32 cMLG2H ∧ val cMLG2H = -10100891 / 33554432 := by
  have h := Mathri.F32.of_decodes (w := 0xbe9a209b) (q := -10100891 / 33554432) (by decide +kernel)
  push_cast at h; exact h

private theorem cLG2L2_dec : Fin32 cLG2L2 ∧ val cLG2L2 = 2015500 / 140737488355328 := by
  have h := Mathri.F32.of_decodes (w := 0x32760860) (q := 2015500 / 140737488355328)
    (by decide +kernel)
  push_cast at h; exact h

private theorem cLG2HN_fin : Fin32 cLG2HN :=
  (Mathri.F32.of_decodes (w := 0x3e9a2000) (q := 1233 / 4096) (by decide +kernel)).1

private theorem cLG2LN_fin : Fin32 cLG2LN :=
  (Mathri.F32.of_decodes (w := 0x369a84fc) (q := 2531647 / 549755813888) (by decide +kernel)).1

/-- `LG2H + LG2L` within `2^-49` of `log10 2`. -/
private theorem lg_facts2 :
    |10100891 / 33554432 - 2015500 / 140737488355328 - Real.log 2 / Real.log 10| ≤ 1 / 2 ^ 49 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have h0 := log10_pos
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  unfold ln10Lo at t1
  unfold ln10Hi at t2
  push_cast at l1 l2 t1 t2
  have e1 : 10100891 / 33554432 - 2015500 / 140737488355328 - Real.log 2 / Real.log 10 =
      ((10100891 / 33554432 - 2015500 / 140737488355328) * Real.log 10 - Real.log 2) /
        Real.log 10 := by
    field_simp
  rw [e1, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  constructor <;> nlinarith only [l1, l2, t1, t2]

/-- `n = t - 1.5·2^23` is `n`, exactly. -/
private theorem nn_spec {t : Binary32} (ht : Fin32 t) {n : ℤ} (hn : |n| ≤ 125)
    (hv : val t = 12582912 + n) : Fin32 (t - Mathri.Pi.c15) ∧ val (t - Mathri.Pi.c15) = n := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hn' : |(n : ℝ)| ≤ 125 := by exact_mod_cast hn
  have hf : Fin32 (t - Mathri.Pi.c15) := sub_fin ht c15f (by
    rw [hv, c15v, show (12582912 : ℝ) + n - 12582912 = n by ring]
    exact hn'.trans (by norm_num))
  refine ⟨hf, ?_⟩
  have hg := onGrid_of_int n 0 (lt_of_le_of_lt hn (by norm_num)) (by norm_num)
  rw [zpow_zero, mul_one] at hg
  rw [sub_exact hf (by rw [hv, c15v, show (12582912 : ℝ) + n - 12582912 = n by ring]; exact hg),
    hv, c15v]
  ring

/-- `fma(0, c, x) = x`. -/
private theorem fma_zero_left {m c x : Binary32} (hm : Fin32 m) (hm0 : val m = 0) (hc : Fin32 c)
    (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (ExecFloat.Binary.fma m c x) ∧ val (ExecFloat.Binary.fma m c x) = val x := by
  have hf : Fin32 (ExecFloat.Binary.fma m c x) := fma_fin hm hc hx (by
    rw [hm0, zero_mul, zero_add]; exact h.le.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [fma_val hf, hm0, zero_mul, zero_add, roundAt_of_onGrid (onGrid_val hx)]

/-- `x - 0·c = x`. -/
private theorem sub_zero_mul {m c x : Binary32} (hm : Fin32 m) (hm0 : val m = 0) (hc : Fin32 c)
    (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (x - m * c) ∧ val (x - m * c) = val x := by
  have hpf : Fin32 (m * c) := mul_fin hm hc (by rw [hm0, zero_mul, abs_zero]; positivity)
  have hpv : val (m * c) = 0 := by
    rw [mul_val hpf, hm0, zero_mul]; exact roundAt_of_onGrid onGrid_zero
  have hf : Fin32 (x - m * c) := sub_fin hx hpf (by
    rw [hpv, sub_zero]; exact h.le.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [sub_val hf, hpv, sub_zero, roundAt_of_onGrid (onGrid_val hx)]

/-- **The two-term reduction**: `t = 1.5·2^23 + n`, `x - n·LG2H` exact, `r` within `2^-26` of
`x - n·log10 2`. -/
private theorem red2_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    ∃ n : ℤ, |n| ≤ 125 ∧
      Fin32 (e10m1TF x) ∧ val (e10m1TF x) = 12582912 + n ∧
      Fin32 (e10m1R2 (e10m1TF x - Mathri.Pi.c15) x) ∧
      |val (e10m1R2 (e10m1TF x - Mathri.Pi.c15) x) - (val x - n * (Real.log 2 / Real.log 10))| ≤
        1 / 2 ^ 26 ∧
      |val (e10m1R2 (e10m1TF x - Mathri.Pi.c15) x)| ≤ 3763 / 25000 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hIf, hIv⟩ := cL2T_dec
  obtain ⟨hHf, hHv⟩ := cMLG2H_dec'
  obtain ⟨hLf, hLv⟩ := cLG2L2_dec
  obtain ⟨hIL, hLH⟩ := lg_facts
  have hL2 := lg_facts2
  obtain ⟨hL1, hL2'⟩ := lg2_lohi
  set L := Real.log 2 / Real.log 10 with hLd
  set X := val x with hXd
  -- `t = 1.5·2^23 + n`
  have hXI : |X * (1741647 / 524288)| < 125 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 524288)]
    calc |X| * (1741647 / 524288) < 75 / 2 * (1741647 / 524288) :=
          mul_lt_mul_of_pos_right h (by norm_num)
      _ < 125 := by norm_num
  have hXI' := abs_lt.1 hXI
  obtain ⟨m, hm, hd, -, -⟩ := Mathri.Pi.round_int (y := X * (1741647 / 524288) + 12582912) 0
    le_rfl (by norm_num; linarith only [hXI'.1]) (by norm_num; linarith only [hXI'.2])
  rw [zpow_zero, mul_one, mul_one] at hm
  set t := e10m1TF x with htd
  have htf : Fin32 t := fma_fin hx hIf c15f (by
    rw [hIv, c15v, abs_le]; constructor <;> linarith only [hXI'.1, hXI'.2])
  have htv : val t = m := by rw [htd, e10m1TF, fma_val htf, hIv, c15v, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hnX : |X * (1741647 / 524288) - n| ≤ 1 / 2 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hnX' := abs_le.1 hnX
  have hn : |n| ≤ 125 := by
    have h1 : (n : ℝ) < 126 := by linarith only [hnX'.1, hXI'.2]
    have h2 : (-126 : ℝ) < n := by linarith only [hnX'.2, hXI'.1]
    have h1' : n < 126 := by exact_mod_cast h1
    have h2' : -126 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hnR : |(n : ℝ)| ≤ 125 := by exact_mod_cast hn
  have htv' : val t = 12582912 + n := by rw [htv, hnr]; ring
  obtain ⟨hnnf, hnnv⟩ := nn_spec htf hn htv'
  set nn := t - Mathri.Pi.c15 with hnnd
  -- `x - n·log10 2`
  have hrt : |X - n * L| ≤ 1505162 / 10 ^ 7 := by
    have e : X - n * L = X * (1 - 1741647 / 524288 * L) +
        L * (X * (1741647 / 524288) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have h1 : |X| * |1 - 1741647 / 524288 * L| ≤ 75 / 2 * (1 / 2 ^ 25) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (1741647 / 524288) - n| ≤ 301030 / 1000000 * (1 / 2) :=
      mul_le_mul hL2' hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  -- `r1 = x - n·LG2H`, exact
  have hHn : |(n : ℝ) * (10100891 / 33554432 - L)| ≤ 18 / 10 ^ 7 := by
    rw [abs_mul]
    calc |(n : ℝ)| * |10100891 / 33554432 - L| ≤ 125 * (18 / 10 ^ 7 / 125) :=
          mul_le_mul hnR hLH (abs_nonneg _) (by norm_num)
      _ = 18 / 10 ^ 7 := by norm_num
  have hr1b : |X - n * (10100891 / 33554432)| ≤ 4 / 25 := by
    have e : X - n * (10100891 / 33554432) = (X - n * L) - n * (10100891 / 33554432 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hrt, hHn]
  have hgrid : OnGrid (X - n * (10100891 / 33554432)) := by
    by_cases hx8 : 1 / 8 ≤ |X|
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-3) (by norm_num; exact hx8)
      have e : X - n * (10100891 / 33554432) = ((k - n * 20201782 : ℤ) : ℝ) * 2 ^ (-26 : ℤ) := by
        rw [hXd, hk]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hr1b
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-26 : ℤ))] at hb
      have : |((k - n * 20201782 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
        rw [e2] at hb
        generalize |((k - n * 20201782 : ℤ) : ℝ)| = z at hb ⊢
        have h7 := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 26)
        rw [mul_assoc, show (1 / 2 ^ 26 * 2 ^ 26 : ℝ) = 1 by norm_num] at h7
        linarith only [h7]
      exact_mod_cast this
    · push Not at hx8
      have hn0 : n = 0 := by
        have hx8' := abs_lt.1 hx8
        have h1 : (n : ℝ) < 1 := by linarith only [hnX'.1, hx8'.2]
        have h2 : (-1 : ℝ) < n := by linarith only [hnX'.2, hx8'.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hn0]; simpa using onGrid_val hx
  set r1 := ExecFloat.Binary.fma nn cMLG2H x with hr1d
  have hr1e : val nn * val cMLG2H + val x = X - n * (10100891 / 33554432) := by
    rw [hnnv, hHv, hXd]; ring
  have hr1f : Fin32 r1 := fma_fin hnnf hHf hx (by rw [hr1e]; exact hr1b.trans (by norm_num))
  have hr1v : val r1 = X - n * (10100891 / 33554432) := by
    rw [hr1d, fma_exact hr1f (by rw [hr1e]; exact hgrid), hr1e]
  -- `r2 = RN(r1 + n·(-LG2L))`
  set V := X - n * (10100891 / 33554432 - 2015500 / 140737488355328) with hVd
  have hVL : |V - (X - n * L)| ≤ 125 / 2 ^ 49 := by
    rw [show V - (X - n * L) = -(n * (10100891 / 33554432 - 2015500 / 140737488355328 - L)) by
      rw [hVd]; ring, abs_neg, abs_mul]
    calc |(n : ℝ)| * |10100891 / 33554432 - 2015500 / 140737488355328 - L|
        ≤ 125 * (1 / 2 ^ 49) := mul_le_mul hnR hL2 (abs_nonneg _) (by norm_num)
      _ = 125 / 2 ^ 49 := by ring
  have hVb : |V| ≤ 1505163 / 10 ^ 7 := by
    have := abs_sub_abs_le_abs_sub V (X - n * L)
    have : (125 : ℝ) / 2 ^ 49 ≤ 1 / 10 ^ 12 := by norm_num
    linarith
  have hr2e : val nn * val cLG2L2 + val r1 = V := by
    rw [hnnv, hLv, hr1v, hVd]; ring
  have hr2f : Fin32 (ExecFloat.Binary.fma nn cLG2L2 r1) := fma_fin hnnf hLf hr1f (by
    rw [hr2e]; exact hVb.trans (by norm_num))
  have hr2err := fma_err hr2f
  rw [hr2e] at hr2err
  clear_value V
  have hu : u * |V| + η ≤ 1 / 2 ^ 26 - 125 / 2 ^ 49 := by
    have : u * |V| ≤ u * (1505163 / 10 ^ 7) := mul_le_mul_of_nonneg_left hVb (by positivity)
    have h2 : u * (1505163 / 10 ^ 7) + η ≤ 1 / 2 ^ 26 - 125 / 2 ^ 49 := by
      rw [u_eq, η_eq]; norm_num
    linarith only [this, h2]
  have hrd : |val (ExecFloat.Binary.fma nn cLG2L2 r1) - (X - n * L)| ≤ 1 / 2 ^ 26 := by
    refine (abs_sub_le (val (ExecFloat.Binary.fma nn cLG2L2 r1)) V (X - n * L)).trans
      ((add_le_add hr2err hVL).trans ?_)
    linarith only [hu]
  refine ⟨n, hn, htf, htv', hr2f, hrd, ?_⟩
  show |val (ExecFloat.Binary.fma nn cLG2L2 r1)| ≤ _
  have hab := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma nn cLG2L2 r1)) (X - n * L)
  have : (1505162 : ℝ) / 10 ^ 7 + 1 / 2 ^ 26 ≤ 3763 / 25000 := by norm_num
  linarith only [hab, hrd, hrt, this]

/-- Two terms of `log10 2` with FMA: within `2^-26`. -/
theorem e10m1Red2 : E10m1Red e10m1TF e10m1R2 (1 / 2 ^ 26) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb⟩ := red2_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  obtain ⟨h1f, h1v⟩ := fma_zero_left (c := cMLG2H) hnf hnv cMLG2H_dec'.1 hx h
  exact (fma_zero_left hnf hnv cLG2L2_dec.1 h1f (by rw [h1v]; exact h)).2.trans h1v

/-- One term of `log10 2` with FMA: within `1.8·10^-6`. -/
theorem e10m1Red1 : E10m1Red e10m1TF e10m1R1 (18 / 10 ^ 7) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb⟩ := e10pRedL_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  exact (fma_zero_left hnf hnv cMLG2H_dec'.1 hx h).2

/-- Without FMA: within `2^-26`. -/
theorem e10m1RedN : E10m1Red e10m1TN e10m1RN (1 / 2 ^ 26) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb⟩ := e10pRedN_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  obtain ⟨h1f, h1v⟩ := sub_zero_mul (c := cLG2HN) hnf hnv cLG2HN_fin hx h
  exact (sub_zero_mul hnf hnv cLG2LN_fin h1f (by rw [h1v]; exact h)).2.trans h1v

/-! ## As MathriIR -/

/-- `t` on `x`, with FMA. -/
def e10m1TFIR : Exp [.f32] .f32 := .fma (v# 0) (.f32 0x40549a78) (.f32 0x4b400000)
/-- `t` on `x`, without FMA. -/
def e10m1TNIR : Exp [.f32] .f32 := .add (.mul (v# 0) (.f32 0x40549a78)) (.f32 0x4b400000)
/-- `r` in the context `[n, t, x]`, two terms. -/
def e10m1R2IR : Exp [.f32, .f32, .f32] .f32 :=
  .fma (v# 0) (.f32 0x32760860) (.fma (v# 0) (.f32 0xbe9a209b) (v# 2))
/-- `r` in the context `[n, t, x]`, one term. -/
def e10m1R1IR : Exp [.f32, .f32, .f32] .f32 := .fma (v# 0) (.f32 0xbe9a209b) (v# 2)
/-- `r` in the context `[n, t, x]`, without FMA. -/
def e10m1RNIR : Exp [.f32, .f32, .f32] .f32 :=
  .sub (.sub (v# 2) (.mul (v# 0) (.f32 0x3e9a2000))) (.mul (v# 0) (.f32 0x369a84fc))

theorem e10m1TFIR_eval (x : Binary32) :
    e10m1TFIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = e10m1TF x := rfl
theorem e10m1TNIR_eval (x : Binary32) :
    e10m1TNIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = e10m1TN x := rfl
theorem e10m1R2IR_eval (n t x : Binary32) :
    e10m1R2IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      e10m1R2 n x := rfl
theorem e10m1R1IR_eval (n t x : Binary32) :
    e10m1R1IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      e10m1R1 n x := rfl
theorem e10m1RNIR_eval (n t x : Binary32) :
    e10m1RNIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      e10m1RN n x := rfl

end Mathri.Exp10m1
