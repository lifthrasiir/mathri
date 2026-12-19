/-
The fast path of the binary32 `exp10f_p7` and `exp10f_p16`, on `|x| < 37.5`, all in binary32:
that of `expf_p6` (`Mathri.Exp.epFastL`) with the constants of base 10:

    t = fma(x, L2T, 1.5·2^23)       -- 1.5·2^23 + n, n = round(x·L2T) ∈ [-125, 125]
    n = t - 1.5·2^23                -- exact
    r = fma(n, -LG2H, x)            -- x - n·LG2H, exact
    s = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^n (`Mathri.Exp2.e2pScale`)
    p·s                             -- p = K(r) ≈ 10^r (the kernel), exact

`L2T = 0x1.a934f0p1` is RN(log2 10), `LG2H = 0x1.344136p-2` is RN(log10 2), within `1.44·10^-8`
of it, so `r` is within `1.8·10^-6` of `x - n·log10 2` (`|n| ≤ 125`), which moves `10^r` by a
factor within `1/240000` of `1` (69.9·2^-24); so `p·s` is within `εk + 1/240000` of `10^x`,
relatively, `εk ≤ 2^-8` the kernel's relative error on `|r| ≤ 0.15052` (`e10pFastL_spec`).
`r` is exact: `x - n·LG2H` is a multiple of `2^-26` below `0.16` when `|x| ≥ 1/8`, and `n = 0`
below. `p·s` is exact: `p ∈ [1/2, 2)` and `|n| ≤ 125`.
-/
module

public import Mathri.Exp.F32.P1.Red
public import Mathri.Exp10.F32.PnPoly
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `L2T = 0x1.a934f0p1`, RN(log2 10). -/
def cL2T : Binary32 := ExecFloat.Binary.ofNatBits 0x40549a78
/-- `-LG2H = -0x1.344136p-2`, -RN(log10 2). -/
def cMLG2H : Binary32 := ExecFloat.Binary.ofNatBits 0xbe9a209b

/-- The fast path on `|x| < 37.5`, on the kernel `K`, with one term of `log10 2`. -/
def e10pFastL (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := ExecFloat.Binary.fma x cL2T Mathri.Pi.c15
  K (ExecFloat.Binary.fma (t - Mathri.Pi.c15) cMLG2H x) * e2pScale t

theorem cL2T_dec : Fin32 cL2T ∧ val cL2T = 1741647 / 524288 := by
  have h := Mathri.F32.of_decodes (w := 0x40549a78) (q := 1741647 / 524288) (by decide +kernel)
  push_cast at h; exact h

private theorem cMLG2H_dec : Fin32 cMLG2H ∧ val cMLG2H = -10100891 / 33554432 := by
  have h := Mathri.F32.of_decodes (w := 0xbe9a209b) (q := -10100891 / 33554432) (by decide +kernel)
  push_cast at h; exact h

/-- `log10 2` to `10^-6` on both sides. -/
theorem lg2_lohi : 301029 / 1000000 ≤ Real.log 2 / Real.log 10 ∧
    Real.log 2 / Real.log 10 ≤ 301030 / 1000000 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have h0 := log10_pos
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  unfold ln10Lo at t1
  unfold ln10Hi at t2
  push_cast at l1 l2 t1 t2
  constructor
  · rw [le_div_iff₀ h0]; linarith only [l1, t2]
  · rw [div_le_iff₀ h0]; linarith only [l2, t1]

/-- The facts on `log10 2` the reduction uses. -/
theorem lg_facts :
    |1 - 1741647 / 524288 * (Real.log 2 / Real.log 10)| ≤ 1 / 2 ^ 25 ∧
      |10100891 / 33554432 - Real.log 2 / Real.log 10| ≤ 18 / 10 ^ 7 / 125 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have h0 := log10_pos
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  unfold ln10Lo at t1
  unfold ln10Hi at t2
  push_cast at l1 l2 t1 t2
  have e1 : 1 - 1741647 / 524288 * (Real.log 2 / Real.log 10) =
      (Real.log 10 - 1741647 / 524288 * Real.log 2) / Real.log 10 := by field_simp
  have e2 : 10100891 / 33554432 - Real.log 2 / Real.log 10 =
      (10100891 / 33554432 * Real.log 10 - Real.log 2) / Real.log 10 := by field_simp
  rw [e1, e2, abs_div, abs_div, abs_of_pos h0, div_le_iff₀ h0, div_le_iff₀ h0]
  constructor
  · rw [abs_le]; constructor <;> nlinarith only [l1, l2, t1, t2]
  · rw [abs_le]; constructor <;> nlinarith only [l1, l2, t1, t2]

/-! ## The reduction -/

/-- **The reduction**: `t = 1.5·2^23 + n` exactly with `|n| ≤ 125`, and `r` within `1.8·10^-6` of
`x - n·log10 2`, `|r| ≤ 0.15052`. -/
theorem e10pRedL_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    ∃ n : ℤ, |n| ≤ 125 ∧
      Fin32 (ExecFloat.Binary.fma x cL2T Mathri.Pi.c15) ∧
      val (ExecFloat.Binary.fma x cL2T Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cL2T Mathri.Pi.c15 - Mathri.Pi.c15)
        cMLG2H x) ∧
      |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cL2T Mathri.Pi.c15 - Mathri.Pi.c15)
        cMLG2H x) - (val x - n * (Real.log 2 / Real.log 10))| ≤ 18 / 10 ^ 7 ∧
      |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cL2T Mathri.Pi.c15 - Mathri.Pi.c15)
        cMLG2H x)| ≤ 3763 / 25000 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hIf, hIv⟩ := cL2T_dec
  obtain ⟨hHf, hHv⟩ := cMLG2H_dec
  obtain ⟨hIL, hLH⟩ := lg_facts
  obtain ⟨hL1, hL2⟩ := lg2_lohi
  set L := Real.log 2 / Real.log 10 with hLd
  set X := val x with hXd
  have hx' := abs_lt.1 h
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
  set t := ExecFloat.Binary.fma x cL2T Mathri.Pi.c15 with htd
  have htf : Fin32 t := fma_fin hx hIf c15f (by
    rw [hIv, c15v, abs_le]; constructor <;> linarith only [hXI'.1, hXI'.2])
  have htv : val t = m := by rw [htd, fma_val htf, hIv, c15v, hm]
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
  -- `t - 1.5·2^23 = n`
  set nn := t - Mathri.Pi.c15 with hnnd
  have hnnf : Fin32 nn := sub_fin htf c15f (by
    rw [htv, c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnR.trans (by norm_num))
  have hnnv : val nn = n := by
    have hg := onGrid_of_int n 0 (by have := abs_le.1 hn; rw [abs_lt]; constructor <;> omega)
      (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [hnnd, sub_exact hnnf (by rw [htv, c15v, ← hnr]; exact hg), htv, c15v, hnr]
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
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  -- `r = x - n·LG2H`, exact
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
  have hrd : |val r1 - (X - n * L)| ≤ 18 / 10 ^ 7 := by
    rw [hr1v, show X - n * (10100891 / 33554432) - (X - n * L) =
      -(n * (10100891 / 33554432 - L)) by ring, abs_neg]
    exact hHn
  refine ⟨n, hn, htf, by rw [htv, hnr]; ring, hr1f, hrd, ?_⟩
  have hab := abs_sub_abs_le_abs_sub (val r1) (X - n * L)
  linarith only [hab, hrd, hrt]

/-! ## The fast path -/

/-- `10^x = 2^n·10^(x - n·log10 2)`. -/
theorem exp10_shift (X : ℝ) (n : ℤ) :
    (10 : ℝ) ^ X = 2 ^ n * (10 : ℝ) ^ (X - n * (Real.log 2 / Real.log 10)) := by
  have h0 := log10_pos
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    ← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- `10^δ` within `Δ·log 10 + (Δ·log 10)²` of `1` for `|δ| ≤ Δ`, `Δ·log 10 ≤ 1`. -/
theorem exp10_near_one {δ Δ : ℝ} (h : |δ| ≤ Δ) (h1 : Δ * Real.log 10 ≤ 1) :
    |(10 : ℝ) ^ δ - 1| ≤ Δ * Real.log 10 + (Δ * Real.log 10) ^ 2 := by
  have h0 := log10_pos
  have ht : |δ * Real.log 10| ≤ Δ * Real.log 10 := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_right h h0.le
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  have hq := Real.abs_exp_sub_one_sub_id_le (ht.trans h1)
  have e : Real.exp (δ * Real.log 10) - 1 =
      (Real.exp (δ * Real.log 10) - 1 - δ * Real.log 10) + δ * Real.log 10 := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hsq : (δ * Real.log 10) ^ 2 ≤ (Δ * Real.log 10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  linarith only [hq, hsq, ht]

/-- `10^r` on `|r| ≤ 0.15052`, between `0.6534` and `1.54`. -/
theorem exp10_small {r : ℝ} (hr : |r| ≤ 3763 / 25000) :
    6534 / 10000 ≤ (10 : ℝ) ^ r ∧ (10 : ℝ) ^ r ≤ 154 / 100 := by
  obtain ⟨-, hL⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  have ht : |r * Real.log 10| ≤ 1733 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * Real.log 10 ≤ 3763 / 25000 * (230259 / 100000) :=
          mul_le_mul hr hLh hL0.le (by norm_num)
      _ ≤ 1733 / 5000 := by norm_num
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  set s := r * Real.log 10
  have ht' := abs_le.1 ht
  have hE0 := Real.exp_pos s
  constructor
  · linarith only [Real.add_one_le_exp s, ht'.1]
  · have h1 := Real.add_one_le_exp (-s)
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h1, h2, ht'.2, hE0]

/-- **The last steps** `K(r)·2^n` of a fast path: within `εk + ρ` of `10^x`, relatively, for `r`
within `Δ` of `x - n·log10 2`, `|r| ≤ 0.15052` and `t = 1.5·2^23 + n`, `εk ≤ 2^-8` the kernel's
relative error on `|r| ≤ 0.15052` and `ρ` the cost of `Δ`. -/
theorem e10pMul_spec {K : Binary32 → Binary32} {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - (10 : ℝ) ^ val r| ≤ εk * (10 : ℝ) ^ val r)
    {x t r : Binary32} {n : ℤ} (hn : |n| ≤ 125) (htf : Fin32 t) (htv : val t = 12582912 + n)
    (hrf : Fin32 r) {Δ ρ : ℝ} (hrd : |val r - (val x - n * (Real.log 2 / Real.log 10))| ≤ Δ)
    (hrb : |val r| ≤ 3763 / 25000) (hΔ : Δ * (230259 / 100000) ≤ 1)
    (hρ : (1 + 1 / 2 ^ 8) * (Δ * (230259 / 100000) + (Δ * (230259 / 100000)) ^ 2) ≤ ρ) :
    Fin32 (K r * e2pScale t) ∧
      |val (K r * e2pScale t) - (10 : ℝ) ^ val x| ≤ (εk + ρ) * (10 : ℝ) ^ val x := by
  have hn6 : |n| ≤ 126 := hn.trans (by norm_num)
  obtain ⟨hsf, hsv⟩ := e2pScale_spec htf htv hn6
  set R := val x - n * (Real.log 2 / Real.log 10) with hRd
  obtain ⟨hpf, hp⟩ := hK r hrf hrb
  set p := K r with hpd
  -- `10^r` and `p`
  obtain ⟨hElo, hEhi⟩ := exp10_small hrb
  have hE0 : 0 < (10 : ℝ) ^ val r := by linarith only [hElo]
  have hεE : εk * (10 : ℝ) ^ val r ≤ 2 / 2 ^ 8 := by
    calc εk * (10 : ℝ) ^ val r ≤ 1 / 2 ^ 8 * 2 := mul_le_mul hε (by linarith only [hEhi]) hE0.le
          (by norm_num)
      _ = 2 / 2 ^ 8 := by ring
  have hp' := abs_le.1 hp
  have hplo : 1 / 2 ≤ val p := by linarith only [hp'.1, hεE, hElo]
  have hphi : val p < 2 := by linarith only [hp'.2, hεE, hEhi]
  have hp1 : n = -126 → 1 ≤ val p := by
    intro h1; rw [h1] at hn; norm_num at hn
  -- `p·2^n`, exact and finite
  have hgrid := mul_pow2_onGrid hpf hplo hphi hn6 hp1
  have hn' := abs_le.1 hn6
  have h2k : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have h2k0 : (0 : ℝ) < 2 ^ n := by positivity
  have hmf : Fin32 (p * e2pScale t) := mul_fin hpf hsf (by
    rw [hsv, abs_mul, abs_of_pos (by linarith only [hplo] : (0 : ℝ) < val p), abs_of_pos h2k0]
    calc val p * 2 ^ n ≤ 2 * 2 ^ (126 : ℤ) := mul_le_mul hphi.le h2k h2k0.le (by norm_num)
      _ = 2 ^ (127 : ℤ) := by norm_num)
  have hmv : val (p * e2pScale t) = val p * 2 ^ n := by
    rw [mul_val hmf, hsv, roundAt_of_onGrid hgrid]
  refine ⟨hmf, ?_⟩
  -- `p` against `10^R`
  have hER : 0 < (10 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  obtain ⟨-, hL⟩ := ln10_mem
  have hLh : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hrd
  have hΔL : Δ * Real.log 10 ≤ Δ * (230259 / 100000) := mul_le_mul_of_nonneg_left hLh hΔ0
  have hΔL0 : 0 ≤ Δ * Real.log 10 := mul_nonneg hΔ0 log10_pos.le
  have hδ := exp10_near_one hrd (hΔL.trans hΔ)
  have hsq : (Δ * Real.log 10) ^ 2 ≤ (Δ * (230259 / 100000)) ^ 2 := pow_le_pow_left₀ hΔL0 hΔL 2
  set B := Δ * (230259 / 100000) + (Δ * (230259 / 100000)) ^ 2 with hB
  have hδ' : |(10 : ℝ) ^ (val r - R) - 1| ≤ B := by rw [hB]; linarith only [hδ, hΔL, hsq]
  have hrR : (10 : ℝ) ^ val r = (10 : ℝ) ^ R * (10 : ℝ) ^ (val r - R) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hpR : |val p - (10 : ℝ) ^ R| ≤ (εk + ρ) * (10 : ℝ) ^ R := by
    set D := (10 : ℝ) ^ (val r - R) - 1 with hD
    have hrR' : (10 : ℝ) ^ val r = (10 : ℝ) ^ R + (10 : ℝ) ^ R * D := by rw [hrR, hD]; ring
    rw [hrR'] at hp
    have e : val p - (10 : ℝ) ^ R =
        (val p - ((10 : ℝ) ^ R + (10 : ℝ) ^ R * D)) + (10 : ℝ) ^ R * D := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hER]
    have hD2 : D ≤ |D| := le_abs_self D
    have h1 : εk * ((10 : ℝ) ^ R + (10 : ℝ) ^ R * D) ≤
        εk * (10 : ℝ) ^ R + 1 / 2 ^ 8 * ((10 : ℝ) ^ R * |D|) := by
      have : εk * ((10 : ℝ) ^ R * D) ≤ εk * ((10 : ℝ) ^ R * |D|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 hER.le) hε0
      have h' : εk * ((10 : ℝ) ^ R * |D|) ≤ 1 / 2 ^ 8 * ((10 : ℝ) ^ R * |D|) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
      linarith only [this, h']
    have h2 : (10 : ℝ) ^ R * |D| ≤ (10 : ℝ) ^ R * B := mul_le_mul_of_nonneg_left hδ' hER.le
    have h4 : (1 + 1 / 2 ^ 8) * ((10 : ℝ) ^ R * |D|) ≤ ρ * (10 : ℝ) ^ R := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 8)
      have h5 := mul_le_mul_of_nonneg_right hρ hER.le
      linarith only [this, h5]
    nlinarith only [hp, h1, h4]
  -- `10^x = 2^n·10^R`
  rw [hmv, exp10_shift (val x) n, ← hRd,
    show val p * 2 ^ n - 2 ^ n * (10 : ℝ) ^ R = 2 ^ n * (val p - (10 : ℝ) ^ R) by ring,
    abs_mul, abs_of_pos h2k0]
  calc (2 : ℝ) ^ n * |val p - (10 : ℝ) ^ R| ≤ 2 ^ n * ((εk + ρ) * (10 : ℝ) ^ R) :=
        mul_le_mul_of_nonneg_left hpR h2k0.le
    _ = (εk + ρ) * (2 ^ n * (10 : ℝ) ^ R) := by ring

/-- **The fast path**: within `εk + 1/240000` of `10^x`, relatively, `εk ≤ 2^-8` the kernel's
relative error on `|r| ≤ 0.15052`. -/
theorem e10pFastL_spec {K : Binary32 → Binary32} {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - (10 : ℝ) ^ val r| ≤ εk * (10 : ℝ) ^ val r)
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (e10pFastL K x) ∧
      |val (e10pFastL K x) - (10 : ℝ) ^ val x| ≤ (εk + 1 / 240000) * (10 : ℝ) ^ val x := by
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb⟩ := e10pRedL_spec hx h
  exact e10pMul_spec hε0 hε hK hn htf htv hrf hrd hrb (by norm_num) (by norm_num)

end Mathri.Exp10
