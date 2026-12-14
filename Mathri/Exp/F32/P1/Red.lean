/-
The fast path of the binary32 `expf_p1`, on `|x| < 87`, all in binary32:

    t  = fma(x, IL2E, 1.5·2^23)      -- 1.5·2^23 + n, n = round(x·IL2E) ∈ [-126, 126]
    n  = t - 1.5·2^23                -- exact
    r1 = fma(n, -LN2H, x)            -- x - n·LN2H, exact
    r  = fma(n, LN2L, r1)            -- x - n·(LN2H - LN2L), rounded once
    s  = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^n (`Mathri.Exp2.e2pScale`)
    p·s                              -- p = K(r) ≈ e^r (the kernel), exact

with `IL2E = RN(1/log 2)` and `LN2H - LN2L` within `2^-53` of `log 2`. `r` is within
`Δ = 0.3466·2^-24` of `x - n·log 2` (the rounding of the last FMA and the error of `LN2H - LN2L`),
which moves `e^r` by a factor within `Δ + Δ²` of `1`; so `p·s` is within `εk + 0.347·2^-24` of
`e^x`, `εk` the kernel's relative error (`epFast_spec`).

`p·s` is exact: `p ∈ [1/2, 2)`, and at `n = -126` the input is above `-87 > -126·log 2 + 0.33`, so
`r ≥ 0.33` and `p ≥ 1` (`mul_pow2_onGrid`).
-/
module

public import Mathri.Exp.F32.P1.Poly
public import Mathri.Exp2.F32.P1.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `IL2E = 0x1.715476p+0`, `RN(1/log 2)`. -/
def cIL2E : Binary32 := ExecFloat.Binary.ofNatBits 0x3fb8aa3b
/-- `-LN2H = -0x1.62e430p-1`. -/
def cMLN2H : Binary32 := ExecFloat.Binary.ofNatBits 0xbf317218
/-- `LN2L = 0x1.05c610p-29`: `LN2H - LN2L ≈ log 2`. -/
def cLN2L : Binary32 := ExecFloat.Binary.ofNatBits 0x3102e308

/-- The fast path on `|x| < 87`, on the kernel `K`. -/
def epFast (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15
  let n := t - Mathri.Pi.c15
  K (ExecFloat.Binary.fma n cLN2L (ExecFloat.Binary.fma n cMLN2H x)) * e2pScale t

private theorem cIL2E_dec : Fin32 cIL2E ∧ val cIL2E = 12102203 / 8388608 := by
  have h := Mathri.F32.of_decodes (w := 0x3fb8aa3b) (q := 12102203 / 8388608) (by decide +kernel)
  push_cast at h; exact h

private theorem cMLN2H_dec : Fin32 cMLN2H ∧ val cMLN2H = -1453635 / 2097152 := by
  have h := Mathri.F32.of_decodes (w := 0xbf317218) (q := -1453635 / 2097152) (by decide +kernel)
  push_cast at h; exact h

private theorem cLN2L_dec : Fin32 cLN2L ∧ val cLN2L = 1072225 / 562949953421312 := by
  have h := Mathri.F32.of_decodes (w := 0x3102e308) (q := 1072225 / 562949953421312)
    (by decide +kernel)
  push_cast at h; exact h

/-- The facts on `log 2` the reduction uses. -/
private theorem log2_facts :
    |1 - 12102203 / 8388608 * Real.log 2| ≤ 1 / 2 ^ 26 ∧
      |1453635 / 2097152 - 1072225 / 562949953421312 - Real.log 2| ≤ 1 / 2 ^ 53 ∧
      693147 / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · linarith only [h1]
  · linarith only [h2]

/-! ## The reduction -/

/-- **The reduction**: `t = 1.5·2^23 + n` exactly with `|n| ≤ 126`, and `r` within
`0.3466·2^-24` of `x - n·log 2`, `|r| ≤ 0.3466`; at `n = -126`, `x - n·log 2 ≥ 0.33`. -/
private theorem epRed_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    ∃ n : ℤ, |n| ≤ 126 ∧
      Fin32 (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15) ∧
      val (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cLN2L
        (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cMLN2H x)) ∧
      |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cLN2L
        (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cMLN2H x)) -
          (val x - n * Real.log 2)| ≤ 1733 / 5000 / 2 ^ 24 ∧
      |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cLN2L
        (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cMLN2H x))| ≤
          1733 / 5000 ∧
      (n = -126 → 33 / 100 ≤ val x - n * Real.log 2) := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hIf, hIv⟩ := cIL2E_dec
  obtain ⟨hHf, hHv⟩ := cMLN2H_dec
  obtain ⟨hCf, hCv⟩ := cLN2L_dec
  obtain ⟨hIL, hLc, hL1, hL2⟩ := log2_facts
  set L := Real.log 2 with hLd
  set X := val x with hXd
  have hx' := abs_lt.1 h
  -- `t = 1.5·2^23 + n`
  have hXI : |X * (12102203 / 8388608)| < 126 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
    calc |X| * (12102203 / 8388608) < 87 * (12102203 / 8388608) :=
          mul_lt_mul_of_pos_right h (by norm_num)
      _ < 126 := by norm_num
  have hXI' := abs_lt.1 hXI
  obtain ⟨m, hm, hd, hlo, hhi⟩ := Mathri.Pi.round_int (y := X * (12102203 / 8388608) + 12582912) 0
    le_rfl (by norm_num; linarith only [hXI'.1]) (by norm_num; linarith only [hXI'.2])
  rw [zpow_zero, mul_one, mul_one] at hm
  set t := ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 with htd
  have htf : Fin32 t := fma_fin hx hIf c15f (by
    rw [hIv, c15v, abs_le]; constructor <;> linarith only [hXI'.1, hXI'.2])
  have htv : val t = m := by rw [htd, fma_val htf, hIv, c15v, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hnX : |X * (12102203 / 8388608) - n| ≤ 1 / 2 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hnX' := abs_le.1 hnX
  have hn : |n| ≤ 126 := by
    have h1 : (n : ℝ) < 127 := by linarith only [hnX'.1, hXI'.2]
    have h2 : (-127 : ℝ) < n := by linarith only [hnX'.2, hXI'.1]
    have h1' : n < 127 := by exact_mod_cast h1
    have h2' : -127 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hn' := abs_le.1 hn
  have hnR : |(n : ℝ)| ≤ 126 := by exact_mod_cast hn
  -- `t - 1.5·2^23 = n`
  set nn := t - Mathri.Pi.c15 with hnnd
  have hnnf : Fin32 nn := sub_fin htf c15f (by
    rw [htv, c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnR.trans (by norm_num))
  have hnnv : val nn = n := by
    have hg := onGrid_of_int n 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [hnnd, sub_exact hnnf (by rw [htv, c15v, ← hnr]; exact hg), htv, c15v, hnr]
  -- `x - n·log 2`
  have hrt : |X - n * L| ≤ 17329 / 50000 := by
    have e : X - n * L = X * (1 - 12102203 / 8388608 * L) +
        L * (X * (12102203 / 8388608) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have h1 : |X| * |1 - 12102203 / 8388608 * L| ≤ 87 * (1 / 2 ^ 26) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (12102203 / 8388608) - n| ≤ 693148 / 1000000 * (1 / 2) :=
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  have hrt' := abs_le.1 hrt
  -- `r1 = x - n·LN2H`, exact
  have hHn : |(n : ℝ) * (1453635 / 2097152 - L)| ≤ 1 / 2 ^ 20 := by
    have hLH : |1453635 / 2097152 - L| ≤ 1 / 2 ^ 27 := by
      have hc : |(1072225 / 562949953421312 : ℝ)| ≤ 1 / 2 ^ 28 := by norm_num [abs_le]
      have e : (1453635 / 2097152 - L : ℝ) =
          (1453635 / 2097152 - 1072225 / 562949953421312 - L) + 1072225 / 562949953421312 := by
        ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      have : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 28 ≤ 1 / 2 ^ 27 := by norm_num
      linarith only [hLc, this, hc]
    rw [abs_mul]
    calc |(n : ℝ)| * |1453635 / 2097152 - L| ≤ 126 * (1 / 2 ^ 27) :=
          mul_le_mul hnR hLH (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 20 := by norm_num
  have hr1b : |X - n * (1453635 / 2097152)| ≤ 7 / 20 := by
    have e : X - n * (1453635 / 2097152) = (X - n * L) - n * (1453635 / 2097152 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hrt, hHn]
  have hgrid : OnGrid (X - n * (1453635 / 2097152)) := by
    by_cases hx4 : 1 / 4 ≤ |X|
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-2) (by norm_num; exact hx4)
      have e : X - n * (1453635 / 2097152) = ((k - n * 23258160 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
        rw [hXd, hk]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hr1b
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-25 : ℤ))] at hb
      have : |((k - n * 23258160 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [e2] at hb
        generalize |((k - n * 23258160 : ℤ) : ℝ)| = z at hb ⊢
        have h7 := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
        rw [mul_assoc, show (1 / 2 ^ 25 * 2 ^ 25 : ℝ) = 1 by norm_num] at h7
        linarith only [h7]
      exact_mod_cast this
    · push Not at hx4
      have hn0 : n = 0 := by
        have hx4' := abs_lt.1 hx4
        have h1 : (n : ℝ) < 1 := by linarith only [hnX'.1, hx4'.2]
        have h2 : (-1 : ℝ) < n := by linarith only [hnX'.2, hx4'.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hn0]; simpa using onGrid_val hx
  set r1 := ExecFloat.Binary.fma nn cMLN2H x with hr1d
  have hr1e : val nn * val cMLN2H + val x = X - n * (1453635 / 2097152) := by
    rw [hnnv, hHv, hXd]; ring
  have hr1f : Fin32 r1 := fma_fin hnnf hHf hx (by rw [hr1e]; exact hr1b.trans (by norm_num))
  have hr1v : val r1 = X - n * (1453635 / 2097152) := by
    rw [hr1d, fma_exact hr1f (by rw [hr1e]; exact hgrid), hr1e]
  -- `r = RN(x - n·(LN2H - LN2L))`
  set z := X - n * (1453635 / 2097152 - 1072225 / 562949953421312) with hzd
  have hz : |z - (X - n * L)| ≤ 126 / 2 ^ 53 := by
    have e : z - (X - n * L) = -(n * (1453635 / 2097152 - 1072225 / 562949953421312 - L)) := by
      rw [hzd]; ring
    rw [e, abs_neg, abs_mul]
    calc |(n : ℝ)| * |1453635 / 2097152 - 1072225 / 562949953421312 - L| ≤ 126 * (1 / 2 ^ 53) :=
          mul_le_mul hnR hLc (abs_nonneg _) (by norm_num)
      _ = 126 / 2 ^ 53 := by ring
  have hzb : |z| ≤ 17329 / 50000 + 126 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub z (X - n * L); linarith only [this, hz, hrt]
  have hre : val nn * val cLN2L + val r1 = z := by
    rw [hnnv, hCv, hr1v, hzd]; ring
  set r := ExecFloat.Binary.fma nn cLN2L r1 with hrd
  have hrf : Fin32 r := fma_fin hnnf hCf hr1f (by
    rw [hre]; exact hzb.trans (by norm_num))
  have herr := fma_err hrf
  rw [hre] at herr
  have huz : u * |z| + η ≤ 17329 / 50000 / 2 ^ 24 + 1 / 2 ^ 70 := by
    rw [u_eq, η_eq]
    have : 1 / 16777216 * |z| ≤ 1 / 16777216 * (17329 / 50000 + 126 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hzb (by norm_num)
    have h2 : (1 : ℝ) / 16777216 * (17329 / 50000 + 126 / 2 ^ 53) +
        1 / 1427247692705959881058285969449495136382746624 ≤ 17329 / 50000 / 2 ^ 24 + 1 / 2 ^ 70 := by
      norm_num
    linarith only [this, h2]
  generalize u * |z| + η = W at herr huz
  refine ⟨n, hn, htf, by rw [htv, hnr]; ring, hrf, ?_, ?_, ?_⟩
  · have e : val r - (X - n * L) = (val r - z) + (z - (X - n * L)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : (17329 / 50000 / 2 ^ 24 + 1 / 2 ^ 70 + 126 / 2 ^ 53 : ℝ) ≤ 1733 / 5000 / 2 ^ 24 := by
      norm_num
    linarith only [herr, huz, hz, this]
  · have hab := abs_sub_abs_le_abs_sub (val r) z
    have : (17329 / 50000 + 126 / 2 ^ 53 + (17329 / 50000 / 2 ^ 24 + 1 / 2 ^ 70) : ℝ) ≤
        1733 / 5000 := by norm_num
    linarith only [herr, huz, hzb, this, hab]
  · intro hn126
    rw [hn126]; push_cast
    linarith only [hx'.1, hL1]

/-! ## The fast path -/

/-- `e^δ` within `Δ + Δ²` of `1` for `|δ| ≤ Δ ≤ 1`. -/
private theorem exp_near_one {δ Δ : ℝ} (h : |δ| ≤ Δ) (h1 : Δ ≤ 1) : |Real.exp δ - 1| ≤ Δ + Δ ^ 2 := by
  have hq := Real.abs_exp_sub_one_sub_id_le (h.trans h1)
  have e : Real.exp δ - 1 = (Real.exp δ - 1 - δ) + δ := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hsq : δ ^ 2 ≤ Δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [hq, hsq, h]

/-- **The fast path**: within `εk + 0.347·2^-24` of `e^x`, relatively, `εk ≤ 2^-23` the kernel's
relative error on `|r| ≤ 0.3466`. -/
theorem epFast_spec {K : Binary32 → Binary32} {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk ≤ 1 / 2 ^ 23)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - Real.exp (val r)| ≤ εk * Real.exp (val r))
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    Fin32 (epFast K x) ∧
      |val (epFast K x) - Real.exp (val x)| ≤ (εk + 347 / 1000 / 2 ^ 24) * Real.exp (val x) := by
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, hn126⟩ := epRed_spec hx h
  obtain ⟨hsf, hsv⟩ := e2pScale_spec htf htv hn
  set r := ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cLN2L
    (ExecFloat.Binary.fma (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15 - Mathri.Pi.c15) cMLN2H x)
    with hr
  set R := val x - n * Real.log 2 with hRd
  obtain ⟨hpf, hp⟩ := hK r hrf hrb
  set p := K r with hpd
  -- `e^r` and `p`
  have hrb' := abs_le.1 hrb
  have hE0 := Real.exp_pos (val r)
  have hElo : 6534 / 10000 ≤ Real.exp (val r) := by
    linarith only [Real.add_one_le_exp (val r), hrb'.1]
  have hEhi : Real.exp (val r) ≤ 154 / 100 := by
    have h1 := Real.add_one_le_exp (-val r)
    have h2 : Real.exp (val r) * Real.exp (-val r) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h1, h2, hrb'.2, hE0]
  have hεE : εk * Real.exp (val r) ≤ 2 / 2 ^ 23 := by
    calc εk * Real.exp (val r) ≤ 1 / 2 ^ 23 * 2 := mul_le_mul hε (by linarith only [hEhi]) hE0.le
          (by norm_num)
      _ = 2 / 2 ^ 23 := by ring
  have hp' := abs_le.1 hp
  have hplo : 1 / 2 ≤ val p := by linarith only [hp'.1, hεE, hElo]
  have hphi : val p < 2 := by linarith only [hp'.2, hεE, hEhi]
  have hp1 : n = -126 → 1 ≤ val p := by
    intro h1
    have h33 := hn126 h1
    have hd := abs_le.1 hrd
    have : 33 / 100 - 1733 / 5000 / 2 ^ 24 ≤ val r := by linarith only [hd.1, h33]
    have := Real.add_one_le_exp (val r)
    linarith only [hp'.1, hεE, this, ‹33 / 100 - 1733 / 5000 / 2 ^ 24 ≤ val r›]
  -- `p·2^n`, exact and finite
  have hgrid := mul_pow2_onGrid hpf hplo hphi hn hp1
  have hn' := abs_le.1 hn
  have h2k : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have h2k0 : (0 : ℝ) < 2 ^ n := by positivity
  have hmf : Fin32 (p * e2pScale (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15)) := mul_fin hpf hsf (by
    rw [hsv, abs_mul, abs_of_pos (by linarith only [hplo] : (0 : ℝ) < val p), abs_of_pos h2k0]
    calc val p * 2 ^ n ≤ 2 * 2 ^ (126 : ℤ) := mul_le_mul hphi.le h2k h2k0.le (by norm_num)
      _ = 2 ^ (127 : ℤ) := by norm_num)
  have hmv : val (p * e2pScale (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15)) = val p * 2 ^ n := by
    rw [mul_val hmf, hsv, roundAt_of_onGrid hgrid]
  have hfast : epFast K x = p * e2pScale (ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15) := rfl
  rw [hfast]
  refine ⟨hmf, ?_⟩
  -- `p` against `e^R`
  have hER := Real.exp_pos R
  have hδ : |Real.exp (val r - R) - 1| ≤ 1733 / 5000 / 2 ^ 24 + (1733 / 5000 / 2 ^ 24) ^ 2 :=
    exp_near_one hrd (by norm_num)
  have hrR : Real.exp (val r) = Real.exp R * Real.exp (val r - R) := by
    rw [← Real.exp_add]; ring_nf
  have hpR : |val p - Real.exp R| ≤ (εk + 347 / 1000 / 2 ^ 24) * Real.exp R := by
    set D := Real.exp (val r - R) - 1 with hD
    have hrR' : Real.exp (val r) = Real.exp R + Real.exp R * D := by rw [hrR, hD]; ring
    rw [hrR'] at hp
    have e : val p - Real.exp R = (val p - (Real.exp R + Real.exp R * D)) + Real.exp R * D := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hER]
    have hD1 : |D| ≤ 1733 / 5000 / 2 ^ 24 + (1733 / 5000 / 2 ^ 24) ^ 2 := hδ
    have hD2 : D ≤ |D| := le_abs_self D
    have h1 : εk * (Real.exp R + Real.exp R * D) ≤
        εk * Real.exp R + 1 / 2 ^ 23 * (Real.exp R * |D|) := by
      have : εk * (Real.exp R * D) ≤ εk * (Real.exp R * |D|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 hER.le) hε0
      have h' : εk * (Real.exp R * |D|) ≤ 1 / 2 ^ 23 * (Real.exp R * |D|) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
      linarith only [this, h']
    have h2 : Real.exp R * |D| ≤ Real.exp R * (1733 / 5000 / 2 ^ 24 + (1733 / 5000 / 2 ^ 24) ^ 2) :=
      mul_le_mul_of_nonneg_left hD1 hER.le
    have h3 : (1 + 1 / 2 ^ 23) * (1733 / 5000 / 2 ^ 24 + (1733 / 5000 / 2 ^ 24) ^ 2 : ℝ) ≤
        347 / 1000 / 2 ^ 24 := by norm_num
    have h4 : (1 + 1 / 2 ^ 23) * (Real.exp R * |D|) ≤ 347 / 1000 / 2 ^ 24 * Real.exp R := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 23)
      have h5 := mul_le_mul_of_nonneg_right h3 hER.le
      linarith only [this, h5]
    nlinarith only [hp, h1, h4]
  -- `e^x = 2^n·e^R`
  have hx2 : Real.exp (val x) = 2 ^ n * Real.exp R := by
    rw [← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, ← Real.exp_add, hRd]; ring_nf
  rw [hmv, hx2, show val p * 2 ^ n - 2 ^ n * Real.exp R = 2 ^ n * (val p - Real.exp R) by ring,
    abs_mul, abs_of_pos h2k0]
  calc (2 : ℝ) ^ n * |val p - Real.exp R| ≤ 2 ^ n * ((εk + 347 / 1000 / 2 ^ 24) * Real.exp R) :=
        mul_le_mul_of_nonneg_left hpR h2k0.le
    _ = (εk + 347 / 1000 / 2 ^ 24) * (2 ^ n * Real.exp R) := by ring

end Mathri.Exp
