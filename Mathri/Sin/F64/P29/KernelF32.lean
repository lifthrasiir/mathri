/-
A binary64 kernel within `2^29` ulps (`p = 29`), the corrections in binary32: the work version
`mathri_sin_p29_f32`, kept to measure the demotion (`Mathri.Sin.F64.P26.Kernel` is faster in scalar code). With the
same table and reduction, and `f = rnd` to binary32,

    rf = f(rh);  z = rf·rf;  ps = (rf·z)·S1;  pc = z·(-1/2)                   (binary32)
    c = fma(f(sh), pc, f(ch)·ps)                                          (binary32)
    y = sh + fma(ch, rh, fma(ch, rl, ext(c)))                             (binary64)

with `S1 = -1/6` in binary32: degree 3 for `sin`, 2 for `cos`. Only the corrections
`c ≈ S·(cos h - 1) + C·(sin h - h)`, at most `2^-12.5` of the result, are in binary32 (`d4_corr`:
within `2^-28·|S| + 2^-29·|h|`); the leading `sh + ch·rh` and the reduction's `rl` stay in binary64
(`d4K_real`). `d1_rel` then gives just over `2^-25·|sin x|`: within `2^29` ulps.
-/
import Mathri.Sin.F64.P26.Kernel
import Mathri.F64.Cvt

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- The binary32 rounding error, with numerals for `u` and `η`. -/
theorem weaken32 {x z : ℝ} (h : |x - z| ≤ F32.u * |z| + F32.η) :
    |x - z| ≤ 1 / 16777216 * |z| + 1 / 2 ^ 150 := by
  rw [F32.u_eq, F32.η_eq] at h; norm_num at h ⊢; linarith

/-- One rounded binary32 multiplication. -/
theorem rn32_mul {a b : Binary32} {A B : ℝ} (ha : F32.Fin32 a) (hb : F32.Fin32 b)
    (hA : |F32.val a| ≤ A) (hB : |F32.val b| ≤ B) (hAB : A * B ≤ 1) :
    F32.Fin32 (a * b) ∧ |F32.val (a * b) - F32.val a * F32.val b| ≤
      1 / 16777216 * |F32.val a * F32.val b| + 1 / 2 ^ 150 := by
  have hp := pm hA hB
  have hf : F32.Fin32 (a * b) := F32.mul_fin ha hb (hp.trans (hAB.trans (by
    rw [F32.two_127]; norm_num)))
  exact ⟨hf, weaken32 (F32.mul_err hf)⟩

/-- One rounded binary32 FMA. -/
theorem rn32_fma {a b c : Binary32} {A B C : ℝ} (ha : F32.Fin32 a) (hb : F32.Fin32 b)
    (hc : F32.Fin32 c) (hA : |F32.val a| ≤ A) (hB : |F32.val b| ≤ B) (hC : |F32.val c| ≤ C)
    (hABC : A * B + C ≤ 1) :
    F32.Fin32 (ExecFloat.Binary.fma a b c) ∧
      |F32.val (ExecFloat.Binary.fma a b c) - (F32.val a * F32.val b + F32.val c)| ≤
        1 / 16777216 * |F32.val a * F32.val b + F32.val c| + 1 / 2 ^ 150 := by
  have hp : |F32.val a * F32.val b + F32.val c| ≤ A * B + C :=
    (abs_add_le _ _).trans (add_le_add (pm hA hB) hC)
  have hf : F32.Fin32 (ExecFloat.Binary.fma a b c) := F32.fma_fin ha hb hc (hp.trans (hABC.trans (by
    rw [F32.two_127]; norm_num)))
  exact ⟨hf, weaken32 (F32.fma_err hf)⟩

/-- `rnd` of a small binary64 value: finite, within `2^-24` relative plus `2^-150`. -/
theorem rn32_rnd {a : Binary64} (ha : Fin64 a) (hA : |val a| ≤ 1) :
    F32.Fin32 (rndF a) ∧ |F32.val (rndF a) - val a| ≤ 1 / 16777216 * |val a| + 1 / 2 ^ 150 := by
  obtain ⟨hf, hv⟩ := rnd_spec ha (hA.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [hv]
  exact weaken32 (F32.round_err _)

/-- The rounded powers `Z ≈ h²` and `Q ≈ h³` of the reduced argument (binary32 products), with
the bounds in terms of `h`. -/
theorem d4_pow {h R Z Q : ℝ} (hh : |h| ≤ 1 / 80)
    (eR : |R - h| ≤ 1 / 16777216 * |h| + 1 / 2 ^ 150)
    (eZ : |Z - R * R| ≤ 1 / 16777216 * |R * R| + 1 / 2 ^ 150)
    (eQ : |Q - R * Z| ≤ 1 / 16777216 * |R * Z| + 1 / 2 ^ 150) :
    |Z - h * h| ≤ 1 / 2 ^ 21 * (h * h) + 1 / 2 ^ 144 ∧ |Z| ≤ 1 / 5000 ∧
      |Z| ≤ 2 * (h * h) + 1 / 2 ^ 144 ∧
      |Q - h * (h * h)| ≤ 1 / 2 ^ 19 * (|h| * (h * h)) + 1 / 2 ^ 138 ∧
      |Q| ≤ 2 * (|h| * (h * h)) + 1 / 2 ^ 137 := by
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [hXH]; nlinarith only [mul_le_mul hh hh hH0 (by norm_num : (0:ℝ) ≤ 1 / 80)]
  -- `R`, `Z`, `Q` against `h`, `h²`, `h³`
  have hR : |R| ≤ 1 / 79 := by have := abs_le_of_sub eR; linarith
  have hRh : |R| ≤ 2 * |h| + 1 / 2 ^ 150 := by have := abs_le_of_sub eR; linarith
  have hRR : |R * R - h * h| ≤ 1 / 2 ^ 22 * (h * h) + 1 / 2 ^ 145 := by
    have e : R * R - h * h = (R - h) * (R + h) := by ring
    rw [e, abs_mul]
    have h1 : |R + h| ≤ 3 * |h| + 1 / 2 ^ 150 := (abs_add_le _ _).trans (by linarith)
    have h2 := mul_le_mul eR h1 (abs_nonneg _) (by positivity)
    have h3 : (1 / 16777216 * |h| + 1 / 2 ^ 150) * (3 * |h| + 1 / 2 ^ 150) ≤
        1 / 2 ^ 22 * (h * h) + 1 / 2 ^ 145 := by
      rw [hXH]; nlinarith only [hh, hH0, mul_nonneg hH0 hH0]
    linarith
  have hRR1 : |R * R| ≤ 1 / 6000 := by
    have := abs_le_of_sub hRR; rw [abs_of_nonneg hX0] at this; linarith
  have hZ : |Z - h * h| ≤ 1 / 2 ^ 21 * (h * h) + 1 / 2 ^ 144 := by
    have := abs_le_of_sub hRR; rw [abs_of_nonneg hX0] at this
    have e : Z - h * h = (Z - R * R) + (R * R - h * h) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have hZ1 : |Z| ≤ 1 / 5000 := by
    have := abs_le_of_sub hZ; rw [abs_of_nonneg hX0] at this; linarith
  have hZb : |Z| ≤ 2 * (h * h) + 1 / 2 ^ 144 := by
    have := abs_le_of_sub hZ; rw [abs_of_nonneg hX0] at this; linarith
  have hRZ : |R * Z - h * (h * h)| ≤ 1 / 2 ^ 20 * (|h| * (h * h)) + 1 / 2 ^ 140 := by
    have e : R * Z - h * (h * h) = (R - h) * Z + h * (Z - h * h) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul eR hZb (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hZ hH0
    have h3 : (1 / 16777216 * |h| + 1 / 2 ^ 150) * (2 * (h * h) + 1 / 2 ^ 144) ≤
        1 / 2 ^ 22 * (|h| * (h * h)) + 1 / 2 ^ 142 := by
      have : |h| * (h * h) ≤ 1 / 80 * (1 / 6400) := mul_le_mul hh hX1 hX0 (by norm_num)
      nlinarith only [this, hX1, hh, hH0, hX0]
    have h4 : |h| * (1 / 2 ^ 21 * (h * h) + 1 / 2 ^ 144) ≤
        1 / 2 ^ 21 * (|h| * (h * h)) + 1 / 2 ^ 150 := by
      nlinarith only [hh, hH0, hX0]
    linarith
  have hP0 : 0 ≤ |h| * (h * h) := mul_nonneg hH0 hX0
  have hP1 : |h| * (h * h) ≤ 1 / 6400 * |h| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX1 hH0
  have hhhh : |h * (h * h)| = |h| * (h * h) := by rw [abs_mul, abs_of_nonneg hX0]
  have hRZ1 : |R * Z| ≤ 2 * (|h| * (h * h)) + 1 / 2 ^ 139 := by
    have := abs_le_of_sub hRZ; rw [hhhh] at this; linarith
  have hQ : |Q - h * (h * h)| ≤ 1 / 2 ^ 19 * (|h| * (h * h)) + 1 / 2 ^ 138 := by
    have e : Q - h * (h * h) = (Q - R * Z) + (R * Z - h * (h * h)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have hQb : |Q| ≤ 2 * (|h| * (h * h)) + 1 / 2 ^ 137 := by
    have := abs_le_of_sub hQ; rw [hhhh] at this; linarith
  exact ⟨hZ, hZ1, hZb, hQ, hQb⟩

/-- `PC = Z·(-1/2)` against `cos h - 1`. -/
theorem d4_pc {h Z PC : ℝ} (hh : |h| ≤ 1 / 80)
    (hZ : |Z - h * h| ≤ 1 / 2 ^ 21 * (h * h) + 1 / 2 ^ 144) (hZ1 : |Z| ≤ 1 / 5000)
    (hZb : |Z| ≤ 2 * (h * h) + 1 / 2 ^ 144)
    (ePC : |PC - Z * (-1 / 2)| ≤ 1 / 16777216 * |Z * (-1 / 2)| + 1 / 2 ^ 150) :
    |PC - (Real.cos h - 1)| ≤ 1 / 2 ^ 17 * (h * h) + 1 / 2 ^ 143 ∧ |PC| ≤ 1 / 12000 := by
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [hXH]; nlinarith only [mul_le_mul hh hh hH0 (by norm_num : (0:ℝ) ≤ 1 / 80)]
  have hcos := cos_taylor2 h
  have hPC : |PC - (Real.cos h - 1)| ≤ 1 / 2 ^ 17 * (h * h) + 1 / 2 ^ 143 := by
    have e : PC - (Real.cos h - 1) = (PC - Z * (-1 / 2)) - (Z - h * h) / 2 -
        (Real.cos h - (1 - h ^ 2 / 2)) := by ring
    rw [e]
    have hZ2 : |(Z - h * h) / 2| ≤ 1 / 2 ^ 22 * (h * h) + 1 / 2 ^ 145 := by
      rw [abs_div, abs_two]; linarith
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ePC hZ2)) hcos) |>.trans ?_
    have h1 : |Z * (-1 / 2)| ≤ 1 / 10000 := by rw [abs_mul]; norm_num; linarith
    have h2 : |Z * (-1 / 2)| ≤ h * h + 1 / 2 ^ 145 := by rw [abs_mul]; norm_num; linarith
    have h4 : |h| ^ 4 / 24 ≤ 1 / 153600 * (h * h) := by
      have : |h| ^ 4 = (h * h) * (h * h) := by rw [hXH]; ring
      rw [this]; nlinarith only [mul_le_mul_of_nonneg_left hX1 hX0]
    linarith
  have hPC1 : |PC| ≤ 1 / 12000 := by
    have := abs_le_of_sub hPC
    have := Real.cos_le_one h
    have := abs_cos_sub_one_le h
    have : h ^ 2 / 2 ≤ 1 / 12800 := by nlinarith only [hX1]
    linarith
  exact ⟨hPC, hPC1⟩

/-- `PS = Q·S1` against `sin h - h`. -/
theorem d4_ps {h Q PS S1 : ℝ} (hh : |h| ≤ 1 / 80) (hS1 : |S1 + 1 / 6| ≤ 1 / 2 ^ 27)
    (hS1b : |S1| ≤ 1 / 5)
    (hQ : |Q - h * (h * h)| ≤ 1 / 2 ^ 19 * (|h| * (h * h)) + 1 / 2 ^ 138)
    (hQb : |Q| ≤ 2 * (|h| * (h * h)) + 1 / 2 ^ 137)
    (ePS : |PS - Q * S1| ≤ 1 / 16777216 * |Q * S1| + 1 / 2 ^ 150) :
    |PS - (Real.sin h - h)| ≤ 1 / 2 ^ 18 * (|h| * (h * h)) + 1 / 2 ^ 137 ∧
      |PS| ≤ 1 / 5 * (|h| * (h * h)) + 1 / 2 ^ 137 ∧ |PS| ≤ 1 / 30000 * |h| + 1 / 2 ^ 137 := by
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [hXH]; nlinarith only [mul_le_mul hh hh hH0 (by norm_num : (0:ℝ) ≤ 1 / 80)]
  have hP0 : 0 ≤ |h| * (h * h) := mul_nonneg hH0 hX0
  have hP1 : |h| * (h * h) ≤ 1 / 6400 * |h| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX1 hH0
  have hhhh : |h * (h * h)| = |h| * (h * h) := by rw [abs_mul, abs_of_nonneg hX0]
  have hsin := sin_taylor3 h
  have hPS : |PS - (Real.sin h - h)| ≤ 1 / 2 ^ 18 * (|h| * (h * h)) + 1 / 2 ^ 137 := by
    have e : PS - (Real.sin h - h) = (PS - Q * S1) + (Q - h * (h * h)) * S1 +
        h * (h * h) * (S1 + 1 / 6) - (Real.sin h - (h - h ^ 3 / 6)) := by ring
    rw [e]
    have hQS : |Q * S1| ≤ 1 / 2 * (|h| * (h * h)) + 1 / 2 ^ 139 := by
      rw [abs_mul]
      have := mul_le_mul hQb hS1b (abs_nonneg _) (by positivity)
      linarith only [this, hP0]
    have t2 : |(Q - h * (h * h)) * S1| ≤ 1 / 2 ^ 21 * (|h| * (h * h)) + 1 / 2 ^ 140 := by
      rw [abs_mul]
      have := mul_le_mul hQ hS1b (abs_nonneg _) (by positivity)
      linarith only [this, hP0]
    have t3 : |h * (h * h) * (S1 + 1 / 6)| ≤ 1 / 2 ^ 27 * (|h| * (h * h)) := by
      rw [abs_mul, hhhh, mul_comm]; exact mul_le_mul_of_nonneg_right hS1 hP0
    have t4 : |h| ^ 5 / 120 ≤ 1 / 768000 * (|h| * (h * h)) := by
      have : |h| ^ 5 = (|h| * (h * h)) * (h * h) := by rw [hXH]; ring
      rw [this]; nlinarith only [mul_le_mul_of_nonneg_left hX1 hP0]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ePS t2)) t3)) hsin) |>.trans ?_
    linarith
  have hPS1 : |PS| ≤ 1 / 5 * (|h| * (h * h)) + 1 / 2 ^ 137 := by
    have := abs_le_of_sub hPS
    have := Mathri.Real.abs_sin_sub_self_le h
    have : |h| ^ 3 / 6 = 1 / 6 * (|h| * (h * h)) := by rw [hXH]; ring
    linarith
  have hPS2 : |PS| ≤ 1 / 30000 * |h| + 1 / 2 ^ 137 := by linarith
  exact ⟨hPS, hPS1, hPS2⟩

set_option maxHeartbeats 4000000 in
/-- **The binary32 corrections**: `c` against `S·(cos h - 1) + C·(sin h - h)`. -/
theorem d4_corr {S C SH CH h R Z Q PS PC sf cf M c S1 : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH2 : |SH| ≤ 2 * |S|) (hSH1 : |SH| ≤ 1) (hCH : |CH| ≤ 1)
    (hSS : |SH - S| ≤ 1 / 2 ^ 50 * |S|) (hCC : |CH - C| ≤ 1 / 2 ^ 51)
    (hh : |h| ≤ 1 / 80) (hS1 : |S1 + 1 / 6| ≤ 1 / 2 ^ 27) (hS1b : |S1| ≤ 1 / 5)
    (eR : |R - h| ≤ 1 / 16777216 * |h| + 1 / 2 ^ 150)
    (eZ : |Z - R * R| ≤ 1 / 16777216 * |R * R| + 1 / 2 ^ 150)
    (eQ : |Q - R * Z| ≤ 1 / 16777216 * |R * Z| + 1 / 2 ^ 150)
    (ePS : |PS - Q * S1| ≤ 1 / 16777216 * |Q * S1| + 1 / 2 ^ 150)
    (ePC : |PC - Z * (-1 / 2)| ≤ 1 / 16777216 * |Z * (-1 / 2)| + 1 / 2 ^ 150)
    (esf : |sf - SH| ≤ 1 / 16777216 * |SH| + 1 / 2 ^ 150)
    (ecf : |cf - CH| ≤ 1 / 16777216 * |CH| + 1 / 2 ^ 150)
    (eM : |M - cf * PS| ≤ 1 / 16777216 * |cf * PS| + 1 / 2 ^ 150)
    (ec : |c - (sf * PC + M)| ≤ 1 / 16777216 * |sf * PC + M| + 1 / 2 ^ 150) :
    |c - (S * (Real.cos h - 1) + C * (Real.sin h - h))| ≤
      1 / 2 ^ 28 * |S| + 1 / 2 ^ 29 * |h| + 1 / 2 ^ 130 ∧
      |c| ≤ 1 / 3000 * |S| + 1 / 12000 * |h| + 1 / 2 ^ 132 := by
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hA0 : 0 ≤ |S| := abs_nonneg S
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [hXH]; nlinarith only [mul_le_mul hh hh hH0 (by norm_num : (0:ℝ) ≤ 1 / 80)]
  -- `R`, `Z`, `Q` against `h`, `h²`, `h³`
  obtain ⟨hZ, hZ1, hZb, hQ, hQb⟩ := d4_pow hh eR eZ eQ
  -- the polynomials against `cos h - 1` and `sin h - h`
  obtain ⟨hPC, hPC1⟩ := d4_pc hh hZ hZ1 hZb ePC
  obtain ⟨hPS, hPS1, hPS2⟩ := d4_ps hh hS1 hS1b hQ hQb ePS
  -- the products
  have hsf : |sf| ≤ 3 * |S| + 1 / 2 ^ 150 := by
    have h0 := abs_le_of_sub esf
    have : 1 / 16777216 * |SH| ≤ 1 / 16777216 * (2 * |S|) := by linarith only [hSH2]
    linarith only [h0, this, hSH2, hA0]
  have hsf1 : |sf| ≤ 2 := by
    have h0 := abs_le_of_sub esf; linarith only [h0, hSH1]
  have hcf : |cf| ≤ 2 := by
    have h0 := abs_le_of_sub ecf; linarith only [h0, hCH]
  have hsfPC : |sf * PC| ≤ 1 / 4000 * |S| + 1 / 2 ^ 150 := by
    rw [abs_mul]
    have := mul_le_mul hsf hPC1 (abs_nonneg _) (by positivity)
    linarith only [this, hA0]
  have hcfPS : |cf * PS| ≤ 1 / 14000 * |h| + 1 / 2 ^ 135 := by
    rw [abs_mul]
    have := mul_le_mul hcf hPS2 (abs_nonneg _) (by norm_num)
    linarith only [this, hH0]
  have hM : |M| ≤ 1 / 13000 * |h| + 1 / 2 ^ 134 := by
    have h0 := abs_le_of_sub eM; linarith only [h0, hcfPS, hH0]
  have hm : |sf * PC + M| ≤ 1 / 4000 * |S| + 1 / 13000 * |h| + 1 / 2 ^ 133 :=
    (abs_add_le _ _).trans (by linarith only [hsfPC, hM, hA0, hH0])
  -- the error terms
  have t1 : |(sf - SH) * PC| ≤ 1 / 2 ^ 36 * |S| + 1 / 2 ^ 150 := by
    rw [abs_mul]
    have := mul_le_mul esf hPC1 (abs_nonneg _) (by positivity)
    linarith only [this, hSH2, hA0]
  have t2 : |(SH - S) * PC| ≤ 1 / 2 ^ 63 * |S| := by
    rw [abs_mul]
    have := mul_le_mul hSS hPC1 (abs_nonneg _) (by positivity)
    linarith only [this, hA0]
  have t3 : |S * (PC - (Real.cos h - 1))| ≤ 1 / 2 ^ 29 * |S| + 1 / 2 ^ 143 := by
    rw [abs_mul]
    have h1 : |PC - (Real.cos h - 1)| ≤ 1 / 2 ^ 29 + 1 / 2 ^ 143 := by
      linarith only [hPC, hX1, hX0]
    have h2 := mul_le_mul_of_nonneg_left h1 hA0
    have h3 : |S| * (1 / 2 ^ 143) ≤ 1 / 2 ^ 143 := mul_le_of_le_one_left (by norm_num) hS
    linarith only [h2, h3, hA0]
  have t4 : |(cf - CH) * PS| ≤ 1 / 2 ^ 37 * |h| + 1 / 2 ^ 136 := by
    rw [abs_mul]
    have h1 : |cf - CH| ≤ 1 / 2 ^ 23 := by linarith only [ecf, hCH]
    have := mul_le_mul h1 hPS2 (abs_nonneg _) (by norm_num)
    linarith only [this, hH0]
  have t5 : |(CH - C) * PS| ≤ 1 / 2 ^ 60 * |h| + 1 / 2 ^ 180 := by
    rw [abs_mul]
    have := mul_le_mul hCC hPS2 (abs_nonneg _) (by norm_num)
    linarith only [this, hH0]
  have t6 : |C * (PS - (Real.sin h - h))| ≤ 1 / 2 ^ 30 * |h| + 1 / 2 ^ 137 := by
    rw [abs_mul]
    have hP0 : 0 ≤ |h| * (h * h) := mul_nonneg hH0 hX0
    have hP1 : |h| * (h * h) ≤ 1 / 6400 * |h| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX1 hH0
    have h1 : |PS - (Real.sin h - h)| ≤ 1 / 2 ^ 30 * |h| + 1 / 2 ^ 137 := by
      linarith only [hPS, hP0, hP1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans h1
  have e : c - (S * (Real.cos h - 1) + C * (Real.sin h - h)) =
      (c - (sf * PC + M)) + (M - cf * PS) + (sf - SH) * PC + (SH - S) * PC +
        S * (PC - (Real.cos h - 1)) + (cf - CH) * PS + (CH - C) * PS +
        C * (PS - (Real.sin h - h)) := by ring
  constructor
  · rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ec eM)) t1)) t2)) t3)) t4)) t5)) t6) |>.trans ?_
    linarith only [hm, hcfPS, hA0, hH0]
  · have := abs_le_of_sub ec; linarith only [this, hm, hA0, hH0]

set_option maxHeartbeats 2000000 in
/-- The `p = 29` kernel's binary64 part, on real numbers: `y = sh + fma(ch, rh, fma(ch, rl, c))`
against `sin(a + h + l)`. -/
theorem d4K_real {S C SH SL CH CL h l c a1 a2 y εt : ℝ}
    (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52) (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hc : |c - (S * (Real.cos h - 1) + C * (Real.sin h - h))| ≤
      1 / 2 ^ 28 * |S| + 1 / 2 ^ 29 * |h| + 1 / 2 ^ 130)
    (hcb : |c| ≤ 1 / 3000 * |S| + 1 / 12000 * |h| + 1 / 2 ^ 132)
    (ea1 : |a1 - (CH * l + c)| ≤ u * |CH * l + c| + η)
    (ea2 : |a2 - (CH * h + a1)| ≤ u * |CH * h + a1| + η)
    (ey : |y - (SH + a2)| ≤ u * |SH + a2| + η) :
    |y - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 27 * |S| + 1 / 2 ^ 28 * |h| + 1 / 2 ^ 118 := by
  replace ea1 := weaken_η ea1; replace ea2 := weaken_η ea2; replace ey := weaken_η ey
  obtain ⟨hΔc, hΔs⟩ := d1_add_small h l
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hA0 : 0 ≤ |S| := abs_nonneg S
  have hl0 : 0 ≤ |l| := abs_nonneg l
  have hl1 : |l| ≤ 1 / 2 ^ 56 := by linarith
  have hhl : |h| * |l| ≤ 1 / 80 * (1 / 2 ^ 56) := mul_le_mul hh hl1 hl0 (by norm_num)
  have hl2 : l ^ 2 ≤ 1 / 2 ^ 112 := by
    have := mul_le_mul hl1 hl1 hl0 (by norm_num); rw [sq, ← abs_mul_abs_self]; linarith
  have hΔc' : |Real.cos (h + l) - Real.cos h| ≤ 1 / 2 ^ 62 := by linarith
  have hΔs' : |Real.sin (h + l) - Real.sin h - l| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
    have t1 : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 63 * |h| := by
      have := mul_le_mul_of_nonneg_left (hl2.trans (by norm_num : (1 : ℝ) / 2 ^ 112 ≤ 1 / 2 ^ 62)) hH0
      linarith
    have t2 : h ^ 2 / 2 * |l| ≤ 1 / 2 ^ 63 * |h| := by
      have e : h ^ 2 / 2 * |l| = |h| * (|h| * |l|) / 2 := by rw [← sq_abs]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hhl hH0
      linarith
    have t3 : |l| ^ 3 / 6 ≤ 1 / 2 ^ 168 := by
      have : |l| ^ 3 ≤ (1 / 2 ^ 56) ^ 3 := pow_le_pow_left₀ hl0 hl1 3
      have e : (1 / 2 ^ 56 : ℝ) ^ 3 = 1 / 2 ^ 168 := by norm_num
      linarith
    linarith
  have hBA : |SH| ≤ 2 * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |SH| ≤ |SH + SL| + |SL| := by
      have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    linarith
  have hSS : |SH - S| ≤ 1 / 2 ^ 60 * |S| + 1 / 2 ^ 51 * |S| := by
    have e : SH - S = (SH + SL - S) - SL := by ring
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hCC : |CH - C| ≤ 1 / 2 ^ 51 := by
    have e : CH - C = (CH + CL - C) - CL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  -- the magnitudes before each rounding
  have hCl : |CH * l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left hl0 hCH).trans hl
  have hm1 : |CH * l + c| ≤ 1 / 3000 * |S| + 1 / 11000 * |h| + 2 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  have ha1 : |a1| ≤ 1 / 2900 * |S| + 1 / 10000 * |h| + 3 / 2 ^ 70 := by
    have := abs_le_of_sub ea1; linarith
  have hCh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hm2 : |CH * h + a1| ≤ 1 / 2900 * |S| + 10001 / 10000 * |h| + 3 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  have ha2 : |a2| ≤ 1 / 2800 * |S| + 10002 / 10000 * |h| + 4 / 2 ^ 70 := by
    have := abs_le_of_sub ea2; linarith
  have hm3 : |SH + a2| ≤ 2001 / 1000 * |S| + 10002 / 10000 * |h| + 4 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  -- the terms
  have t1 : |(CH - C) * h| ≤ 1 / 2 ^ 51 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCC hH0
  have t2 : |(CH - C) * l| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 50 * |h| + 1 / 2 ^ 70) := by
    rw [abs_mul]; exact mul_le_mul hCC hl hl0 (by norm_num)
  have t3 : |S * (Real.cos (h + l) - Real.cos h)| ≤ 1 / 2 ^ 62 * |S| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΔc' hA0
  have t4 : |C * (Real.sin (h + l) - Real.sin h - l)| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hΔs'
  have e : y - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (y - (SH + a2)) + (a2 - (CH * h + a1)) + (a1 - (CH * l + c)) + (SH - S) + (CH - C) * h +
        (CH - C) * l + (c - (S * (Real.cos h - 1) + C * (Real.sin h - h))) -
        S * (Real.cos (h + l) - Real.cos h) - C * (Real.sin (h + l) - Real.sin h - l) := by ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ey ea2)) ea1)) hSS)) t1)) t2)) hc)) t3)) t4) |>.trans ?_
  linarith

/-- The word `w` is a finite binary32 of value `q`. -/
def decodes32 (w : Nat) (q : ℚ) : Bool :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) == some q

theorem of_decodes32 {w : Nat} {q : ℚ} (h : decodes32 w q = true) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = q := by
  have h' : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q := by
    simpa [decodes32] using h
  exact ⟨FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary32)) h',
    ExecFloat.Binary.toReal_of_toRat?_eq_some h'⟩

/-- `-1/6` and `-1/2` in binary32. -/
def wS1f : Nat := 0xbe2aaaab
def wMHf : Nat := 0xbf000000

theorem d4_consts :
    (F32.Fin32 (ExecFloat.Binary.ofNatBits wS1f : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits wS1f : Binary32) = ((-11184811 : ℚ) / 67108864 : ℚ)) ∧
    (F32.Fin32 (ExecFloat.Binary.ofNatBits wMHf : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits wMHf : Binary32) = ((-1 : ℚ) / 2 : ℚ)) :=
  ⟨of_decodes32 (by decide +kernel), of_decodes32 (by decide +kernel)⟩

/-- The `p = 29` kernel. -/
def d4KS (S1f MHf : Binary32) (sh ch rh rl : Binary64) : Binary64 :=
  let rf := rndF rh
  let z := rf * rf
  let ps := (rf * z) * S1f
  let pc := z * MHf
  let c := ExecFloat.Binary.fma (rndF sh) pc (rndF ch * ps)
  sh + ExecFloat.Binary.fma ch rh (ExecFloat.Binary.fma ch rl (extF c))

/-- A crude bound after one rounding. -/
theorem crude {x z Z : ℝ} (h : |x - z| ≤ 1 / 16777216 * |z| + 1 / 2 ^ 150) (hz : |z| ≤ Z) :
    |x| ≤ 2 * Z + 1 / 2 ^ 150 := by
  have := abs_le_of_sub h
  have : (0 : ℝ) ≤ |z| := abs_nonneg z
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The `p = 29` kernel program against `sin(a + rh + rl)`. -/
theorem d4K_round {S1f MHf : Binary32} {sh ch rh rl : Binary64} {SL CL S C εt : ℝ}
    (fS1 : F32.Fin32 S1f) (fMH : F32.Fin32 MHf) (fsh : Fin64 sh) (fch : Fin64 ch)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |F32.val S1f + 1 / 6| ≤ 1 / 2 ^ 27) (hS1b : |F32.val S1f| ≤ 1 / 5)
    (hMH : F32.val MHf = -1 / 2)
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + SL - S| ≤ εt * |S|) (htC : |val ch + CL - C| ≤ εt)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) :
    Fin64 (d4KS S1f MHf sh ch rh rl) ∧
      |val (d4KS S1f MHf sh ch rh rl) -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 27 * |S| + 1 / 2 ^ 28 * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d4KS]
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- the table against `sin a`, `cos a`
  have hBA : |val sh| ≤ 2 * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |val sh| ≤ |val sh + SL| + |SL| := by
      have := abs_sub (val sh + SL) SL; rwa [add_sub_cancel_right] at this
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    linarith
  have hSS : |val sh - S| ≤ 1 / 2 ^ 50 * |S| := by
    have e : val sh - S = (val sh + SL - S) - SL := by ring
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hCC : |val ch - C| ≤ 1 / 2 ^ 51 := by
    have e : val ch - C = (val ch + CL - C) - CL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  -- the binary32 part
  obtain ⟨frf, eR⟩ := rn32_rnd frh h1
  have bR : |F32.val (rndF rh)| ≤ 1 / 79 := by have := abs_le_of_sub eR; linarith
  obtain ⟨fz, eZ⟩ := rn32_mul frf frf bR bR (by norm_num)
  have bZ : |F32.val (rndF rh * rndF rh)| ≤ 1 / 1000 := by
    have := crude eZ (pm bR bR); linarith
  obtain ⟨fq, eQ⟩ := rn32_mul frf fz bR bZ (by norm_num)
  have bQ : |F32.val (rndF rh * (rndF rh * rndF rh))| ≤ 1 / 1000 := by
    have := crude eQ (pm bR bZ); linarith
  obtain ⟨fps, ePS⟩ := rn32_mul fq fS1 bQ hS1b (by norm_num)
  have bPS : |F32.val (rndF rh * (rndF rh * rndF rh) * S1f)| ≤ 1 / 1000 := by
    have := crude ePS (pm bQ hS1b); linarith
  have bMH : |F32.val MHf| ≤ 1 / 2 := by rw [hMH]; norm_num
  obtain ⟨fpc, ePC⟩ := rn32_mul fz fMH bZ bMH (by norm_num)
  have bPC : |F32.val (rndF rh * rndF rh * MHf)| ≤ 1 / 500 := by
    have := crude ePC (pm bZ bMH); linarith
  rw [hMH] at ePC
  obtain ⟨fsf, esf⟩ := rn32_rnd fsh hSH
  obtain ⟨fcf, ecf⟩ := rn32_rnd fch hCH
  have bsf : |F32.val (rndF sh)| ≤ 3 := by have := crude esf hSH; linarith
  have bcf : |F32.val (rndF ch)| ≤ 3 := by have := crude ecf hCH; linarith
  obtain ⟨fM, eM⟩ := rn32_mul fcf fps bcf bPS (by norm_num)
  have bM : |F32.val (rndF ch * (rndF rh * (rndF rh * rndF rh) * S1f))| ≤ 1 / 100 := by
    have := crude eM (pm bcf bPS); linarith
  obtain ⟨fc, ec⟩ := rn32_fma fsf fpc fM bsf bPC bM (by norm_num)
  obtain ⟨hcorr, hcb⟩ := d4_corr hS hC hBA hSH hCH hSS hCC hh hS1 hS1b eR eZ eQ ePS ePC esf ecf eM ec
  -- the binary64 part
  obtain ⟨fe, ve⟩ := ext_spec fc
  have bc : |val (extF (ExecFloat.Binary.fma (rndF sh) (rndF rh * rndF rh * MHf)
      (rndF ch * (rndF rh * (rndF rh * rndF rh) * S1f))))| ≤ 1 := by
    rw [ve]
    have := Real.abs_sin_le_one 0
    have : |val rh| ≤ 1 / 80 := hh
    linarith
  obtain ⟨fa1, ea1, ba1⟩ := rn_fma fch frl fe hCH hl1 bc (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_fma fch frh fa1 hCH h1 ba1 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fsh fa2 hSH ba2 (by norm_num)
  rw [ve] at ea1
  exact ⟨fy, d4K_real hC hCH hSL hCL hεt1 htS htC hh hl hcorr hcb ea1 ea2 ey⟩

/-- The `p = 29` kernel at the table entry `i mod 256`: words `4i` and `4i + 2` only. -/
def d4Ker (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  d4KS (ExecFloat.Binary.ofNatBits wS1f) (ExecFloat.Binary.ofNatBits wMHf)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat) rh rl

/-- **The `p = 29` kernel is within `2^29` ulps.** -/
theorem d4Ker_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d4Ker T.ws) 29 (1 / 2 ^ 62) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, -, f2, -⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, -, htS⟩ := hS
  obtain ⟨hCH, hCL, -, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fMH, vMH⟩⟩ := d4_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  simp only [add_zero] at e0 e2
  rw [BitVec.add_zero] at e0
  unfold d4Ker
  simp only [hlen, e0, e2]
  simp only [add_zero] at f0 hSH hSL htS
  obtain ⟨fy, hk⟩ := d4K_round fS1 fMH f0 f2 frh frl
    (by rw [vS1]; push_cast; norm_num [abs_le]) (by rw [vS1]; push_cast; norm_num [abs_le])
    (by rw [vMH]; push_cast; ring)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH hSL hCL le_rfl htS htC hh hl
  rw [← Real.sin_add] at hk
  have hrel := d1_rel (ε := 1 / 2 ^ 62) (by norm_num) (by norm_num) hk le_rfl hl hX hr hred
    (by norm_num) (by norm_num) (by linarith) hlow
  exact ⟨fy, ulp_of_rel64 hrel (by norm_num)⟩

end Mathri.Sin
