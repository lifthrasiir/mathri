/-
The value of the binary32 `sinpi`, `cospi` and `tanpi` before their last rounding, with a kernel
`K` with the rounding error `PfKerOK` (with FMA or without) in a rounding mode `m`
(`Mathri.Pi.pfValGM`), at `0 ≤ a < 2^24` off the zeros and poles: within half an ulp of the
function (`pfValGM_spec`), so the last rounding is faithful (`pfPosGM_acc`); as
`Mathri.Pi.pfValM_spec`.

* `sinpi`, `cospi`: the kernel at the exact reduced argument is within `2^-39·|f| + 2^-189`
  (`pfKerGM_spec`), below half an ulp of `f ≠ 0`.
* `tanpi`: where `|sin(πa)·cos(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-24`, both kernels are within
  `2^-38` relative, the quotient in `m` adds `2u` (`Mathri.F64.divM_err`, with `|S/C| ≥ 2^-150`), together `2^-34·|tan|`
  (`pf_quot_rel`).

`pfClean` changes no value.
-/
module

public import Mathri.Pi.F32.P0.KerSpec
public import Mathri.Pi.F32.P0.Fn
import Mathri.Pi.F32.AnyMode.Red
import Mathri.Pi.F32.Spec
import Mathri.F64.ModeDiv
import Mathri.Sin.F32.P0.Faithful

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `pfClean` keeps finiteness and the value. -/
private theorem pfClean_spec {r : Binary64} (hr : Fin64 r) : Fin64 (pfClean r) ∧ val (pfClean r) = val r := by
  unfold pfClean
  split_ifs with h
  · have hb : ExecFloat.Binary.toNatBits r = 2 ^ 63 := by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 r)] at this
      exact this
    have hr' : r = ExecFloat.Binary.ofNatBits (2 ^ 63) := by
      rw [← hb, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨f0, v0⟩ := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
    obtain ⟨-, v1⟩ := F64.of_decodes (w := 2 ^ 63) (q := 0) (by decide +kernel)
    refine ⟨f0, ?_⟩
    rw [v0, hr', v1]
  · exact ⟨hr, rfl⟩

/-- The kernels' bound is below half an ulp of a nonzero value. -/
private theorem bnd_scM {R : ℝ} (hR : R ≠ 0) : 1 / 2 ^ 39 * |R| + 1 / 2 ^ 189 ≤ F32.ulp R / 2 := by
  have u1 := ulp_ge_min hR
  have u2 := F32.ulp_ge R
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at u1
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u2
  have h0 := abs_nonneg R
  linarith only [u1, u2]

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, on real numbers. -/
private theorem pf_quot_rel {S C s c q : ℝ} (hC : C ≠ 0) (hs : |s - S| ≤ 1 / 2 ^ 38 * |S|)
    (hc : |c - C| ≤ 1 / 2 ^ 38 * |C|) (hq : |q - s / c| ≤ 1 / 2 ^ 51 * |s / c|) :
    |q - S / C| ≤ 1 / 2 ^ 34 * |S / C| := by
  set k := |C| with hk
  have hk0 : 0 < k := abs_pos.2 hC
  have hc1 : (1 - 1 / 2 ^ 38) * k ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this; linarith only [hc, this]
  have hcpos : 0 < |c| := lt_of_lt_of_le (by positivity) hc1
  have hcne : c ≠ 0 := abs_pos.1 hcpos
  set T := |S / C| with hT
  have hTk : T * k = |S| := by rw [hT, abs_div, ← hk]; exact div_mul_cancel₀ _ hk0.ne'
  set D := s / c - S / C with hD
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by rw [hD]; field_simp; ring
  have hnum : |D| * (|c| * k) ≤ 1 / 2 ^ 37 * |S| * k := by
    rw [← abs_mul, ← abs_mul, hDe]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hk0.le
    have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg S)
    have : |S| * (1 / 2 ^ 38 * k) = 1 / 2 ^ 38 * |S| * k := by ring
    linarith only [h1, h2]
  have hD1 : |D| * ((1 - 1 / 2 ^ 38) * k) * k ≤ 1 / 2 ^ 37 * T * k * k := by
    have h3 : |D| * ((1 - 1 / 2 ^ 38) * k) ≤ |D| * |c| :=
      mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right h3 hk0.le
    have : 1 / 2 ^ 37 * |S| * k = 1 / 2 ^ 37 * T * k * k := by rw [← hTk]; ring
    have e1 : |D| * |c| * k = |D| * (|c| * k) := by ring
    linarith only [h4, hnum, this, e1]
  have hkk : 0 < k * k := by positivity
  have hD2 : |D| * (1 - 1 / 2 ^ 38) ≤ 1 / 2 ^ 37 * T := by
    have : |D| * (1 - 1 / 2 ^ 38) * (k * k) ≤ 1 / 2 ^ 37 * T * (k * k) := by
      have e1 : |D| * (1 - 1 / 2 ^ 38) * (k * k) = |D| * ((1 - 1 / 2 ^ 38) * k) * k := by ring
      have e2 : 1 / 2 ^ 37 * T * (k * k) = 1 / 2 ^ 37 * T * k * k := by ring
      linarith only [hD1, e1, e2]
    exact le_of_mul_le_mul_right this hkk
  have hT0 : 0 ≤ T := abs_nonneg _
  have hD3 : |D| ≤ 1 / 2 ^ 36 * T := by
    have : |D| * (1 - 1 / 2 ^ 38) ≤ 1 / 2 ^ 36 * T * (1 - 1 / 2 ^ 38) := by
      linarith only [hD2, hT0]
    exact le_of_mul_le_mul_right this (by norm_num)
  have hsc : |s / c| ≤ T + |D| := by
    have : s / c = S / C + D := by rw [hD]; ring
    rw [this]; exact abs_add_le _ _
  have e : q - S / C = (q - s / c) + D := by rw [hD]; ring
  rw [e]
  have := abs_add_le (q - s / c) D
  have h5 : 1 / 2 ^ 51 * |s / c| ≤ 1 / 2 ^ 51 * (T + 1 / 2 ^ 36 * T) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD3, hsc]) (by norm_num)
  linarith only [hq, hT0, hD3, this, h5]

/-- An index plus 64, modulo 256. -/
private theorem pf_idx_add64 {i : BitVec 32} {K : ℤ} (hi : i.toNat % 256 = (K % 256).toNat) :
    (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
  rw [BitVec.toNat_add]
  simp only [show (64#32).toNat = 64 from rfl]
  have := i.isLt
  omega

private theorem pi_half (A : ℝ) : Real.sin (Real.pi * (A + 1 / 2)) = Real.cos (Real.pi * A) := by
  rw [show Real.pi * (A + 1 / 2) = Real.pi * A + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

/-- The kernel for `cospi`, at the entry `i + 64`. -/
private theorem pfKerGM_cos {K7 : Ker7} (hKR : PfKerOK K7) {P : CRTab} {W : CRWords} (hI : CRInst P W) {A : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : val t = 128 * A - K) (hT : |128 * A - K| ≤ 1 / 2) :
    Fin64 (kerAt K7 W t (i + 64#32)) ∧
      |val (kerAt K7 W t (i + 64#32)) - Real.cos (Real.pi * A)| ≤
        1 / 2 ^ 39 * |Real.cos (Real.pi * A)| + 1 / 2 ^ 189 := by
  have e : 128 * (A + 1 / 2) - ((K + 64 : ℤ) : ℝ) = 128 * A - K := by push_cast; ring
  have h := pfKerGM_spec hKR hI (A := A + 1 / 2) (K := K + 64) (pf_idx_add64 hi) ht (by rw [e]; exact htv)
    (by rw [e]; exact hT)
  rw [pi_half] at h
  exact h

/-- A relative bound from the kernels' bound, away from zero. -/
private theorem rel_of_low {v R L : ℝ} (hL : 1 / 2 ^ 150 * 0 + L ≤ |R|) (hL0 : 1 / 2 ^ 148 ≤ L)
    (h : |v - R| ≤ 1 / 2 ^ 39 * |R| + 1 / 2 ^ 189) : |v - R| ≤ 1 / 2 ^ 38 * |R| := by
  have : (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 39 * |R| := by linarith only [hL, hL0]
  linarith only [h, this]

/-- The quotient of the two kernels in the mode `m`. -/
private theorem tan_quot (m : Mode) {s c : Binary64} (fs' : Fin64 s) (fc' : Fin64 c) {S C : ℝ}
    (hCne : C ≠ 0) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) (hS148 : 1 / 2 ^ 148 ≤ |S|)
    (hC24 : 1 / 2 ^ 24 ≤ |C|) (hs : |val s - S| ≤ 1 / 2 ^ 38 * |S|)
    (hc : |val c - C| ≤ 1 / 2 ^ 38 * |C|) :
    Fin64 (pfDiv64M m s c) ∧ |val (pfDiv64M m s c) - S / C| ≤ 1 / 2 ^ 34 * |S / C| := by
  have hcl : |C| / 2 ≤ |val c| := by
    have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this; linarith only [hC24, hc, this]
  have hcu : |val c| ≤ 2 := by have := abs_le_of_sub hc; linarith only [hC1, this]
  have hsl : |S| / 2 ≤ |val s| := by
    have := abs_sub_abs_le_abs_sub S (val s); rw [abs_sub_comm] at this; linarith only [hS148, hs, this]
  have hsu : |val s| ≤ 2 := by have := abs_le_of_sub hs; linarith only [hS1, this]
  have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by linarith only [hC24]) hcl)
  have hcpos : 0 < |val c| := abs_pos.2 hc0
  have hz0 : 1 / 2 ^ 150 ≤ |val s / val c| := by
    rw [abs_div, le_div_iff₀ hcpos]
    have : |val c| * (1 / 2 ^ 150) ≤ 2 * (1 / 2 ^ 150) :=
      mul_le_mul_of_nonneg_right hcu (by norm_num)
    linarith only [hS148, hsl, this]
  have hhi : |val s / val c| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div, div_le_iff₀ hcpos]
    have hz : (2 : ℝ) ^ 30 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ 30 = 2 ^ (30 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ (1023 : ℤ) = z at hz ⊢
    have h1 : 1 / 2 ^ 25 ≤ |val c| := by linarith only [hC24, hcl]
    have h2 : (2 : ℝ) ^ 30 * (1 / 2 ^ 25) ≤ z * |val c| :=
      mul_le_mul hz h1 (by norm_num) (by linarith only [hz])
    linarith only [hsu, h2]
  obtain ⟨fq, eq⟩ := divM_err m fs' fc' hc0 hhi
  have eq' : |val (pfDiv64M m s c) - val s / val c| ≤ 1 / 2 ^ 51 * |val s / val c| := by
    rw [u_eq] at eq
    have := η_le
    change |val (ExecFloat.Binary.div s c m) - val s / val c| ≤ _
    linarith only [hz0, eq]
  have hq := pf_quot_rel hCne hs hc eq'
  exact ⟨fq, hq⟩

set_option maxHeartbeats 2000000 in
/-- **The value before the last rounding** at `0 ≤ a < 2^24` off the zeros and poles: finite,
within half an ulp of the function, and at most `2^26`. -/
theorem pfValGM_spec (m : Mode) {K7 : Ker7} (hKR : PfKerOK K7) {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn)
    {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (F32.val a)) :
    Fin64 (pfValGM m K7 W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2)) ∧
      |val (pfValGM m K7 W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2)) - pifR fn (F32.val a)| ≤
        F32.ulp (pifR fn (F32.val a)) / 2 ∧
      |val (pfValGM m K7 W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2))| ≤ 2 ^ 26 := by
  set A := F32.val a with hA
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRedM_spec m ha h0 h24
  set t := (pfRedM m a).1
  set i := pfIdx (pfRedM m a).2
  obtain ⟨fs, es⟩ := pfKerGM_spec hKR hI hidx hft htv hT
  obtain ⟨fc, ec⟩ := pfKerGM_cos hKR hI hidx hft htv hT
  obtain ⟨fs', vs'⟩ := pfClean_spec fs
  obtain ⟨fc', vc'⟩ := pfClean_spec fc
  cases fn with
  | sin =>
    have hR := sin_pi_ne_zero (fun n h => hns ⟨n, h⟩)
    have hb := bnd_scM hR
    refine ⟨fs', by simp only [pfValGM, pifR]; rw [vs']; exact es.trans hb, ?_⟩
    simp only [pfValGM]; rw [vs']
    have := abs_le_of_sub es
    have := Real.abs_sin_le_one (Real.pi * A)
    linarith
  | cos =>
    have hR := cos_pi_ne_zero (fun n h => hns ⟨n, h⟩)
    have hb := bnd_scM hR
    refine ⟨fc', by simp only [pfValGM, pifR]; rw [vc']; exact ec.trans hb, ?_⟩
    simp only [pfValGM]; rw [vc']
    have := abs_le_of_sub ec
    have := Real.abs_cos_le_one (Real.pi * A)
    linarith
  | tan =>
    have hg := F32.onGrid_val ha
    have hn : ∀ n : ℤ, 2 * A ≠ n := fun n h => hns ⟨n, h⟩
    have hSC := sincos_pi_lower hg hn
    have hC24 := cos_pi_lower hg h0 hn
    set S := Real.sin (Real.pi * A)
    set C := Real.cos (Real.pi * A)
    have hS1 := Real.abs_sin_le_one (Real.pi * A)
    have hC1 := Real.abs_cos_le_one (Real.pi * A)
    have hS148 : 1 / 2 ^ 148 ≤ |S| := by
      have := mul_le_of_le_one_right (abs_nonneg S) hC1
      linarith only [this, hSC]
    have hCne : C ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hC24)
    set s := pfClean (kerAt K7 W t i)
    set c := pfClean (kerAt K7 W t (i + 64#32))
    have hs : |val s - S| ≤ 1 / 2 ^ 38 * |S| := by
      rw [vs']; exact rel_of_low (L := 1 / 2 ^ 148) (by linarith only [hS148]) le_rfl es
    have hc : |val c - C| ≤ 1 / 2 ^ 38 * |C| := by
      rw [vc']; exact rel_of_low (L := 1 / 2 ^ 24) (by linarith only [hC24]) (by norm_num) ec
    -- the quotient
    obtain ⟨fq, hq⟩ := tan_quot m fs' fc' hCne hS1 hC1 hS148 hC24 hs hc
    have hT : pifR .tan A = S / C := Real.tan_eq_sin_div_cos _
    have hTb : |S / C| ≤ 2 ^ 24 := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hCne)]
      have := mul_le_mul_of_nonneg_left hC24 (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
      linarith only [this, hS1]
    refine ⟨fq, ?_, ?_⟩
    · simp only [pfValGM]; rw [hT]
      refine hq.trans ?_
      have u := F32.half_ulp_rel (S / C)
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at u
      have := abs_nonneg (S / C)
      linarith only [u, this]
    · simp only [pfValGM]
      have := abs_le_of_sub hq
      have := abs_nonneg (S / C)
      linarith

end Mathri.Pi
