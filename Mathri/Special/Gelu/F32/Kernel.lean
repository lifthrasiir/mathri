/-
The core of `geluf` in any rounding mode (`Mathri.Special.Gelu.geluC` on the words of
`Mathri.Special.Gelu.F32.Data`): within `5·2^-51·Φ(x)` of `Φ(x)` for `2^-26 ≤ |x|`, `-14.375 < x < 6`
(`geluC_err`), and the real facts about `Φ` that place `gelu x = x·Φ(x)` outside it (`geluS_real`).

With `a = |x|`, `Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2`. The errors of `K ≈ Φ(-a)`, relative, in units of
`2^-54`: `e^X` 5 (`Mathri.Exp.expE_spec`), the polynomial 17 (`poly_spec`), the
argument `t = a·(1/√2)` 6, which `erfcx` passes on without a factor (`Mathri.Special.Gelu.erfcx_rel`), and
two products 4 each. For `x > 0`, `1 - K` with `K ≤ 1/2 ≤ Φ(x)` adds one rounding.
-/
module

public import Mathri.Special.Silu.F32.GateSpec
import Mathri.Special.Silu.F32.Kernel
import Mathri.F64.ModeDD
public import Mathri.Special.Gelu.F32.Fn
public import Mathri.Special.Gelu.F32.Data
public import Mathri.Special.Gelu.Spec
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.Gelu.F32.Cert
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.F64.Ops
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.Erf.F32.Range
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Gelu

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Special.Silu (ActReal Bounds CoreErr)
open Mathri.Erf (dq erfTab)
open Mathri.Special.Gelu.F32.Data (cells words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

theorem gelu_eq (x : ℝ) : gelu x = x * ncdf x := rfl

/-! ## The real function -/

theorem sqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)

private theorem sqrt2_sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem ncdf_pos (x : ℝ) : 0 < ncdf x := by unfold ncdf; have := erfc_pos (-x / √2); linarith

theorem ncdf_lt_one (x : ℝ) : ncdf x < 1 := by
  unfold ncdf; have := erfc_lt_two (-x / √2); linarith

/-- `Φ(-x) = 1 - Φ(x)`. -/
theorem ncdf_neg (x : ℝ) : ncdf (-x) = 1 - ncdf x := by
  unfold ncdf erfc
  rw [neg_neg, neg_div, erf_neg]; ring

/-- `Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2`. -/
theorem ncdf_neg_eq (a : ℝ) :
    ncdf (-a) = Real.exp (-(a * a / 2)) * erfcx (a / √2) / 2 := by
  unfold ncdf
  rw [neg_neg, Mathri.Real.erfc_eq_exp_mul_erfcx]
  congr 3
  rw [div_pow, Real.sq_sqrt (by norm_num)]; ring

private theorem near_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2 ^ 26) :
    1 / 2 < ncdf x ∧ ncdf x < 1 / 2 + 1 / 2 ^ 27 := by
  have hs := sqrt2_pos
  have ht : 0 < x / √2 := div_pos h0 hs
  have e : ncdf x = 1 / 2 + erf (x / √2) / 2 := by
    unfold ncdf erfc; rw [neg_div, erf_neg]; ring
  have h2 := erf_pos ht
  have h3 := abs_erf_sub_erf_le (x / √2) 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_pos ht, abs_of_pos h2] at h3
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have hs2 : (14 / 10 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : 2 / √Real.pi ≤ 2 / (177 / 100) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have ht2 : x / √2 ≤ x / (14 / 10) := div_le_div_of_nonneg_left h0.le (by norm_num) hs2.le
  have h4 := mul_le_mul hk ht2 ht.le (by norm_num)
  rw [e]
  constructor <;> linarith only [h2, h3, h4, h1]

/-- `Φ(-a) ≤ e^(-a²/2)/(2a)` for `a > 0` (in fact with `√(2π)` for `2`). -/
theorem tail_le {a : ℝ} (ha : 0 < a) : a * ncdf (-a) ≤ Real.exp (-(a * a / 2)) / 2 := by
  have hs := sqrt2_pos
  have h := mul_erfcx_le (div_pos ha hs).le
  rw [ncdf_neg_eq]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h17 : (17 / 10 : ℝ) ≤ √Real.pi := by
    rw [Real.le_sqrt' (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have hs15 : √2 ≤ (15 / 10 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : 1 / √Real.pi ≤ 1 / (17 / 10) := one_div_le_one_div_of_le (by norm_num) h17
  have h2 : a * erfcx (a / √2) ≤ 1 := by
    have e : a * erfcx (a / √2) = √2 * (a / √2 * erfcx (a / √2)) := by field_simp
    rw [e]
    have := mul_le_mul hs15 (h.trans h1)
      (mul_nonneg (div_pos ha hs).le (erfcx_pos _).le) (by norm_num)
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(a * a / 2))).le
  linarith only [h3]

theorem exp_nat_ge (n : ℕ) : (2.718 : ℝ) ^ n ≤ Real.exp n := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; simp
  rw [e]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) n

theorem geluS_real : ActReal ncdf 6 (115 / 8) where
  pos := ncdf_pos
  lt_one := ncdf_lt_one
  nearP _ h0 h1 := near_pos h0 h1
  nearN x h0 h1 := by
    obtain ⟨a, b⟩ := near_pos (x := -x) (by linarith only [h0]) (by linarith only [h1])
    rw [ncdf_neg] at a b
    constructor <;> linarith only [a, b]
  big x hx := by
    have hx0 : 0 < x := by linarith only [hx]
    have h1 := ncdf_neg x
    have h2 := tail_le hx0
    have h3 : 6 * ncdf (-x) ≤ x * ncdf (-x) :=
      mul_le_mul_of_nonneg_right hx (ncdf_pos _).le
    have h4 : Real.exp (-(x * x / 2)) ≤ Real.exp (-((18 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul hx hx (by norm_num) hx0.le
      push_cast; linarith only [this]
    have h5 : Real.exp (-((18 : ℕ) : ℝ)) ≤ 1 / 2 ^ 25 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_nat_ge 18))
    linarith only [h1, h2, h3, h4, h5]
  small x hx := by
    have hx0 : 0 < -x := by linarith only [hx]
    have h2 := tail_le hx0
    rw [neg_neg] at h2
    -- `a²/2 ≥ 103.32 = 103 + 0.32`, and `e^-0.32 ≤ 1/1.04^8`
    have h4 : Real.exp (-(-x * -x / 2)) ≤ Real.exp (-((103 : ℕ) : ℝ)) * Real.exp (-(32 / 100)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul (by linarith only [hx] : 115 / 8 ≤ -x) (by linarith only [hx] : 115 / 8 ≤ -x)
        (by norm_num) hx0.le
      push_cast; linarith only [this]
    have h5 : Real.exp (-((103 : ℕ) : ℝ)) ≤ 1 / 2.718 ^ 103 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (exp_nat_ge 103)
    have h6 : Real.exp (-(32 / 100)) ≤ 1 / (104 / 100) ^ 8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have e : Real.exp (32 / 100) = Real.exp (4 / 100) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      refine pow_le_pow_left₀ (by norm_num) ?_ 8
      have := Real.add_one_le_exp (4 / 100 : ℝ); linarith only [this]
    have h7 := mul_le_mul h5 h6 (Real.exp_pos _).le (by positivity)
    have h8 : (1 : ℝ) / 2.718 ^ 103 * (1 / (104 / 100) ^ 8) < 2 * (1 / 2 ^ 150) := by norm_num
    linarith only [h2, h4, h7, h8]

theorem gelu_bounds : Bounds 6 (115 / 8) wB wE where
  hB := by unfold F32.wordAbs32 wB; norm_num
  hE := by unfold F32.wordAbs32 wE; norm_num
  loB := by decide
  hiB := by decide
  loE := by decide
  hiE := by decide
  leB := by norm_num
  leE := by norm_num

/-! ## The argument and its cell -/

theorem consts : (Fin64 (f64w wOne) ∧ val (f64w wOne) = 1) ∧
    (Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2) ∧
    (Fin64 (f64w wSix) ∧ val (f64w wSix) = 16) ∧
    (Fin64 (f64w wRS2) ∧ val (f64w wRS2) = 6369051672525773 / 2 ^ 53) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wSix) (q := 16) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wRS2) (q := 6369051672525773 / 2 ^ 53) (by decide +kernel)
  exact ⟨⟨f1, by unfold f64w; rw [v1]; norm_num⟩, ⟨f2, by unfold f64w; rw [v2]; norm_num⟩,
    ⟨f3, by unfold f64w; rw [v3]; norm_num⟩, ⟨f4, by unfold f64w; rw [v4]; push_cast; ring⟩⟩

/-- The rounded `1/√2` is within `2^-53·(1/√2)`. -/
theorem rs2_real : |(6369051672525773 / 2 ^ 53 : ℝ) - 1 / √2| ≤ 1 / 2 ^ 53 * (1 / √2) := by
  have hs := sqrt2_pos
  have e : 1 / √2 = √2 / 2 := by rw [div_eq_div_iff hs.ne' (by norm_num), one_mul, sqrt2_sq]
  have l : (2 * 6369051672525772 / 2 ^ 53 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  have r : √2 ≤ (2 * 6369051672525773 / 2 ^ 53 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have l2 : (2 * (6369051672525773 - 1 / 2) / 2 ^ 53 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  rw [e, abs_le]
  constructor <;> linarith only [l, r, l2]

/-- `t = a·(1/√2)` with one rounding, within `6·2^-54` relative. -/
theorem arg_real {a t : ℝ} (ha : 1 / 2 ^ 60 ≤ a)
    (ht : |t - a * (6369051672525773 / 2 ^ 53)| ≤
      2 * u * |a * (6369051672525773 / 2 ^ 53)| + 2 * η) :
    |t - a / √2| ≤ 13 / 2 ^ 55 * (a / √2) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 90 * (1 / 2 ^ 60) := by norm_num [η]
  rw [hu] at ht
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hs2 : √2 ≤ (2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr := mul_le_mul_of_nonneg_left rs2_real ha0.le
  set c := (6369051672525773 / 2 ^ 53 : ℝ) with hc
  have e : a * |c - 1 / √2| = |a * c - a / √2| := by
    rw [← abs_of_pos ha0, ← abs_mul, abs_of_pos ha0]; congr 1; ring
  have e2 : a * (1 / 2 ^ 53 * (1 / √2)) = 1 / 2 ^ 53 * (a / √2) := by ring
  rw [e, e2] at hr
  have hQ : a / 2 ≤ a / √2 := div_le_div_of_nonneg_left ha0.le sqrt2_pos hs2
  have h1 := abs_add_le (a * c - a / √2) (a / √2)
  rw [sub_add_cancel, abs_of_nonneg (a := a / √2) (by linarith only [hQ, ha0])] at h1
  have h2 := abs_add_le (t - a * c) (a * c - a / √2)
  rw [sub_add_sub_cancel] at h2
  linarith only [ht, hη, hr, hQ, h1, h2, ha]

/-- The cell of a binary64 `v` in `[16, 32)`: `i/16 ≤ v - 16 < (i + 1)/16`. -/
private theorem cell_word {v : Binary64} (hv : Fin64 v) (h1 : 16 ≤ val v) (h2 : val v < 32) :
    ∃ i : ℕ, i < 256 ∧ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 44).setWidth 32) &&&
      0xff#32 = BitVec.ofNat 32 i ∧ (i : ℝ) / 16 ≤ val v - 16 ∧ val v - 16 < (i + 1) / 16 := by
  set w := ExecFloat.Binary.toNatBits v with hwd
  have hw : w < 2 ^ 64 := toNatBits_lt64 v
  have hsg : w < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign v hv).2.1 (not_lt.1 h); linarith only [this, h1]
  have he0 : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro h0
    have hvs := val_of_word_sub v h0
    rw [← hwd, ite_eq_right (by omega)] at hvs
    have hf : ((w % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by
      exact_mod_cast (Nat.mod_lt w (by norm_num : 0 < 2 ^ 52)).le
    have h3 : ((w % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    have h4 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) ≤ 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [hvs, h1, h3, h4]
  have hvw := val_of_word v hv he0
  rw [← hwd, ite_eq_right (by omega), one_mul] at hvw
  set M := 2 ^ 52 + w % 2 ^ 52 with hM
  set E := w / 2 ^ 52 % 2048 with hE
  have hM1 : (2 : ℝ) ^ 52 ≤ M := by
    have : 2 ^ 52 ≤ M := Nat.le_add_right _ _
    exact_mod_cast this
  have hM2 : (M : ℝ) < 2 ^ 53 := by
    have : M < 2 ^ 53 := by omega
    exact_mod_cast this
  -- the exponent
  have hE1027 : E = 1027 := by
    rcases lt_trichotomy E 1027 with h | h | h
    · exfalso
      have h3 : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-49 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 := mul_lt_mul_of_pos_right hM2 (zpow_pos (by norm_num : (0 : ℝ) < 2) ((E : ℤ) - 1075))
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
      have h6 : (2 : ℝ) ^ 53 * 2 ^ (-49 : ℤ) = 16 := by norm_num
      linarith only [hvw, h1, h4, h5, h6]
    · exact h
    · exfalso
      have h3 : (2 : ℝ) ^ (-47 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 := mul_le_mul hM1 h3 (by positivity) (by positivity)
      have h6 : (2 : ℝ) ^ 52 * 2 ^ (-47 : ℤ) = 32 := by norm_num
      linarith only [hvw, h2, h4, h6]
  rw [hE1027] at hvw
  have hv' : val v = (2 ^ 52 + ((w % 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 48 := by
    rw [hvw, hM, show (((1027 : ℕ) : ℤ) - 1075) = -48 by norm_num]; push_cast; norm_num; ring
  refine ⟨w % 2 ^ 52 / 2 ^ 44, by omega, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow,
      show 255 % 2 ^ 32 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    omega
  · have := Nat.div_mul_le_self (w % 2 ^ 52) (2 ^ 44)
    have h' : ((w % 2 ^ 52 / 2 ^ 44 : ℕ) : ℝ) * 2 ^ 44 ≤ ((w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hv']; linarith only [h']
  · have := Nat.lt_div_mul_add (a := w % 2 ^ 52) (b := 2 ^ 44) (by norm_num)
    have h' : ((w % 2 ^ 52 : ℕ) : ℝ) < ((w % 2 ^ 52 / 2 ^ 44 : ℕ) : ℝ) * 2 ^ 44 + 2 ^ 44 := by
      exact_mod_cast this
    rw [hv']; linarith only [h']

/-- The cell `i < 163`: its words in the tables, its center and its check. -/
private theorem cell_at {i : ℕ} (hi : i < 163) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 i)) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).ws ∧
      erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c ∧
      dq (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c = (2 * i + 1) / 32 ∧
      cellOK (cells.getD i ⟨0, [], 0, 0, 0, 0⟩) = true := by
  have hm : i ∈ List.range 163 := List.mem_range.2 hi
  have t := List.all_eq_true.1 F32.Cert.tables i hm
  have l := List.all_eq_true.1 F32.Cert.layout i hm
  have o := List.all_eq_true.1 F32.Cert.cells_ok i hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t l
  exact ⟨t.1, t.2, l, o⟩

theorem le_big {r : ℝ} (h : |r| ≤ 1024) : |r| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  have : (2 : ℝ) ^ (10 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine le_trans ?_ this; norm_num

/-- **The polynomial**: for `0 < t < 163/16 - 2^-20`, within `17·2^-54·erfcx t` of `erfcx t ≥ 1/65`. -/
theorem poly_spec (m : Mode) {t : Binary64} (ht : Fin64 t) (h0 : 0 < val t)
    (h1 : val t < 163 / 16 - 1 / 2 ^ 20) :
    Fin64 (geluP m words t (cellIdx m t)) ∧
      |val (geluP m words t (cellIdx m t)) - erfcx (val t)| ≤ 17 / 2 ^ 54 * erfcx (val t) ∧
      1 / 65 ≤ erfcx (val t) := by
  obtain ⟨-, -, ⟨sf, sv⟩, -⟩ := consts
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  have hr : |val t + val (f64w wSix)| ≤ 2 ^ (1023 : ℤ) :=
    le_big (by rw [sv, abs_of_pos (by linarith only [h0])]; linarith only [h1])
  obtain ⟨vf, ve⟩ := addM_err (m := m) ht sf hr
  obtain ⟨-, vv⟩ := addM_spec (m := m) ht sf hr
  rw [sv] at ve vv
  rw [hu, abs_of_pos (by linarith only [h0] : (0 : ℝ) < val t + 16)] at ve
  obtain ⟨e1, e2⟩ := abs_le.1 ve
  -- `v ≥ 16` by monotonicity
  have hv16 : 16 ≤ val (ExecFloat.Binary.add t (f64w wSix) m) := by
    rw [vv]
    have g : OnGrid (16 : ℝ) := by rw [← sv]; exact onGrid_val sf
    have := Model.roundAt_mono fmt (by linarith only [h0] : (16 : ℝ) ≤ val t + 16) m
    rwa [roundAtM_of_onGrid m g] at this
  obtain ⟨i, -, hi, i1, i2⟩ := cell_word vf hv16 (by linarith only [e2, h1, hη])
  have hi163 : i < 163 := by
    have : (i : ℝ) < 163 := by linarith only [i1, e2, h1, hη]
    exact_mod_cast this
  have hidx : cellIdx m t = BitVec.ofNat 32 i := hi
  obtain ⟨hws, hcw, hcq, hok⟩ := cell_at hi163
  unfold geluP
  rw [hidx, hws, hcw]
  set e := cells.getD i ⟨0, [], 0, 0, 0, 0⟩ with hed
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq (cellOK_center hok))
  have hcv : val (f64w e.c) = (2 * i + 1) / 32 := by
    unfold f64w; rw [cv, hcq]; push_cast; ring
  have hh : |val t - (2 * i + 1) / 32| ≤ 1 / 32 + 1 / 2 ^ 21 := by
    rw [abs_le]; constructor <;> linarith only [i1, i2, e1, e2, h1, hη]
  obtain ⟨hf, he⟩ := subM_err (m := m) ht cf (le_big (by
    rw [hcv]; exact hh.trans (by norm_num)))
  rw [hcv, hu] at he
  have hgr : ((gR : ℚ) : ℝ) = 1 / 32 + 1 / 2 ^ 20 := by unfold gR; push_cast; ring
  have hc0 : (0 : ℝ) ≤ (2 * i + 1) / 32 := by positivity
  set h := ExecFloat.Binary.sub t (f64w e.c) m with hhd
  -- the argument that the polynomial sees
  obtain ⟨hs0, hst⟩ : 0 ≤ (2 * i + 1) / 32 + val h ∧
      2 * |(2 * i + 1) / 32 + val h - val t| ≤ 1 / 2 ^ 55 * erfcx (val t) := by
    by_cases hsm : 1 / 32 ≤ val t
    · -- exact
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ht) (-5) (by
        rw [abs_of_pos h0]; refine le_trans ?_ hsm; norm_num)
      have hn' : val t = n * 2 ^ (-57 : ℤ) := by rw [hn]; norm_num
      have hk : val t - (2 * i + 1) / 32 =
          ((n - (2 * i + 1) * 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-57 : ℤ) := by
        rw [hn']; push_cast; norm_num; ring
      have hkb : |n - (2 * (i : ℤ) + 1) * 2 ^ 52| < 2 ^ 53 := by
        have a1 : |((n - (2 * i + 1) * 2 ^ 52 : ℤ) : ℝ)| * 2 ^ (-57 : ℤ) ≤ 1 / 32 + 1 / 2 ^ 21 := by
          rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-57 : ℤ)), ← abs_mul, ← hk]
          exact hh
        have a2 : (2 : ℝ) ^ (-57 : ℤ) = 1 / 2 ^ 57 := by norm_num
        rw [a2] at a1
        have a3 : ((|n - (2 * (i : ℤ) + 1) * 2 ^ 52| : ℤ) : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
          rw [Int.cast_abs]; push_cast at a1 ⊢; linarith only [a1]
        exact_mod_cast a3
      obtain ⟨-, hv⟩ := subM_exact (m := m) ht cf (by
        rw [hcv]; exact le_big (hh.trans (by norm_num))) (by
        rw [hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
      have hv' : val h = val t - (2 * i + 1) / 32 := by rw [hhd, hv, hcv]
      rw [hv', add_sub_cancel]
      refine ⟨h0.le, ?_⟩
      rw [sub_self, abs_zero, mul_zero]
      exact mul_nonneg (by positivity) (erfcx_pos _).le
    · -- `t < 1/32`: the center is `1/32`, and `erfcx t ≥ 15/16`
      push Not at hsm
      have hi0 : i = 0 := by
        have : (i : ℝ) < 1 := by linarith only [i1, e2, hsm, hη]
        have : i < 1 := by exact_mod_cast this
        omega
      subst hi0
      obtain ⟨-, hvv⟩ := subM_spec (m := m) ht cf (by
        rw [hcv]; exact le_big (hh.trans (by norm_num)))
      have hge : -(1 / 32) ≤ val h := by
        have g : OnGrid (-(1 / 32) : ℝ) := by
          have := onGrid_neg (onGrid_pow 5 (by norm_num)); norm_num at this ⊢; exact this
        have := Model.roundAt_mono fmt
          (by rw [hcv]; push_cast; linarith only [h0] :
            -(1 / 32 : ℝ) ≤ val t - val (f64w e.c)) m
        rw [roundAtM_of_onGrid m g] at this
        rw [hhd, hvv]; exact this
      have hd : |(2 * ((0 : ℕ) : ℝ) + 1) / 32 + val h - val t| ≤ 1 / 2 ^ 57 + 1 / 2 ^ 69 := by
        rw [show (2 * ((0 : ℕ) : ℝ) + 1) / 32 + val h - val t =
          val h - (val t - (2 * ((0 : ℕ) : ℝ) + 1) / 32) by ring]
        have hb : |val t - (2 * ((0 : ℕ) : ℝ) + 1) / 32| ≤ 1 / 32 := by
          push_cast; rw [abs_le]; constructor <;> linarith only [h0, hsm]
        linarith only [he, hb, hη]
      refine ⟨by push_cast; linarith only [hge], ?_⟩
      have hl := erfcx_lip h0.le (le_refl (0 : ℝ))
      rw [erfcx_zero, sub_zero, abs_of_pos h0] at hl
      have := (abs_le.1 hl).1
      linarith only [hd, this, hsm]
  obtain ⟨rf, re, r64⟩ := cellOK_spec hok m hf (by
    rw [hgr]
    have := abs_sub_abs_le_abs_sub (val h) (val t - (2 * i + 1) / 32)
    linarith only [this, he, hh, hη])
  have hca : (dq e.c : ℝ) = (2 * i + 1) / 32 := by rw [hcq]; push_cast; ring
  rw [hca] at re r64
  have hl := (erfcx_lip hs0 h0.le).trans hst
  have hE := erfcx_pos (val t)
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  refine ⟨rf, ?_, by linarith only [r64, l2, hE]⟩
  have := abs_sub_le (val (Mathri.Exp10m1.hornerM m h e.ws)) (erfcx ((2 * i + 1) / 32 + val h))
    (erfcx (val t))
  linarith only [this, re, hl, l2, hE]

/-! ## The core -/

/-- The errors of `K = (E·P)/2` against `V·X/2`, on reals: `E ≈ V`, `P ≈ X' ≈ X`. -/
private theorem k_real {E V P X X' q K : ℝ} (hV : 1 / 2 ^ 200 ≤ V) (hX : 1 / 100 ≤ X)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - X'| ≤ 17 / 2 ^ 54 * X')
    (hX' : |X' - X| ≤ 7 / 2 ^ 54 * X)
    (hq : |q - E * P| ≤ 2 * u * |E * P| + 2 * η) (hK : K = q * (1 / 2)) :
    |K - V * X / 2| ≤ 35 / 2 ^ 54 * (V * X / 2) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hq
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hVX : 0 < V * X := mul_pos hV0 hX0
  have hη : 2 * η ≤ 1 / 2 ^ 70 * (V * X) := by
    have h1 : (1 : ℝ) / 2 ^ 200 * (1 / 100) ≤ V * X := mul_le_mul hV hX (by norm_num) hV0.le
    have h2 : 2 * η ≤ 1 / 2 ^ 70 * (1 / 2 ^ 200 * (1 / 100)) := by norm_num [η]
    linarith only [h1, h2]
  obtain ⟨x1, x2⟩ := abs_le.1 hX'
  have hPX : |P - X| ≤ 25 / 2 ^ 54 * X := by
    have := abs_sub_le P X' X
    linarith only [this, hP, hX', x2, hX0]
  have hPa : |P| ≤ (1 + 25 / 2 ^ 54) * X := by
    have := abs_sub_abs_le_abs_sub P X
    rw [abs_of_pos hX0] at this; linarith only [this, hPX]
  have h1 : |(E - V) * P| ≤ 5 / 2 ^ 54 * V * ((1 + 25 / 2 ^ 54) * X) := by
    rw [abs_mul]; exact mul_le_mul hE hPa (abs_nonneg _) (by positivity)
  have h2 : |V * (P - X)| ≤ V * (25 / 2 ^ 54 * X) := by
    rw [abs_mul, abs_of_pos hV0]; exact mul_le_mul_of_nonneg_left hPX hV0.le
  have h3 := abs_add_le ((E - V) * P) (V * (P - X))
  rw [show (E - V) * P + V * (P - X) = E * P - V * X by ring] at h3
  have h4 := abs_add_le (E * P - V * X) (V * X)
  rw [sub_add_cancel, abs_of_pos hVX] at h4
  have h5 := abs_add_le (q - E * P) (E * P - V * X)
  rw [sub_add_sub_cancel] at h5
  have e : K - V * X / 2 = (q - V * X) * (1 / 2) := by rw [hK]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e1 : 5 / 2 ^ 54 * V * ((1 + 25 / 2 ^ 54) * X) = 5 / 2 ^ 54 * (1 + 25 / 2 ^ 54) * (V * X) := by
    ring
  have e2 : V * (25 / 2 ^ 54 * X) = 25 / 2 ^ 54 * (V * X) := by ring
  rw [e1] at h1; rw [e2] at h2
  linarith only [h1, h2, h3, h4, h5, hq, hη, hVX]

private theorem exp_low {a : ℝ} (h : a ≤ 104) : (1 : ℝ) / 2 ^ 200 ≤ Real.exp (-a) := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 104 = Real.exp 1 ^ 104 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 104 ≤ (3 : ℝ) ^ 104 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 104
  have h3 : Real.exp (-104) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith only [h])
  refine le_trans ?_ h3
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  rw [e]
  exact h2.trans (by norm_num)

/-- `(a/2)·a` is exact in binary64 for a binary32 `a ≥ 2^-26`. -/
private theorem half_grid {x : Binary32} (hx : F32.Fin32 x) :
    OnGrid (|F32.val x| * (1 / 2)) ∧ OnGrid (|F32.val x| * (1 / 2) * |F32.val x|) := by
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  have ha : |F32.val x| = ((|n| : ℤ) : ℝ) * 2 ^ e := by
    rw [hv, abs_mul, Int.cast_abs, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have h2 : (2 : ℝ) ^ (e - 1) = 2 ^ e * (1 / 2) := by rw [zpow_sub_one₀ (by norm_num)]; ring
  have hn0 : 0 ≤ |n| := abs_nonneg n
  constructor
  · have := onGrid_of_int |n| (e - 1) (by rw [abs_abs]; omega) (by omega)
    rw [h2] at this
    rw [ha]; convert this using 1; ring
  · have hb : |(|n| * |n|)| < 2 ^ 53 := by
      rw [abs_mul, abs_abs]
      have : |n| * |n| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hn, hn0]
      omega
    have := onGrid_of_int (|n| * |n|) (e + (e - 1)) hb (by omega)
    rw [zpow_add₀ (by norm_num), h2] at this
    rw [ha]; convert this using 1; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **`K`**: within `35·2^-54·Φ(-a)` of `Φ(-a)`, for the binary64 `a = |x|`, `2^-26 ≤ a < 14.375`. -/
private theorem geluK_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {A : Binary64}
    (zf : Fin64 A) (zv : val A = |F32.val x|) (h0 : 1 / 2 ^ 26 ≤ |F32.val x|)
    (h1 : |F32.val x| < 115 / 8) :
    Fin64 (geluK T512 words m A) ∧
      |val (geluK T512 words m A) - ncdf (-|F32.val x|)| ≤ 35 / 2 ^ 54 * ncdf (-|F32.val x|) ∧
      1 / 2 ^ 250 ≤ ncdf (-|F32.val x|) := by
  obtain ⟨-, ⟨hf, hv⟩, -, ⟨rf, rv⟩⟩ := consts
  obtain ⟨g1, g2⟩ := half_grid hx
  set a := |F32.val x| with had
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) h0
  -- X
  obtain ⟨q1f, q1v⟩ := mulM_exact (m := m) zf hf
    (le_big (by rw [zv, hv, abs_of_pos (by positivity)]; linarith only [h1]))
    (by rw [zv, hv]; exact g1)
  rw [zv, hv] at q1v
  have haa : a * (1 / 2) * a < 104 := by
    have := mul_lt_mul'' h1 h1 ha0.le ha0.le; linarith only [this]
  have haa0 : 0 ≤ a * (1 / 2) * a := by positivity
  obtain ⟨q2f, q2v⟩ := mulM_exact (m := m) q1f zf
    (le_big (by rw [q1v, zv, abs_of_nonneg haa0]; linarith only [haa]))
    (by rw [q1v, zv]; exact g2)
  rw [q1v, zv] at q2v
  have nf := neg_fin q2f
  have nv := val_neg q2f
  rw [q2v] at nv
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m nf (by
    rw [nv, abs_neg, abs_of_nonneg haa0]; linarith only [haa])
  rw [nv] at Ee
  have hVl := exp_low haa.le
  set V := Real.exp (-(a * (1 / 2) * a)) with hV
  have hV1 : V ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [haa0])
  -- t
  have hc1 : |a * (6369051672525773 / 2 ^ 53)| ≤ 1024 := by
    rw [abs_of_pos (by positivity)]; linarith only [h1, ha0]
  obtain ⟨tf, te⟩ := mulM_err (m := m) zf rf (le_big (by rw [zv, rv]; exact hc1))
  rw [zv, rv] at te
  have ht := arg_real (le_trans (by norm_num) h0) te
  have hs := sqrt2_pos
  have hT0 : 0 < a / √2 := div_pos ha0 hs
  have hs14 : (1414 / 1000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hT1 : a / √2 ≤ a / (1414 / 1000) := div_le_div_of_nonneg_left ha0.le (by norm_num) hs14.le
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨Pf, Pe, P64⟩ := poly_spec m tf (by linarith only [t1, hT0])
    (by linarith only [t2, hT1, h1])
  have hrel := erfcx_rel hT0 (by norm_num) (by norm_num) ht
  set X := erfcx (a / √2) with hX
  have hX0 : 0 < X := erfcx_pos _
  have hX1 : X ≤ 1 := erfcx_le_one hT0.le
  have hrel' := hrel.trans
    (mul_le_mul_of_nonneg_right (by norm_num :
      (13 / 2 ^ 55 * (1 + 2 * (13 / 2 ^ 55)) : ℝ) ≤ 7 / 2 ^ 54) hX0.le)
  obtain ⟨r1, r2⟩ := abs_le.1 hrel'
  have hXl : 1 / 100 ≤ X := by linarith only [r2, P64, hX0, hX1]
  -- the product
  set t := ExecFloat.Binary.mul A (f64w wRS2) m with htd
  set P := geluP m words t (cellIdx m t) with hP
  set E := Exp.expE T512 m (-(ExecFloat.Binary.mul (ExecFloat.Binary.mul A (f64w wHalf) m) A m))
    with hE
  have hEa : |val E| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val E) V
    rw [abs_of_pos (Real.exp_pos _)] at this
    linarith only [this, Ee, hV1, hVl]
  have hPa : |val P| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val P) (erfcx (val t))
    rw [abs_of_pos (erfcx_pos _)] at this
    linarith only [this, Pe, r2, hX1, hX0]
  have hEP : |val E * val P| ≤ 4 := by
    rw [abs_mul]
    have := mul_le_mul hEa hPa (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨qf, qe⟩ := mulM_err (m := m) Ef Pf (le_big (hEP.trans (by norm_num)))
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 90 := by norm_num [η]
  -- the half, exactly: the product is at least `2^-300`
  set q := ExecFloat.Binary.mul E P m with hq
  have hVX : V * X / 2 = ncdf (-a) := by
    rw [ncdf_neg_eq, hV, hX]; congr 3; ring_nf
  have hqh : OnGrid (val q * (1 / 2)) := by
    have hq2 := k_real hVl hXl Ee Pe hrel' qe rfl
    have hVXl : 1 / 2 ^ 200 * (1 / 100) ≤ V * X := mul_le_mul hVl hXl (by norm_num) (by positivity)
    have hlow : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val q| := by
      have h3 := (abs_le.1 hq2).1
      have h4 : (1 : ℝ) / 2 ^ 250 ≤ val q := by
        have : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 200 * (1 / 100) * (1 / 2) := by norm_num
        linarith only [h3, hVXl, this]
      refine le_trans ?_ (h4.trans (le_abs_self _))
      rw [show (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := onGrid_half (onGrid_val qf) hlow
    convert this using 1; ring
  obtain ⟨kf, kv⟩ := mulM_exact (m := m) qf hf (le_big (by
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_sub_abs_le_abs_sub (val q) (val E * val P)
      rw [hu] at qe
      linarith only [this, qe, hEP, hη])) (by rw [hv]; exact hqh)
  rw [hv] at kv
  have hr := k_real hVl hXl Ee Pe hrel' qe kv
  have hdef : geluK T512 words m A = ExecFloat.Binary.mul q (f64w wHalf) m := rfl
  rw [hdef, ← hVX]
  refine ⟨kf, hr, ?_⟩
  have h3 : 1 / 2 ^ 200 * (1 / 100) ≤ V * X := mul_le_mul hVl hXl (by norm_num) (by positivity)
  have h4 : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 200 * (1 / 100) / 2 := by norm_num
  linarith only [h3, h4]

/-- `1 - K`, on reals, for `K ≈ k ≤ 1/2`. -/
private theorem one_sub_real {K k y : ℝ} (hk : k ≤ 1 / 2)
    (hK : |K - k| ≤ 35 / 2 ^ 54 * k) (hy : |y - (1 - K)| ≤ 2 * u * |1 - K| + 2 * η) :
    |y - (1 - k)| ≤ 5 / 2 ^ 51 * (1 - k) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu] at hy
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  rw [abs_of_pos (by linarith only [k2, hk] : 0 < 1 - K)] at hy
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [abs_le]
  constructor <;> linarith only [y1, y2, k1, k2, hk, hη]

/-- **The core**, for `-14.375 < x < 6`. -/
theorem geluC_err : CoreErr ncdf 6 (115 / 8) (geluC T512 words) := by
  intro m x hx hlo hE hB p hp
  obtain ⟨zf, zv⟩ := Mathri.Special.Silu.ext_abs m hx
  have ha0 : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨kf, ke, kl⟩ := geluK_spec m hx zf zv hlo (abs_lt.2 ⟨hE, by linarith only [hB]⟩)
  unfold geluC
  dsimp only
  set K := geluK T512 words m (extM m (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat))
  set k := ncdf (-|F32.val x|) with hk
  have hk0 : 0 < k := ncdf_pos _
  have hpow : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 250 := by norm_num
  by_cases hps : p = true
  · have hxp := hp.1 hps
    rw [ite_eq_left hps]
    -- `Φ(-a) ≤ 1/2`
    have hk2 : k ≤ 1 / 2 := by
      have : k = 1 / 2 - erf (|F32.val x| / √2) / 2 := by
        rw [hk]; unfold ncdf erfc; rw [neg_neg]; ring
      have h2 := erf_pos (div_pos ha0 sqrt2_pos)
      linarith only [this, h2]
    have hS : ncdf (F32.val x) = 1 - k := by
      have := ncdf_neg (F32.val x)
      rw [hk, abs_of_pos hxp, this]; ring
    obtain ⟨⟨onf, onv⟩, -⟩ := consts
    obtain ⟨yf, ye⟩ := subM_err (m := m) onf kf (le_big (by
      rw [onv]
      have := (abs_le.1 ke)
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, hk0, hk2]))
    rw [onv] at ye
    rw [hS]
    exact ⟨yf, one_sub_real hk2 ke ye, by linarith only [hk2, hpow, kl]⟩
  · have hxn : F32.val x < 0 := by
      have h1 : ¬ 0 < F32.val x := fun h => hps (hp.2 h)
      exact lt_of_le_of_ne (not_lt.1 h1) (abs_pos.1 ha0)
    rw [ite_eq_right hps]
    have hS : ncdf (F32.val x) = k := by rw [hk, abs_of_neg hxn, neg_neg]
    rw [hS]
    exact ⟨kf, ke.trans (mul_le_mul_of_nonneg_right (by norm_num) hk0.le), hpow.trans kl⟩

end Mathri.Special.Gelu
