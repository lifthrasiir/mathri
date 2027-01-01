/-
The kernel of `mathri_exp10f_cr` on the table of `2^(j/256)` (docs/exp10f.md), for
`2^-8 ≤ |x| < 0x1.2f3332p5` and in any rounding mode, but at the multiples of `2^-3·2^⌊log2 |x|⌋`, among them the
integers `1 … 10`, whose `10^x` is a binary32:

    s = fma(x, C32, 1.5·2^15);  kd = s - 1.5·2^15     in binary32: k/256 within 1/256 of x·C32
    r = fma(-kd, L64, x)                             x - (k/256)·log10 2, within 3.9·2^-52/log 10
    te = 2^(k/256) from the table;  y = te·(1 + r·q(r))      `Mathri.FastM.tail8F`

`C32` is `log2 10` in binary32, `L64` is `log10 2` in binary64. `y` is within `7·2^-52·10^x` of `10^x`
(`kF_spec`), so that the axiom `Mathri.TMD.exp10f_cell` (margin `2^-49·10^x`) decides every input it does
not list; those it lists are evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.Tab256
public import Mathri.Exp10.F32.CR.Tab
public import Mathri.Exp10.F32.CR.Spec
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Special
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path: `2^-8 ≤ |x| < 0x1.2f3332p5`, and one of the low 20 bits of the word set. -/
def range : Range := ⟨0x3b800000, 0x42179999, 0xfffff#32⟩

/-- `log2 10` in binary32, `log10 2` in binary64. -/
def wC32 : ℕ := 0x40549a78
def wL64 : ℕ := 0x3fd34413509f79ff

/-- The reduced argument, from `s`. -/
noncomputable def rF (m : Mode) (x s : Binary32) : Binary64 :=
  fma64M m (-(redKd m 8 s)) (f64w wL64) (extM m x)

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  tail8F m C10 (teF T8 44 (redFS m 8 wC32 x)) (rF m x (redFS m 8 wC32 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Kernel: k/256 = x*log2(10) rounded, by adding 1.5*2^15 in binary32.") <|
  .let_ "s" (.fma (v# 1) (.f32 wC32) (.f32 (wBig 8)))
  (.note (.rem "r = x - (k/256)*log10(2) by one FMA in binary64.") <|
    .let_ "r" (.fma64 (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 8))))) (.f64 wL64) (.ext (v# 2)))
  (.note (.rem "te = 2^(k/256) by table and exponent; the result is te*(1 + r*q(r)).") <|
    .let_ "te" (teIR T8 44 (v# 1)) (tail8IR C10)))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

theorem c32 : F32.Fin32 (f32w wC32) ∧ F32.val (f32w wC32) = 1741647 / 524288 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC32) (q := 1741647 / 524288) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

theorem l64 : Fin64 (f64w wL64) ∧
    val (f64w wL64) = 5422874305198591 / 18014398509481984 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wL64) (q := 5422874305198591 / 18014398509481984)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

theorem l10_bounds : 23 / 10 ≤ Real.log 10 ∧ Real.log 10 ≤ 2303 / 1000 := by
  obtain ⟨h1, h2⟩ := ln10_mem
  have n1 : (23 / 10 : ℝ) ≤ (ln10Lo : ℚ) := by unfold ln10Lo; push_cast; norm_num
  have n2 : ((ln10Hi : ℚ) : ℝ) ≤ 2303 / 1000 := by unfold ln10Hi; push_cast; norm_num
  exact ⟨n1.trans h1, h2.trans n2⟩

/-- `log 2 - log 10·L64`. -/
theorem l64_ln : |Real.log 2 - Real.log 10 * (5422874305198591 / 18014398509481984)| ≤
    291 / 10000 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have n1 : -(291 / 10000 / 2 ^ 52 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) -
      (ln10Hi : ℚ) * (5422874305198591 / 18014398509481984) := by
    unfold Mathri.Real.ln2Lo ln10Hi; push_cast; norm_num
  have n2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) -
      (ln10Lo : ℚ) * (5422874305198591 / 18014398509481984) ≤ 291 / 10000 / 2 ^ 52 := by
    unfold Mathri.Real.ln2Hi ln10Lo; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [h1, h2, t1, t2, n1, n2]

/-- The reduction: `log 10·r` is within `3.7·2^-52` of `x·log 10 - (k/256)·log 2`. -/
theorem red (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 379 / 10) :
    ∃ k : ℤ, |k| ≤ 32400 ∧ (ExecFloat.Binary.toNatBits (redFS m 8 wC32 x) : ℤ) = wBig 8 + k ∧
      Fin64 (rF m x (redFS m 8 wC32 x)) ∧ |val (rF m x (redFS m 8 wC32 x))| ≤ 59 / 50000 ∧
      |Real.log 10 * val (rF m x (redFS m 8 wC32 x)) -
        (F32.val x * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2)| ≤ 37 / 10 / 2 ^ 52 := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨cf, cv⟩ := c32
  obtain ⟨lf, lv⟩ := l64
  set X := F32.val x with hX
  have hz : |X * (1741647 / 524288)| ≤ 126 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 524288)]
    linarith only [hhi]
  obtain ⟨k, -, hb, hkf, hkv, hkx⟩ := redFma_spec m (b := 8) (by norm_num) hx cf
    (by rw [cv]; linarith only [hz])
  rw [e8] at hkv hkx
  rw [cv, ← hX] at hkx
  obtain ⟨xf, xv⟩ := extM_spec m hx
  rw [← hX] at xv
  set s := redFS m 8 wC32 x
  have hnf := neg_fin hkf
  have hnv : val (-(redKd m 8 s)) = -(k * (1 / 256)) := by rw [val_neg hkf, hkv]
  have hz' : |-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X| ≤ 1177 / 1000000 := by
    have e : -(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X =
        X * (1 - 1741647 / 524288 * (5422874305198591 / 18014398509481984)) +
          (X * (1741647 / 524288) - k * (1 / 256)) * (5422874305198591 / 18014398509481984) := by
      ring
    rw [e]
    have h1 : |X * (1 - 1741647 / 524288 * (5422874305198591 / 18014398509481984))| ≤
        379 / 10 * (22 / 10 ^ 9) :=
      pm hhi.le (by rw [abs_le]; constructor <;> norm_num)
    have h2 := pm hkx (show |(5422874305198591 / 18014398509481984 : ℝ)| ≤ 30103 / 100000 by
      rw [abs_le]; constructor <;> norm_num)
    refine (abs_add_le _ _).trans ?_
    have n : (379 : ℝ) / 10 * (22 / 10 ^ 9) + 1 / 256 * (30103 / 100000) ≤ 1177 / 1000000 := by
      norm_num
    linarith only [h1, h2, n]
  obtain ⟨rf, re⟩ := fmaM_err' m hnf lf xf (by
    rw [xv, lv, hnv]
    exact hz'.trans ((by norm_num : (1177 / 1000000 : ℝ) ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  rw [xv, lv, hnv, two_u] at re
  have hη := two_η
  have re' : |val (rF m x s) -
      (-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X)| ≤ 12 / 10000 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 52 * (1177 / 1000000) + 1 / 2 ^ 1000 ≤ 12 / 10000 / 2 ^ 52 := by
      norm_num
    have := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    exact re.trans (by linarith only [this, hη, n])
  have hk : |k| ≤ 32400 := by
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hkx
    have a1' : (k : ℝ) < 32400 := by linarith only [h1.2, h2.1]
    have a2' : (-32400 : ℝ) < k := by linarith only [h1.1, h2.2]
    have b1 : k < 32400 := by exact_mod_cast a1'
    have b2 : -32400 < k := by exact_mod_cast a2'
    rw [abs_le]; constructor <;> omega
  refine ⟨k, hk, hb, rf, ?_, ?_⟩
  · have := abs_le_of_sub re'
    have n : (12 : ℝ) / 10000 / 2 ^ 52 + 1177 / 1000000 ≤ 59 / 50000 := by norm_num
    linarith only [this, hz', n]
  · obtain ⟨hL0, hL1⟩ := l10_bounds
    have hkr : |(k : ℝ) * (1 / 256)| ≤ 12657 / 100 := by
      have h1 : |(k : ℝ)| ≤ 32400 := by rw [← Int.cast_abs]; exact_mod_cast hk
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256)]
      linarith only [h1]
    have e : Real.log 10 * val (rF m x s) - (X * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2) =
        Real.log 10 * (val (rF m x s) -
          (-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X)) +
        k * (1 / 256) *
          (Real.log 2 - Real.log 10 * (5422874305198591 / 18014398509481984)) := by
      push_cast; ring
    rw [e]
    have h1 := pm (show |Real.log 10| ≤ 2303 / 1000 by
      rw [abs_of_nonneg (by linarith only [hL0])]; exact hL1) re'
    have h2 := pm hkr l64_ln
    refine (abs_add_le _ _).trans ?_
    have n : (2303 : ℝ) / 1000 * (12 / 10000 / 2 ^ 52) + 12657 / 100 * (291 / 10000 / 2 ^ 52) ≤
        37 / 10 / 2 ^ 52 := by norm_num
    linarith only [h1, h2, n]

private theorem ten_rpow (x : ℝ) : (10 : ℝ) ^ x = Real.exp (x * Real.log 10) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- **The kernel**: within `6.8·2^-52·10^x` of `10^x`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 379 / 10) :
    Fin64 (kF m x) ∧ |val (kF m x) - (10 : ℝ) ^ F32.val x| ≤
      68 / 10 / 2 ^ 52 * (10 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := red m hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec m T8_ok (by norm_num) C10_ok C10_poly (by norm_num) ln10_near
    (by norm_num) ln10_R hb (by omega) (by omega) hrf hra
  refine ⟨yf, ?_⟩
  have h := exp_shift (Mathri.Real.two_rpow_pos _) (by norm_num) (by norm_num) (by norm_num) hrd ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2) = (10 : ℝ) ^ F32.val x := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, ten_rpow]; congr 1; ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _).le)

private theorem exact_off :
    (Mathri.TMD.exp10fExact.all fun w => !range.has w) = true := by decide

/-- What the axiom says of the kernel. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.Exp10fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    CellKer false near x ((10 : ℝ) ^ F32.val x) (kF m x) := by
  rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 8 by unfold range F32.wordAbs32; norm_num] at hlo
  replace hhi : |F32.val x| < 379 / 10 :=
    hhi.trans (by unfold range F32.wordAbs32; norm_num)
  have hp : 0 < (10 : ℝ) ^ F32.val x := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  obtain ⟨a0, a1⟩ := l10_bounds
  have hL : 693 / 1000 ≤ Real.log 2 := by
    have := Mathri.Real.ln2_mem.1
    have n : (693 / 1000 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    linarith only [this, n]
  have hxl : |F32.val x * Real.log 10| ≤ 379 / 10 * (2303 / 1000) :=
    pm hhi.le (by rw [abs_of_nonneg (by linarith only [a0])]; exact a1)
  obtain ⟨b1, b2⟩ := abs_le.1 hxl
  obtain ⟨yf, ye⟩ := kF_spec m hx hhi
  have hex : Mathri.TMD.exp10fExact.contains (ExecFloat.Binary.toNatBits x) = false := by
    by_contra hc
    rw [Bool.not_eq_false, List.contains_iff_mem] at hc
    have := List.all_eq_true.1 exact_off _ hc
    rw [hR] at this
    exact absurd this (by decide)
  have hc := hax x hx (by linarith only [b1, hL]) (by linarith only [b2, hL])
    ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 8).trans hlo) hex
  refine ⟨1 / 2 ^ 49, 68 / 10 / 2 ^ 52,
    by simp only [Bool.false_and, Bool.false_eq_true, iff_false, not_lt]; exact hp.le, hp.ne', ?_,
    by norm_num, by norm_num, ?_, yf, ?_⟩
  · rw [abs_of_pos hp, ten_rpow, Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [b2, hL]
  · rw [abs_of_pos hp]; exact hc
  · rw [abs_of_pos hp]; exact ye

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.Exp10fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x) (rndM m (kF m x)) :=
  (fast_cell m hax hx hR hlo hhi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.Exp10fCell near) {slow : Fn1}
    (hs : Exp10Spec32RM m (slow.runM m)) (name : String) :
    Exp10Spec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.IsRound m ((10 : ℝ) ^ F32.val x) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2

end Mathri.Exp10.Tab
