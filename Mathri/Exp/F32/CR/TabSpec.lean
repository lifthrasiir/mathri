/-
The kernel of `mathri_expf_cr` on the table of `2^(j/256)` (docs/expf.md), for `2^-16 ≤ |x| < 32` and in
any rounding mode:

    s = fma(x, C32, 1.5·2^15);  kd = s - 1.5·2^15     in binary32: k/256 within 1/256 of x·C32
    r = fma(x, C64, -kd)                             x/log 2 - k/256, within 2.1·2^-52/log 2
    te = 2^(k/256) from the table;  y = te·(1 + r·q(r))      `Mathri.FastM.tail8F`

`C32` and `C64` are `1/log 2` in the two formats. `y` is within `5.2·2^-52·e^x` of `e^x` (`kF_spec`), so
that the axiom `Mathri.TMD.expf_cell` (margin `2^-49·e^x`) decides every input it does not list; those
it lists are evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.Tab256
public import Mathri.Exp.F32.CR.Spec
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Special
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path: `2^-16 ≤ |x| < 32`. -/
def range : Range := ⟨0x37800000, 0x42000000, 0⟩

/-- `1/log 2` in binary32 and in binary64. -/
def wC32 : ℕ := 0x3fb8aa3b
def wC64 : ℕ := 0x3ff71547652b82fe

/-- The reduced argument, from `s`. -/
noncomputable def rF (m : Mode) (x s : Binary32) : Binary64 :=
  fma64M m (extM m x) (f64w wC64) (-(redKd m 8 s))

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  tail8F m C2 (teF T8 44 (redFS m 8 wC32 x)) (rF m x (redFS m 8 wC32 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Kernel: k/256 = x/log 2 rounded, by adding 1.5*2^15 in binary32.") <|
  .let_ "s" (.fma (v# 1) (.f32 wC32) (.f32 (wBig 8)))
  (.note (.rem "r = x/log 2 - k/256 by one FMA in binary64.") <|
    .let_ "r" (.fma64 (.ext (v# 2)) (.f64 wC64) (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 8))))))
  (.note (.rem "te = 2^(k/256) by table and exponent; the result is te*(1 + r*q(r)).") <|
    .let_ "te" (teIR T8 44 (v# 1)) (tail8IR C2)))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

theorem c32 : F32.Fin32 (f32w wC32) ∧ F32.val (f32w wC32) = 12102203 / 8388608 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC32) (q := 12102203 / 8388608) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

theorem c64 : Fin64 (f64w wC64) ∧ val (f64w wC64) = 3248660424278399 / 2251799813685248 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wC64) (q := 3248660424278399 / 2251799813685248)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- `C64·log 2` is within `1.43e-17` of 1. -/
theorem c64_ln2 :
    |(3248660424278399 / 2251799813685248 : ℝ) * Real.log 2 - 1| ≤ 65 / 1000 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have a1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 2251799813685248)
  have a2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 2251799813685248)
  have n1 : 1 - 65 / 1000 / 2 ^ 52 ≤
      (3248660424278399 / 2251799813685248 : ℝ) * (Mathri.Real.ln2Lo : ℚ) := by
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have n2 : (3248660424278399 / 2251799813685248 : ℝ) * (Mathri.Real.ln2Hi : ℚ) ≤
      1 + 65 / 1000 / 2 ^ 52 := by
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [a1, a2, n1, n2]

/-- The reduction: `log 2·r` against `x - (k/256)·log 2`, for `|x| < 89`. -/
theorem red (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 89) :
    ∃ k : ℤ, |k| ≤ 33000 ∧ (ExecFloat.Binary.toNatBits (redFS m 8 wC32 x) : ℤ) = wBig 8 + k ∧
      Fin64 (rF m x (redFS m 8 wC32 x)) ∧ |val (rF m x (redFS m 8 wC32 x))| ≤ 1025 / 262144 ∧
      |Real.log 2 * val (rF m x (redFS m 8 wC32 x)) -
        (F32.val x - k / (2 ^ 8 : ℕ) * Real.log 2)| ≤
          (3 / 1000 + 65 / 1000 * |F32.val x|) / 2 ^ 52 := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨cf, cv⟩ := c32
  obtain ⟨df, dv⟩ := c64
  set X := F32.val x with hX
  have hz : |X * (12102203 / 8388608)| ≤ 129 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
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
  -- the exact argument
  have hd : |X * (3248660424278399 / 2251799813685248) - X * (12102203 / 8388608)| ≤
      89 * (1 / 2 ^ 25) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul hhi.le ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]; constructor <;> norm_num
  have hz' : |X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256))| ≤ 20019 / 5120000 := by
    have e : X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)) =
        (X * (3248660424278399 / 2251799813685248) - X * (12102203 / 8388608)) +
          (X * (12102203 / 8388608) - k * (1 / 256)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have n : (89 : ℝ) * (1 / 2 ^ 25) + 1 / 256 ≤ 20019 / 5120000 := by norm_num
    linarith only [hd, hkx, n]
  obtain ⟨rf, re⟩ := fmaM_err' m xf df hnf (by
    rw [xv, dv, hnv]
    exact hz'.trans ((by norm_num : (20019 / 5120000 : ℝ) ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  rw [xv, dv, hnv, two_u] at re
  have hη := two_η
  have re' : |val (rF m x s) - (X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)))| ≤
      392 / 100000 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 52 * (20019 / 5120000) + 1 / 2 ^ 1000 ≤ 392 / 100000 / 2 ^ 52 := by
      norm_num
    have := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    exact re.trans (by linarith only [this, hη, n])
  refine ⟨k, ?_, hb, rf, ?_, ?_⟩
  · have h1 := abs_le.1 hz
    have h2 := abs_le.1 hkx
    have h3 := abs_lt.1 hhi
    have a1' : (k : ℝ) < 33000 := by linarith only [h3.2, h2.1]
    have a2' : (-33000 : ℝ) < k := by linarith only [h3.1, h2.2]
    have b1 : k < 33000 := by exact_mod_cast a1'
    have b2 : -33000 < k := by exact_mod_cast a2'
    rw [abs_le]; constructor <;> omega
  · have := abs_le_of_sub re'
    have n : (391 : ℝ) / 100000 / 2 ^ 52 + 20019 / 5120000 ≤ 1025 / 262144 := by norm_num
    linarith only [this, hz', n]
  · obtain ⟨hL0, hL1⟩ := Mathri.Real.ln2_mem
    have hLp := Mathri.Real.log2_pos
    have hL : Real.log 2 ≤ 7 / 10 := by
      have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) ≤ 7 / 10 := by
        unfold Mathri.Real.ln2Hi; push_cast; norm_num
      linarith only [hL1, this]
    have e : Real.log 2 * val (rF m x s) - (X - k / (2 ^ 8 : ℕ) * Real.log 2) =
        Real.log 2 * (val (rF m x s) -
          (X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)))) +
        X * (3248660424278399 / 2251799813685248 * Real.log 2 - 1) := by push_cast; ring
    rw [e]
    have h1 : |Real.log 2 * (val (rF m x s) -
        (X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256))))| ≤
        7 / 10 * (392 / 100000 / 2 ^ 52) := pm (by rw [abs_of_pos hLp]; exact hL) re'
    have h2 := pm (le_refl |X|) c64_ln2
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2]

/-- **The kernel** for `|x| < 89`: within `(3.013 + 0.065·|x|)·2^-52·e^x` of `e^x`. -/
theorem kF_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 89) :
    Fin64 (kF m x) ∧ |val (kF m x) - Real.exp (F32.val x)| ≤
      (3013 / 1000 + 65 / 1000 * |F32.val x|) / 2 ^ 52 * Real.exp (F32.val x) := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := red m hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec m T8_ok (by norm_num) C2_ok C2_poly (by norm_num) ln2_near
    (by norm_num) ln2_R hb (by omega) (by omega) hrf hra
  refine ⟨yf, ?_⟩
  have h := exp_shift (Mathri.Real.two_rpow_pos _) (by linarith only [hhi]) (by norm_num)
    (by norm_num) hrd ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x - k / (2 ^ 8 : ℕ) * Real.log 2) = Real.exp (F32.val x) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- On the fast path: within `5.2·2^-52·e^x` of `e^x`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 32) :
    Fin64 (kF m x) ∧ |val (kF m x) - Real.exp (F32.val x)| ≤
      52 / 10 / 2 ^ 52 * Real.exp (F32.val x) := by
  obtain ⟨yf, ye⟩ := kF_err m hx (hhi.trans (by norm_num))
  refine ⟨yf, ye.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
  exact div_le_div_of_nonneg_right (by linarith only [hhi]) (by positivity)

/-- What the axiom says of the kernel. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.ExpfCell near) {x : Binary32}
    (hx : F32.Fin32 x) (_ : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    CellKer false near x (Real.exp (F32.val x)) (kF m x) := by
  rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 16 by unfold range F32.wordAbs32; norm_num] at hlo
  rw [show F32.wordAbs32 range.hi = 32 by unfold range F32.wordAbs32; norm_num] at hhi
  have hp := Real.exp_pos (F32.val x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hL : 6 / 10 ≤ Real.log 2 := by
    have := Mathri.Real.ln2_mem.1
    have n : (6 / 10 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    linarith only [this, n]
  obtain ⟨yf, ye⟩ := kF_spec m hx hhi
  have hc := hax x hx (by linarith only [h1, hL]) (by linarith only [h2, hL])
    ((by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 ^ 16).trans hlo)
  refine ⟨1 / 2 ^ 49, 52 / 10 / 2 ^ 52,
    by simp only [Bool.false_and, Bool.false_eq_true, iff_false, not_lt]; exact hp.le, hp.ne', ?_,
    by norm_num, by norm_num, ?_, yf, ?_⟩
  · rw [abs_of_pos hp, Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [h2, hL]
  · rw [abs_of_pos hp]; exact hc
  · rw [abs_of_pos hp]; exact ye

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.ExpfCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m (Real.exp (F32.val x)) (rndM m (kF m x)) :=
  (fast_cell m hax hx hR hlo hhi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.ExpfCell near) {slow : Fn1}
    (hs : ExpSpec32RM m (slow.runM m)) (name : String) :
    ExpSpec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.IsRound m (Real.exp (F32.val x)) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2

end Mathri.Exp.Tab
