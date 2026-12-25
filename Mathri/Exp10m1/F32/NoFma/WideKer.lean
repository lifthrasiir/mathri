/-
The kernel of the binary32 `exp10m1` in binary64 arithmetic (`Mathri.Exp10m1.wide10`) without FMA, on the end of
`Mathri.Expm1.F32.NoFma.Wide`, and the programs on it, in round-to-nearest: faithful (`wide10NP0_spec`), with
strict ends (`wide10NIn_spec`) and correctly rounded (`wide10NCR_spec`), given slow paths. No axiom.
-/
module

public import Mathri.Expm1.F32.NoFma.Wide
public import Mathri.Exp10m1.F32.WideKer
import Mathri.Exp.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.Exp10m1.F64.P9.NoFma.Ker
import Mathri.Exp10m1.F64.P9.Ker

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Expm1 Mathri.Exp10 FloatLib.Floats
open Mathri.Exp (wSH52)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def wide10N (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := X * d64 wQInv10 + d64 wSH52
  wideNF T quickW10.wC1 quickW10.wC2 quickW10.wC3 s (X - (s - d64 wSH52) * d64 wQL2H10)

/-- The kernel as a program, on `[ux, x]`. -/
def wide10NIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .note (.rem "X = x, exact. Reduction: x = k*log10(2)/512 + r, k an integer.") <|
  .note (.rem "k is in the low bits of s = x*512/log10(2) + 1.5*2^52.") <|
  .let_ "X" (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv10)) (.f64 wSH52))
  -- r: [r, s, X, ux, x]
  (.let_ "r" (.sub64 (v# 1) (.mul64 (.sub64 (v# 0) (.f64 wSH52)) (.f64 wQL2H10)))
  -- v: [v, r, s, X, ux, x]
  (.let_ "v" (.bits64 (v# 1)) (wideNIR T quickW10.wC1 quickW10.wC2 quickW10.wC3))))

/-- **The kernel** is within `2^-36·|10^x - 1|` of `10^x - 1`. -/
theorem wide10N_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 120 ≤ |F32.val x|) (hxa : |F32.val x| < 38) :
    Fin64 (wide10N T x) ∧ |val (wide10N T x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, hn, ⟨fk, vk⟩, -, -, -, hz, hΛ1, hΛ2, hmod⟩ := redN10 fX (hxa.trans (by norm_num))
  have hnZ : |n| ≤ 459302 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨fH, vH⟩ : Fin64 (d64 wQL2H10) ∧ val (d64 wQL2H10) = ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) := by
    have := of_decodes (w := wQL2H10) (q := 5422874305198591 / 2 ^ 63) (by decide +kernel)
    push_cast at this; exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hΛ0 : 0 < Real.log 2 / (512 * Real.log 10) := lt_of_lt_of_le (by norm_num) hΛ1
  have hH : |val (d64 wQL2H10) - Real.log 2 / (512 * Real.log 10)| ≤
      1 / 10 ^ 17 * (Real.log 2 / (512 * Real.log 10)) := by
    obtain ⟨Λ, hΛ, -, -, h1, -⟩ := step9
    rw [← hΛ] at hΛ1 ⊢
    rw [vH]
    refine h1.trans ?_
    norm_num at hΛ1 ⊢; linarith only [hΛ1]
  have hx1 : n ≠ 0 → 29394 / 10 ^ 8 ≤ |val (extF x)| := by
    intro hn0
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 := abs_sub_abs_le_abs_sub (n * (Real.log 2 / (512 * Real.log 10))) (val (extF x))
    rw [abs_sub_comm, abs_mul, abs_of_pos hΛ0] at h1
    have h2 := mul_le_mul_of_nonneg_right hn1 hΛ0.le
    norm_num at hΛ1 hz h1 h2 ⊢; linarith only [h1, h2, hz, hΛ1]
  set s := extF x * d64 wQInv10 + d64 wSH52
  obtain ⟨fr, h0, he⟩ := wideN_red (δ := 1 / 10 ^ 17) (ρ := 293976 / 10 ^ 9) fX fk vk fH (hxa.le.trans (by norm_num))
    hΛ0 (by norm_num) hH hz (by norm_num)
  set r := extF x - (s - d64 wSH52) * d64 wQL2H10
  have hr : |val r| ≤ 2945 / 10 ^ 7 := by
    have := abs_le_of_sub he
    norm_num at this hz ⊢; linarith only [this, hz, hxa]
  have w1 := of_decodes (w := quickW10.wC1) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  have w2 := of_decodes (w := quickW10.wC2) (q := 5969406588676713 / 2251799813685248) (by decide +kernel)
  have w3 := of_decodes (w := quickW10.wC3) (q := 2290844483125419 / 1125899906842624) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wideN_poly fr (hr.trans (by norm_num)) w1 w2 w3 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  refine (wide10_fin hT hl hxl hxa hnZ fr hz hr h0 (fun h => ⟨hx1 h, he.trans ?_⟩) hmod fb eb ab).2
  have h1 := hx1 h
  norm_num at h1 ⊢; linarith only [h1]

section specs
variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
include hT hl

/-- **`exp10m1f` on the kernel without FMA is faithful**, given a faithful slow path. -/
theorem wide10NP0_spec {slow : Fn1} (hS : Exp10m1Spec32 slow.run 0) (slowName name : String) :
    Exp10m1Spec32 (wide10P0Fn (wide10NIR T) slow slowName name).run 0 :=
  wide10P0_of (K := wide10N T) (fun _ _ => rfl) (fun _ hx => wide10N_ok hT hl hx) hS slowName name

/-- **`exp10m1f_in` on the kernel without FMA encloses strictly in every rounding mode**, given a slow path
that does. -/
theorem wide10NIn_spec {slow : Fn1I} (hS : ∀ m : Mode, Exp10m1Spec32In (slow.runM m)) (slowName name : String)
    (m : Mode) : Exp10m1Spec32In ((wideInFn wide10R wide10Hn (wide10NIR T) slow slowName name).runM m) :=
  wide10In_of (K := wide10N T) (fun _ _ => rfl) (fun _ hx => wide10N_ok hT hl hx) hS slowName name m

/-- **`exp10m1f` with the rounding test on the kernel without FMA is correctly rounded in every rounding
mode**, given a slow path that is. -/
theorem wide10NCR_spec {slow : Fn1} (hS : ∀ m : Mode, Exp10m1Spec32RM m (slow.runM m)) (slowName name : String)
    (m : Mode) : Exp10m1Spec32RM m ((wideCRFn wide10R (wide10NIR T) slow slowName name).runM m) :=
  wide10CR_of (K := wide10N T) (fun _ _ => rfl) (fun _ hx => wide10N_ok hT hl hx) hS slowName name m

end specs

end Mathri.Exp10m1
