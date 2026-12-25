/-
The kernel of the binary32 `expm1` in binary64 arithmetic (`Mathri.Expm1.wideE`) without FMA, on the end of
`Mathri.Expm1.F32.NoFma.Wide`, and the programs on it, in round-to-nearest: faithful (`wideENP0_spec`), with
strict ends (`wideENIn_spec`) and correctly rounded (`wideENCR_spec`), given slow paths. No axiom.
-/
module

public import Mathri.Expm1.F32.NoFma.Wide
public import Mathri.Expm1.F32.WideKer
import Mathri.Exp.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.Expm1.F64.P9.NoFma.Ker
import Mathri.Exp.F64.Red

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def wideEN (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := X * d64 wQInv + d64 wSH52
  wideNF T wOne64 wQC2 wWideE3 s (X - (s - d64 wSH52) * d64 wQL2H)

/-- The kernel as a program, on `[ux, x]`. -/
def wideENIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .note (.rem "X = x, exact. Reduction: x = k*log(2)/512 + r, k an integer.") <|
  .note (.rem "k is in the low bits of s = x*512/log 2 + 1.5*2^52.") <|
  .let_ "X" (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv)) (.f64 wSH52))
  -- r: [r, s, X, ux, x]
  (.let_ "r" (.sub64 (v# 1) (.mul64 (.sub64 (v# 0) (.f64 wSH52)) (.f64 wQL2H)))
  -- v: [v, r, s, X, ux, x]
  (.let_ "v" (.bits64 (v# 1)) (wideNIR T wOne64 wQC2 wWideE3))))

/-- **The kernel** is within `2^-36·|e^x - 1|` of `e^x - 1`. -/
theorem wideEN_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 120 ≤ |F32.val x|) (hxa : |F32.val x| < 88) :
    Fin64 (wideEN T x) ∧ |val (wideEN T x) - (Real.exp (F32.val x) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (F32.val x) - 1| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, hnZ, ⟨fk, vk⟩, -, -, -, hz, hx1, hmod⟩ := redNE fX (hxa.trans (by norm_num))
  obtain ⟨fH, vH⟩ : Fin64 (d64 wQL2H) ∧ val (d64 wQL2H) = 6243314768165359 / 4611686018427387904 := by
    have := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  have hΛ0 : 0 < Real.log 2 / 512 := div_pos Mathri.Real.log2_pos (by norm_num)
  have hH : |val (d64 wQL2H) - Real.log 2 / 512| ≤ 34 / 10 ^ 18 * (Real.log 2 / 512) := by
    rw [vH, abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]
  set s := extF x * d64 wQInv + d64 wSH52
  obtain ⟨fr, h0, he⟩ := wideN_red (δ := 34 / 10 ^ 18) (ρ := 67691 / 10 ^ 8) fX fk vk fH (hxa.le.trans (by norm_num))
    hΛ0 (by norm_num) hH hz (by norm_num)
  set r := extF x - (s - d64 wSH52) * d64 wQL2H
  have hr : |val r| ≤ 678 / 10 ^ 6 := by
    have := abs_le_of_sub he
    norm_num at this hz ⊢; linarith only [this, hz, hxa]
  have w1 := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have w2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have w3 := of_decodes (w := wWideE3) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wideN_poly fr (hr.trans (by norm_num)) w1 w2 w3 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  refine (wideE_fin hT hl hxl hxa hnZ fr hz hr h0 (fun h => ⟨hx1 h, he.trans ?_⟩) hmod fb eb ab).2
  have h1 := hx1 h
  norm_num at h1 ⊢; linarith only [h1]

section specs
variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
include hT hl

/-- **`expm1f` on the kernel without FMA is faithful**, given a faithful slow path. -/
theorem wideENP0_spec {slow : Fn1} (hS : Expm1Spec32 slow.run 0) (slowName name : String) :
    Expm1Spec32 (wideEP0Fn (wideENIR T) slow slowName name).run 0 :=
  wideEP0_of (K := wideEN T) (fun _ _ => rfl) (fun _ hx => wideEN_ok hT hl hx) hS slowName name

/-- **`expm1f_in` on the kernel without FMA encloses strictly in every rounding mode**, given a slow path
that does. -/
theorem wideENIn_spec {slow : Fn1I} (hS : ∀ m : Mode, Expm1Spec32In (slow.runM m)) (slowName name : String)
    (m : Mode) : Expm1Spec32In ((wideInFn wideERIn wideEHn (wideENIR T) slow slowName name).runM m) :=
  wideEIn_of (K := wideEN T) (fun _ _ => rfl) (fun _ hx => wideEN_ok hT hl hx) hS slowName name m

/-- **`expm1f` with the rounding test on the kernel without FMA is correctly rounded in every rounding
mode**, given a slow path that is. -/
theorem wideENCR_spec {slow : Fn1} (hS : ∀ m : Mode, Expm1Spec32RM m (slow.runM m)) (slowName name : String)
    (m : Mode) : Expm1Spec32RM m ((wideCRFn wideER (wideENIR T) slow slowName name).runM m) :=
  wideECR_of (K := wideEN T) (fun _ _ => rfl) (fun _ hx => wideEN_ok hT hl hx) hS slowName name m

end specs

end Mathri.Expm1
