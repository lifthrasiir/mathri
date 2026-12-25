/-
The kernel of the binary32 `exp2m1` in binary64 arithmetic (`Mathri.Exp2m1.wide2`) without FMA, on the end of
`Mathri.Expm1.F32.NoFma.Wide`, and the programs on it, in round-to-nearest: faithful (`wide2NP0_spec`), with
strict ends (`wide2NIn_spec`) and correctly rounded (`wide2NCR_spec`), given slow paths. No axiom.
-/
module

public import Mathri.Expm1.F32.NoFma.Wide
public import Mathri.Exp2m1.F32.WideKer
import Mathri.Exp.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Exp2.F64.CR.QuickRed

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Expm1 FloatLib.Floats
open Mathri.Exp2.F64.CR.QuickData (C)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def wide2N (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := X + d64 wSH43
  wideNF T C.wC1 C.wC2 C.wC3 s (X - (s - d64 wSH43))

/-- The kernel as a program, on `[ux, x]`. -/
def wide2NIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .note (.rem "X = x, exact. Reduction: x = k/512 + r, k an integer.") <|
  .note (.rem "k is in the low bits of s = x + 1.5*2^43.") <|
  .let_ "X" (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ "s" (.add64 (v# 0) (.f64 wSH43))
  -- r: [r, s, X, ux, x]
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  -- v: [v, r, s, X, ux, x]
  (.let_ "v" (.bits64 (v# 1)) (wideNIR T C.wC1 C.wC2 C.wC3))))

/-- **The kernel** is within `2^-36·|2^x - 1|` of `2^x - 1`. -/
theorem wide2N_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 120 ≤ |F32.val x|) (hxa : |F32.val x| < 126) :
    Fin64 (wide2N T x) ∧ |val (wide2N T x) - ((2 : ℝ) ^ F32.val x - 1)| ≤
      1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, -, -, fr, hrv, hnX, -⟩ := quickRed fX (hxa.trans (by norm_num))
  have hr : |val (extF x - (extF x + d64 wSH43 - d64 wSH43))| ≤ 1 / 1000 := by
    rw [hrv]; exact hnX.trans (by norm_num)
  have w1 := of_decodes (w := C.wC1) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  have w2 := of_decodes (w := C.wC2) (q := 8655072057804175 / 36028797018963968) (by decide +kernel)
  have w3 := of_decodes (w := C.wC3) (q := 7998985218462123 / 144115188075855872) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wideN_poly fr hr w1 w2 w3 (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos])
  exact (wide2_fin hT hl fX hxl hxa fb eb ab).2

section specs
variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
include hT hl

/-- **`exp2m1f` on the kernel without FMA is faithful**, given a faithful slow path. -/
theorem wide2NP0_spec {slow : Fn1} (hS : Exp2m1Spec32 slow.run 0) (slowName name : String) :
    Exp2m1Spec32 (wide2P0Fn (wide2NIR T) slow slowName name).run 0 :=
  wide2P0_of (K := wide2N T) (fun _ _ => rfl) (fun _ hx => wide2N_ok hT hl hx) hS slowName name

/-- **`exp2m1f_in` on the kernel without FMA encloses strictly in every rounding mode**, given a slow path
that does. -/
theorem wide2NIn_spec {slow : Fn1I} (hS : ∀ m : Mode, Exp2m1Spec32In (slow.runM m)) (slowName name : String)
    (m : Mode) : Exp2m1Spec32In ((wideInFn wide2R wide2Hn (wide2NIR T) slow slowName name).runM m) :=
  wide2In_of (K := wide2N T) (fun _ _ => rfl) (fun _ hx => wide2N_ok hT hl hx) hS slowName name m

/-- **`exp2m1f` with the rounding test on the kernel without FMA is correctly rounded in every rounding
mode**, given a slow path that is. -/
theorem wide2NCR_spec {slow : Fn1} (hS : ∀ m : Mode, Exp2m1Spec32RM m (slow.runM m)) (slowName name : String)
    (m : Mode) : Exp2m1Spec32RM m ((wideCRFn wide2R (wide2NIR T) slow slowName name).runM m) :=
  wide2CR_of (K := wide2N T) (fun _ _ => rfl) (fun _ hx => wide2N_ok hT hl hx) hS slowName name m

end specs

end Mathri.Exp2m1
