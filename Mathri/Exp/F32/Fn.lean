/-
The binary32 exponential as a MathriIR program, and its Lean model.

    ux = bits(x)
    x not finite             → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.62e43p6          → +∞      (the least binary32 above 128·log 2)
    x ≤ -0x1.9fe36ap6        → +0      (the greatest binary32 below -150·log 2)
    ux listed in `ex`        → the listed word
    otherwise                → rnd(y), y the binary64 kernel below

The kernel is the binary32 `exp2`'s (`Mathri.Exp2.F32.Fn`) on `x/log 2`, which it splits as
`k/64 + r`. With `1/log 2 ≈ IH + IL`, `IH` of 28 bits and `SH = 1.5·2^46`,

    t = x·IH;  s = t + SH;  r = (t - (s - SH)) + x·IL     (t and t - (s - SH) are exact)
    y = T[k mod 64]·2^⌊k/64⌋·(1 + q(r))                    (the core of `exp2`, `e2CoreF`)

where `s - SH = k/64` is `t` rounded to a multiple of `1/64`. It uses no FMA, and it is the same
program on every target.
-/
module

import Mathri.Exp.Spec
public import Mathri.Exp2.F32.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The words of an instance: those of `exp2`'s core, and `1/log 2 ≈ IH + IL`. -/
structure EfWords where
  W : E2Words
  wIH : Nat
  wIL : Nat

/-- The binary64 kernel. -/
def efKerF (E : EfWords) (x : Binary32) : Binary64 :=
  let xd := extF x
  let t := xd * f64w E.wIH
  let s := t + f64w wSH
  let r := t - (s - f64w wSH) + xd * f64w E.wIL
  e2CoreF E.W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

/-- `0x1.62e43p6`, the least binary32 above `128·log 2`: `x < cHi` is `x < 128·log 2`. -/
def wHiE32 : Nat := 0x42b17218

/-- `-0x1.9fe368p6`, the binary32 next to the greatest one below `-150·log 2`: `x < cLo` is
`x ≤ -150·log 2`. -/
def wLoE32 : Nat := 0xc2cff1b4

/-- The whole function, with the exceptions `ex`. -/
abbrev efF (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  e2FG wHiE32 wLoE32 (efKerF E) ex

/-- The kernel, in the context `[ux, x]`. -/
def efKerIR (E : EfWords) : Exp [.u32, .f32] .f64 :=
  -- xd: [xd, ux, x]
  .note (.rem "\nKernel in binary64: split x/log 2 = k/64 + r.") <|
  .let_ "xd" (.ext (v# 1))
  -- t: [t, xd, ux, x]
  (.let_ "t" (.mul64 (v# 0) (.f64 E.wIH))
  -- s: [s, t, xd, ux, x]
  (.note (.rem "Adding 1.5*2^46 rounds t to a multiple k/64 of 1/64; k is in the low bits of s.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH))
  -- r: [r, s, t, xd, ux, x]
  (.note (.rem "r = (t - k/64) + x*IL, where IH + IL is about 1/log 2; t = x*IH is exact.") <|
    .let_ "r" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.mul64 (v# 2) (.f64 E.wIL)))
  -- sb: [sb, r, s, t, xd, ux, x]
  (.note (.rem "e^x = 2^(k/64) * 2^r: table for 2^(k/64), polynomial for 2^r.") <|
    .let_ "sb" (.bits64 (v# 1)) (e2CoreIR E.W)))))

theorem efKerIR_eval (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerF E x := by
  simp only [efKerIR, Exp.evalP, Env.get, e2CoreIR_eval]
  rfl

/-- The function an instance names. -/
def efFn (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, e2IRG wHiE32 wLoE32 (efKerIR E) ex H⟩

theorem efFn_run (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (efFn E ex name H).run x = efF E ex x :=
  e2IRG_eval wHiE32 wLoE32 (efKerIR_eval E) ex H x

end Mathri.Exp
