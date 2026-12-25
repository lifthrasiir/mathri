/-
The binary32 `exp10` with one polynomial that is correctly rounded in every rounding mode
(`mathri_exp10f_cr`, after RLIBM; docs/cellpoly.md, docs/exp10f.md), as a MathriIR program and its
Lean model in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff
    |x| < 2^-27             → rnd(1 + x)
    x not finite            → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.344136p5        → rnd(2^200)      (overflow in the mode; above 128·log10 2)
    x < -0x1.693c6ap5       → rnd(2^-200)     (+0 or the least subnormal; below -150·log10 2)
    ux listed in X          → rnd(z), z its binary64 (by a perfect hash): the exceptions, and the
                              integers 1 … 10 with z = 10^x exactly
    otherwise               → rnd(y), y the kernel `Mathri.Exp.efKerM` with `log2 10 ≈ IH + IL`

Every operation rounds in the caller's mode, the final conversion included, and so do the special
cases: `rnd` of a constant behind an optimization barrier. The exact results `10^x` come from the
table without any inexact operation.
-/
module

public import Mathri.Exp.F32.AnyMode.Fn
public import Mathri.Exp2.F32.CR.Fn
public import Mathri.F32.CellPoly
public import Mathri.Exp10.F32.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- `2^-27`: below it, `1 + x` rounds like `10^x`. -/
def wCPNear10 : Nat := 0x32000000

/-- The model of `e10CPIR` in the mode `m`. -/
def e10CPF (m : Mode) (E : EfWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPNear10).toNat then
    rndM m (add64M m (f64w wOne64) (extM m x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) then rndM m (f64w wCPTiny)
      else cpExc m X ux (rndM m (efKerM m E x))
    else rndM m (f64w wCPBig)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of the program after `ux = bits(x)`, in the context `[ux, x]`. -/
def e10CPBodyIR (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.u32, .f32] .f32 :=
  .note (.rem "|x| < 2^-27: the rounding of 1 + x is that of 10^x.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear10)))
    (.rnd (.add64 (.f64 wOne64) (.ext (v# 1))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.note (.rem "\nFinite x: range ends, listed exceptions, else kernel.") <|
        .ite (.lt (v# 1) (.f32 wHiT32))
        (.ite (.lt (v# 1) (.f32 wLoT32)) (.note (.rem "Underflow: 2^-200 rounds per mode.") <|
          .rnd (.opq64 (.f64 wCPTiny)))
          (cpExcIR H X (.rnd (efKerIR E))))
        (.note (.rem "x from 128*log10(2) up: 2^200 overflows as the rounding mode asks.") <|
          .rnd (.opq64 (.f64 wCPBig))))
      (.note (.rem "\n+inf gives +inf, -inf gives +0, NaN gives NaN.") <|
        .ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
          (.ofBits (.word 0x7fc00000#32)))))

/-- The MathriIR of the program. -/
def e10CPIR (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "exp10f(x), correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0)) (e10CPBodyIR E X H)

/-- The program. -/
def e10CPFn (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, e10CPIR E X H⟩

/-- The program after `ux = bits(x)` in the mode `m` is the model. -/
theorem e10CPBodyIR_evalM (m : Mode) (E : EfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (x : Binary32) :
    (e10CPBodyIR E X H).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = e10CPF m E X x := by
  unfold e10CPBodyIR e10CPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, efKerIR_evalM]
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem e10CPFn_runM (m : Mode) (E : EfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (e10CPFn E X H name).runM m x = e10CPF m E X x := by
  unfold e10CPFn Fn1.runM e10CPIR e10CPBodyIR e10CPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, efKerIR_evalM]
  rfl

end Mathri.Exp10
