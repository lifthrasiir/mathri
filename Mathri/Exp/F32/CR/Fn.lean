/-
The binary32 exponential with one polynomial that is correctly rounded in every rounding mode
(`mathri_expf_cr`, after RLIBM; docs/cellpoly.md, docs/expf.md), as a MathriIR program and its
Lean model in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff
    |x| < 2^-26             → rnd(1 + x)
    x not finite            → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.62e43p6         → rnd(2^200)      (overflow in the mode; above 128·log 2)
    x < -0x1.9fe368p6       → rnd(2^-200)     (+0 or the least subnormal; below -150·log 2)
    ux listed in X          → rnd(z), z its binary64 (an exception, `cpExc`; by a perfect hash)
    otherwise               → rnd(y), y the kernel `Mathri.Exp.efKerM`

The kernel is the one of the other binary32 `exp` programs: the reduction `x/log 2 = k/64 + r`
in the mode, then the core of `exp2` (`Mathri.Exp2.e2CoreM`) with coefficients from
tools/cellpoly. Every operation rounds in the caller's mode, the final conversion included, and
so do the special cases: `rnd` of a constant behind an optimization barrier.
-/
module

public import Mathri.Exp.F32.AnyMode.Fn
public import Mathri.Exp2.F32.CR.Fn
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- The model of `efCPIR` in the mode `m`. -/
def efCPF (m : Mode) (E : EfWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPNear).toNat then
    rndM m (add64M m (f64w wOne64) (extM m x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) then rndM m (f64w wCPTiny)
      else cpExc m X ux (rndM m (efKerM m E x))
    else rndM m (f64w wCPBig)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of the program after `ux = bits(x)`, in the context `[ux, x]`. -/
def efCPBodyIR (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.u32, .f32] .f32 :=
  .note (.rem "|x| < 2^-26: the rounding of 1 + x is that of e^x.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear)))
    (.rnd (.add64 (.f64 wOne64) (.ext (v# 1))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.note (.rem "\nFinite x: range ends, listed exceptions, else kernel.") <|
        .ite (.lt (v# 1) (.f32 wHiE32))
        (.ite (.lt (v# 1) (.f32 wLoE32)) (.note (.rem "Underflow: 2^-200 rounds per mode.") <|
          .rnd (.opq64 (.f64 wCPTiny)))
          (cpExcIR H X (.rnd (efKerIR E))))
        (.note (.rem "x from 128*log 2 up: 2^200 overflows as the rounding mode asks.") <|
          .rnd (.opq64 (.f64 wCPBig))))
      (.note (.rem "\n+inf gives +inf, -inf gives +0, NaN gives NaN.") <|
        .ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
          (.ofBits (.word 0x7fc00000#32)))))

/-- The MathriIR of the program. -/
def efCPIR (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "expf(x), correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0)) (efCPBodyIR E X H)

/-- The program. -/
def efCPFn (E : EfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, efCPIR E X H⟩

private theorem efKerIR_evalM' (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program after `ux = bits(x)` in the mode `m` is the model. -/
theorem efCPBodyIR_evalM (m : Mode) (E : EfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (x : Binary32) :
    (efCPBodyIR E X H).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = efCPF m E X x := by
  unfold efCPBodyIR efCPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, efKerIR_evalM']
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem efCPFn_runM (m : Mode) (E : EfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (efCPFn E X H name).runM m x = efCPF m E X x := by
  unfold efCPFn Fn1.runM efCPIR efCPBodyIR efCPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, efKerIR_evalM']
  rfl

end Mathri.Exp
