/-
`mathri_tanf_p0` in any rounding mode (`tfFnG`), with the kernel `k` (`Mathri.Sin.KerImpl`: with
FMA, `KerImpl.fma`, or without, `KerImpl.plain`): the program of `Mathri.Tan.F32.Fn` without
exceptions, with two changes.

* The fast reduction is `tfRedM` (`Mathri.Tan.F32.AnyMode.Red`): `xd·MK` is rounded with
  `1.5·2^30` to 22 fraction bits, and the integer `K` is rounded to nearest on the word, so the
  table index does not move to a neighbouring entry in a directed mode.
* The last rounding is `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words
  (`Mathri.F32.rndWIR`) in the other modes.

`tfFnG_runM`: the program run in the mode `m` (`Mathri.IR.Fn1.runM`) is the model `tfFGM m`, whose
binary64 operations, extension and conversions round in `m`.
-/
module

public import Mathri.Tan.F32.Fn
public import Mathri.Tan.F32.P0.Err
public import Mathri.F32.RndB
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Tan.F32.AnyMode.Red

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The two reductions and the quotient of the kernel `K` in the mode `m`: `q ≈ tan x`. -/
def tfMainQGM (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    tfQGM m K W (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -tfQGM m K W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else tfQGM m K W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- The whole function with the kernel `K` in the mode `m`. -/
def tfFGM (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndBF m (tfMainQGM m K W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The quotient of the kernel `k`, with the index at variable 0 and `t` at variable 1. -/
def tfQIRG {Γ : List Ty} (k : KerImpl) (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .div64 (k.IR W _)
    (.let_ (v# 1)
      (.let_ (.iadd (v# 1) (.word 64#32)) (k.IR W _)))

private theorem tfQIRG_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (k : KerImpl)
    (W : CRWords) (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (tfQIRG k W).evalM m pool (.cons i (.cons t ρ)) = tfQGM m (k.F m) W t i := by
  simp only [tfQIRG, Exp.evalM, Env.get, k.evalM, tfQGM]

/-- The fast path, in the context `[ax, ux, x]`, with the reduction `tfRedM`. -/
def tfFastIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.ext (v# 2))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC30))
  (.let_ (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI)) (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
    (.mul64 (v# 2) (.f64 wMLO)))
  (.let_ (.trunc (v# 1))
    (tfQIRG k W)))))

private theorem tfFastIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (tfFastIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = tfQGM m (k.F m) W (tfRedM m x).1 (tfRedM m x).2 := by
  simp only [tfFastIRG, Exp.evalM, Env.get, tfQIRG_evalM]
  rfl

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]` (`Mathri.Tan.tfSlowIR` with the
kernel `k`). -/
def tfSlowIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.let_ (.imul (v# 1) (.table W.T3 (v# 0)))
  (.let_ (.iadd (.imul (v# 2) (.table W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 3) (.table W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 4)
      (.table W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.let_ (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ (.and (v# 3) (.word 0xff#64))
  (.let_ (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ (.trunc (.shr (v# 3) 56))
  -- q: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ (tfQIRG k W)
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

private theorem tfSlowIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (tfSlowIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -tfQGM m (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else
        tfQGM m (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  simp only [tfSlowIRG, Exp.evalM, Env.get, tfQIRG_evalM, decide_eq_true_eq]
  rfl

/-- The whole program in any mode: no exceptions, the last rounding `rndBIR`. -/
def tfIRG (k : KerImpl) (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (tfFastIRG k W) (tfSlowIRG k W))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def tfFnG (k : KerImpl) (W : CRWords) (name : String) : Fn1 := ⟨name, tfIRG k W⟩

/-- **The program in the mode `m` is the model.** -/
theorem tfFnG_runM (m : Mode) (k : KerImpl) (W : CRWords) (name : String) (x : Binary32) :
    (tfFnG k W name).runM m x = tfFGM m (k.F m) W x := by
  unfold tfFnG Fn1.runM tfIRG
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq, tfFastIRG_evalM,
    tfSlowIRG_evalM]
  unfold tfFGM tfMainQGM
  rfl

end Mathri.Tan
