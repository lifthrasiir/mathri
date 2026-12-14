/-
`mathri_sinf_p0_any`: the binary64 program of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Fn`) shaped to keep
its bound in every rounding mode, without the exceptions, with the kernel `k` (`KerImpl`: with FMA,
`KerImpl.fma`, or without, `KerImpl.plain`):

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → x
    |x| < 2^20          → rndB(kernel(t, i)) of the fast reduction with the index corrected (`crRedFM`)
    otherwise           → ±rndB(kernel(t, K mod 256)) of the 128-bit Payne–Hanek reduction of |x|

`rndB` is the binary64 to binary32 rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words (`Mathri.F32.rndWIR`) in the other modes.
`anySinFnG_runM`: the program run in a mode `m` is the model `anySinFG m`.
-/
module

public import Mathri.Sin.F32.AnyMode.Red
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Sin.F32.P0.AnyKer
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- The whole function with the kernel `K` in the mode `m`. -/
def anySinFG (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
      F32.rndBF m (kerAt K W (crRedFM m x).1 (crRedFM m x).2)
    else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
      -F32.rndBF m (kerAt K W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)
    else
      F32.rndBF m (kerAt K W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The fast reduction of `x` with its correction (`crRedFM`), then `k` with the index at variable 0
and `t` at variable 1. -/
def anyRedIRG {Γ : List Ty} (x : Var Γ .f32) (k : Exp (.u32 :: .f64 :: .u32 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp Γ .f64 :=
  .let_ (.ext (.var x))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
  (.let_ (.mul64 (v# 2) (.f64 wMLO))
  (.let_ (.add64 (v# 1) (v# 0))
  -- [t0, p, z, kf, xd, ...]
  (.let_ (.trunc (.bits64 (v# 3)))
  -- [i0, t0, p, z, kf, xd, ...]
  (.let_ (.ite (.lt64 (.f64 wRHalf) (v# 1)) (.add64 (.sub64 (v# 3) (.f64 wROne)) (v# 2))
    (.ite (.lt64 (v# 1) (.f64 wRMHalf)) (.add64 (.sub64 (v# 3) (.f64 wRMOne)) (v# 2)) (v# 1)))
  -- [t, i0, t0, p, z, kf, xd, ...]
  (.let_ (.ite (.lt64 (.f64 wRHalf) (v# 2)) (.iadd (v# 1) (.word 1#32))
    (.ite (.lt64 (v# 2) (.f64 wRMHalf)) (.isub (v# 1) (.word 1#32)) (v# 1)))
  -- [i, t, i0, t0, p, z, kf, xd, ...]
    k)))))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crSlowIR` with the kernel `k` and
the last rounding `rndBIR`. -/
def anySlowIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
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
  (.let_ (F32.rndBIR (k.IR W _))
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg (v# 0)) (v# 0)))))))))))))))

/-- The whole program. -/
def anySinIRG (k : KerImpl) (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (F32.rndBIR (anyRedIRG (.succ (.succ .zero)) (k.IR W _)))
          (anySlowIRG k W)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

private theorem anyRedIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (anyRedIRG (Γ := [.u32, .u32, .f32]) (.succ (.succ .zero)) (k.IR W _)).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      kerAt (k.F m) W (crRedFM m x).1 (crRedFM m x).2 := by
  simp only [anyRedIRG, Exp.evalM, Env.get, k.evalM, decide_eq_true_eq]
  rfl

private theorem anySlowIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (anySlowIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2)
      else
        F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2) := by
  simp only [anySlowIRG, Exp.evalM, Env.get, F32.rndBIR_evalM, k.evalM, decide_eq_true_eq]
  rfl

/-- `mathri_sinf_p0_any` with the kernel `k`, under the name `name`. -/
def anySinFnG (k : KerImpl) (W : CRWords) (name : String) : Fn1 := ⟨name, anySinIRG k W⟩

/-- **The program in the mode `m` is the model.** -/
theorem anySinFnG_runM (m : Mode) (k : KerImpl) (W : CRWords) (name : String) (x : Binary32) :
    (anySinFnG k W name).runM m x = anySinFG m (k.F m) W x := by
  unfold anySinFnG Fn1.runM anySinIRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, anyRedIRG_evalM,
    anySlowIRG_evalM]
  unfold anySinFG
  rfl

end Mathri.Sin
