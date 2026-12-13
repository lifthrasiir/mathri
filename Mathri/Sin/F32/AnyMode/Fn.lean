/-
`mathri_sinf_p0_any`: the binary64 program of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Fn`) shaped to keep
its bound in every rounding mode, without the exceptions:

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → x
    |x| < 2^20          → rndW(kernel(t, i)) of the fast reduction with the index corrected (`crRedFM`)
    otherwise           → ±rndW(kernel(t, K mod 256)) of the 128-bit Payne–Hanek reduction of |x|

`rndW` is the binary64 to binary32 rounding on the words (`Mathri.F32.rndWIR`), the same in every mode.
`anySinFn_runM`: the program run in a mode `m` is the model `anySinF m`.
-/
module

public import Mathri.Sin.F32.AnyMode.Red
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.F32.RndW

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- The whole function in the mode `m`. -/
def anySinF (m : Mode) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
      F32.rndWF (crKerFM m W (crRedFM m x).1 (crRedFM m x).2)
    else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
      -F32.rndWF (crKerFM m W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)
    else
      F32.rndWF (crKerFM m W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

theorem crKerIR_evalM (m : Mode) {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalM m pool (.cons i (.cons t ρ)) = crKerFM m W t i := by
  simp only [crKerIR, Exp.evalM, Env.get, crKerFM, crKFM]

/-- The fast reduction of `x` with its correction (`crRedFM`), then `k` with the index at variable 0
and `t` at variable 1. -/
def anyRedIR {Γ : List Ty} (x : Var Γ .f32) (k : Exp (.u32 :: .f64 :: .u32 :: .f64 :: .f64 ::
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

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crSlowIR` with its last rounding
on the words. -/
def anySlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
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
  (.let_ (F32.rndWIR (crKerIR W))
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg (v# 0)) (v# 0)))))))))))))))

/-- The whole program. -/
def anySinIR (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (F32.rndWIR (anyRedIR (.succ (.succ .zero)) (crKerIR W)))
          (anySlowIR W)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

private theorem anyRedIR_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (anyRedIR (Γ := [.u32, .u32, .f32]) (.succ (.succ .zero)) (crKerIR W)).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      crKerFM m W (crRedFM m x).1 (crRedFM m x).2 := by
  simp only [anyRedIR, Exp.evalM, Env.get, crKerIR_evalM, decide_eq_true_eq]
  rfl

private theorem anySlowIR_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (anySlowIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -F32.rndWF (crKerFM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2)
      else
        F32.rndWF (crKerFM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2) := by
  simp only [anySlowIR, Exp.evalM, Env.get, F32.rndWIR_evalM, crKerIR_evalM, decide_eq_true_eq]
  rfl

/-- `mathri_sinf_p0_any`, under the name `name`. -/
def anySinFn (W : CRWords) (name : String) : Fn1 := ⟨name, anySinIR W⟩

/-- **The program in the mode `m` is the model.** -/
theorem anySinFn_runM (m : Mode) (W : CRWords) (name : String) (x : Binary32) :
    (anySinFn W name).runM m x = anySinF m W x := by
  unfold anySinFn Fn1.runM anySinIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM, anyRedIR_evalM,
    anySlowIR_evalM]
  unfold anySinF
  rfl

end Mathri.Sin
