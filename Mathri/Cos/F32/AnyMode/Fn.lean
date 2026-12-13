/-
`mathri_cosf_p0_any`: the binary64 program of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Fn`) shaped to keep
its bound in every rounding mode, without the exceptions, as `Mathri.Sin.anySinFn` for `sin`:

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → 1
    |x| < 2^20          → rndW(kernel(t, i + 64)) of the fast reduction with the index corrected
    otherwise           → rndW(kernel(t, K + 64)) of the 128-bit Payne–Hanek reduction of |x|

`anyCosFn_runM`: the program run in a mode `m` is the model `anyCosF m`.
-/
module

public import Mathri.Sin.F32.AnyMode.Fn
public import Mathri.Cos.F32.CR.Fn

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- The whole function in the mode `m`. -/
def anyCosF (m : Mode) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then
      ExecFloat.Binary.ofNatBits 0x3f800000
    else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
      F32.rndWF (crKerFM m W (crRedFM m x).1 ((crRedFM m x).2 + 64#32))
    else
      F32.rndWF (crKerFM m W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + 64#32))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crCosSlowIR` with its last
rounding on the words. -/
def anyCosSlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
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
  (.let_ (.iadd (.trunc (.shr (v# 3) 56)) (.word 64#32))
    (F32.rndWIR (crKerIR W))))))))))))))

/-- The whole program. -/
def anyCosIR (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.f32 0x3f800000)
        (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (F32.rndWIR (anyRedIR (.succ (.succ .zero))
            (.let_ (v# 1) (.let_ (.iadd (v# 1) (.word 64#32)) (crKerIR W)))))
          (anyCosSlowIR W)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

private theorem anyCosRedIR_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (anyRedIR (Γ := [.u32, .u32, .f32]) (.succ (.succ .zero))
        (.let_ (v# 1) (.let_ (.iadd (v# 1) (.word 64#32)) (crKerIR W)))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      crKerFM m W (crRedFM m x).1 ((crRedFM m x).2 + 64#32) := by
  simp only [anyRedIR, Exp.evalM, Env.get, crKerIR_evalM, decide_eq_true_eq]
  rfl

private theorem anyCosSlowIR_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (anyCosSlowIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      F32.rndWF (crKerFM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32)) := by
  simp only [anyCosSlowIR, Exp.evalM, Env.get, F32.rndWIR_evalM, crKerIR_evalM]
  rfl

/-- `mathri_cosf_p0_any`, under the name `name`. -/
def anyCosFn (W : CRWords) (name : String) : Fn1 := ⟨name, anyCosIR W⟩

/-- **The program in the mode `m` is the model.** -/
theorem anyCosFn_runM (m : Mode) (W : CRWords) (name : String) (x : Binary32) :
    (anyCosFn W name).runM m x = anyCosF m W x := by
  unfold anyCosFn Fn1.runM anyCosIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM, anyCosRedIR_evalM,
    anyCosSlowIR_evalM]
  unfold anyCosF
  rfl

end Mathri.Cos
