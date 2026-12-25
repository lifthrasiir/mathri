/-
`mathri_cosf_p0_any`: the binary64 program of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Fn`) shaped to keep
its bound in every rounding mode, without the exceptions, with the kernel `k`
(`Mathri.Sin.KerImpl`: with FMA or without), as `Mathri.Sin.anySinFnG` for `sin`:

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → 1
    |x| < 2^20          → rndB(kernel(t, i + 64)) of the fast reduction `Mathri.Sin.crRedNM`
    otherwise           → rndB(kernel(t, K + 64)) of the 128-bit Payne–Hanek reduction of |x|

`rndB` is `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the other modes.
`anyCosFnG_runM`: the program run in a mode `m` is the model `anyCosFG m`.
-/
module

public import Mathri.Sin.F32.P0.AnyFn
import Mathri.Cos.F32.CR.Fn

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- The whole function with the kernel `K` in the mode `m`. -/
noncomputable def anyCosFG (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then
      ExecFloat.Binary.ofNatBits 0x3f800000
    else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
      F32.rndBF m (kerAt K W (crRedNM m x).1 ((crRedNM m x).2 + 64#32))
    else
      F32.rndBF m (kerAt K W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + 64#32))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crCosSlowIR` with the kernel `k`
and the last rounding `rndBIR`. -/
def anyCosSlowIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem
      "Payne-Hanek reduction: x*128/pi mod 256 from the mantissa m of x and a window of the \
          bits\nof 128/pi chosen by the exponent field b") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem
      "\nThe product of m and the 128-bit window, one 32-bit limb at a time with carries") <|
   .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem
      "\nRound to the nearest multiple of pi/128: the index is in the top 8 bits of r, rem is \
          the signed fraction below it") <|
   .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem
      "t = the fraction as a double: a high part that converts exactly, plus the next bits") <|
   .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.note (.rem "\ni = K + 64 (cos x = sin(x + pi/2)); the kernel, then the rounding to \
      binary32") <|
   .let_ "i" (.iadd (.trunc (.shr (v# 3) 56)) (.word 64#32))
    (F32.rndBIR (k.IR W _))))))))))))))

/-- The whole program. -/
def anyCosIRG (k : KerImpl) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem
      "cos(x) in binary32, computed in binary64 so that the bound holds in every rounding \
          mode.\ncos is even; ax is the word of |x|.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem
          "\nNaN and infinities give NaN; below 2^-12 the result is 1;\nbelow 2^20 the fast \
              reduction, else Payne-Hanek") <|
       .ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.f32 0x3f800000)
        (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (anyRedIRG (.succ (.succ .zero))
            (fun _ => .let_ "i" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (k.IR W _))))
          (anyCosSlowIRG k W)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

private theorem anyCosRedIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (anyRedIRG (Γ := [.u32, .u32, .f32]) (.succ (.succ .zero))
        (fun _ => .let_ "i" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (k.IR W _)))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      F32.rndBF m (kerAt (k.F m) W (crRedNM m x).1 ((crRedNM m x).2 + 64#32)) := by
  simp only [anyRedIRG, Exp.evalM, Env.get, k.evalM, F32.rnTestIR_evalM, F32.rndWIR_evalM,
    F32.rndBF]
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [crRedNM, hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

private theorem anyCosSlowIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (anyCosSlowIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      F32.rndBF m (kerAt (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32)) := by
  simp only [anyCosSlowIRG, Exp.evalM, Env.get, F32.rndBIR_evalM, k.evalM]
  rfl

/-- `mathri_cosf_p0_any` with the kernel `k`, under the name `name`. -/
def anyCosFnG (k : KerImpl) (W : CRWords) (name : String) : Fn1 := ⟨name, anyCosIRG k W⟩

/-- **The program in the mode `m` is the model.** -/
theorem anyCosFnG_runM (m : Mode) (k : KerImpl) (W : CRWords) (name : String) (x : Binary32) :
    (anyCosFnG k W name).runM m x = anyCosFG m (k.F m) W x := by
  unfold anyCosFnG Fn1.runM anyCosIRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, anyCosRedIRG_evalM,
    anyCosSlowIRG_evalM]
  unfold anyCosFG
  rfl

end Mathri.Cos
