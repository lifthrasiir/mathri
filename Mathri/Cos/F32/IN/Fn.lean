/-
`cosf_in` as a MathriIR program: the kernel of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Fn`) without its
rounding, in the interval shell of `Mathri.Sin.F32.IN.Fn`. Its tiny path is `[1⁻, 1]`
(`cos x` lies strictly between `1 - 2^-24` and `1`), `[1, 1]` at `±0`.
-/
module

public import Mathri.Cos.F32.CR.Fn
public import Mathri.F32.InShell

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (absInShellIR)
open Mathri.F32 (Ends32 endsW endsWIR)

/-- The tiny path of `cos`: `[1, 1]` at `±0`, `[1⁻, 1]` otherwise. -/
def cosTinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
  else endsW 0x3f7fffff#32 0x3f800000#32

/-- `cosTinyF`, in the context `[ax, ux, x]`. -/
def cosTinyIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
    (endsWIR 0x3f7fffff#32 0x3f800000#32)

theorem cosTinyIR_eval (ux : BitVec 32) (x : Binary32) :
    cosTinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = cosTinyF ux := by
  simp only [cosTinyIR, cosTinyF, endsWIR, Exp.evalP, Env.get, decide_eq_true_eq, endsW]

/-- The binary64 value of the kernel of `mathri_cosf_cr`, before its rounding. -/
def crCosVF (W : CRWords) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    crKerF W (crRedF x).1
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32 + 64#32)
  else
    crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      ((crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + 64#32)

/-- The fast path of `crCosVF`, in the context `[ax, ux, x]`: `crCosFastIR` without the rounding. -/
def crCosFastVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem
      "Fast reduction: x*128/pi = K + t. Adding C = 1.5*2^52 rounds x*128/pi to the integer \
          K,\nwhich sits in the low bits of kf.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.note (.rem "t = (x*MHI - K) + x*MLO, where x*MHI and the subtraction are exact") <|
   .let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.note (.rem "\ni = K + 64: the kernel of sin at a quarter turn further is that of cos") <|
   .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 64#32))
    (crKerIR W))))

/-- The 128-bit Payne–Hanek path of `crCosVF`, in the context `[ax, ux, x]`: `crCosSlowIR` without
the rounding. -/
def crCosSlowVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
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
  (.let_ "i" (.iadd (.trunc (.shr (v# 3) 56)) (.word 64#32))
    (crKerIR W)))))))))))))

/-- `crCosVF`, in the context `[ax, ux, x]`. -/
def crCosVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Below 2^20 the fast reduction is accurate enough, else Payne-Hanek") <|
  .ite (.lt (.abs (v# 2)) (.f32 0x49800000)) (crCosFastVIR W) (crCosSlowVIR W)

theorem crCosVIR_eval (W : CRWords) (x : Binary32) :
    (crCosVIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = crCosVF W x := by
  simp only [crCosVIR, crCosFastVIR, crCosSlowVIR, Exp.evalP, Env.get, crKerIR_eval,
    decide_eq_true_eq]
  rfl

/-- The program of `cosf_in` around the words `W`. -/
def cosInFn (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, absInShellIR false cosTinyIR (crCosVIR W) ex H⟩

end Mathri.Cos
