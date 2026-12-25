/-
The binary32 interval version `sinf_in`: the shell `F32.absInShell` around a binary64 kernel
that returns the signed value before the rounding of the correctly rounded version.

For `sin`: the kernel of `mathri_sinf_cr` on the fast reduction below `2^20`, and on the 128-bit
Payne–Hanek reduction of `|x|` from `2^20` on, negated for a negative `x` (`crSinVF`). Its tiny path
is `F32.tinyBelowF`: `[x⁻, x]` for `x > 0` and `[x, x⁺]` for `x < 0` (`sin x` lies strictly
between `x` and its neighbour towards zero), `[x, x]` at `±0`.
-/
module

public import Mathri.Sin.F32.CR.Fn
public import Mathri.F32.InShell

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (absInShellIR tinyBelowIR)
open Mathri.F32 (Ends32 endsW endsWIR exEnds exNone exWordF exWordIR exWordIR_eval k46 m63)

/-- The signed binary64 value of the kernel of `mathri_sinf_cr`, before its rounding. -/
def crSinVF (W : CRWords) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    crKerF W (crRedF x).1
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)
  else
    if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
      -crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2
    else
      crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2

/-- The fast path of `crSinVF`, in the context `[ax, ux, x]`: `crFastIR` without the rounding. -/
def crFastVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "\nFast reduction (|x| < 2^20): x*128/pi = K + t; kf = x*128/pi + 1.5*2^52.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.note (.rem "The low bits of kf hold K; the table index is K mod 256.") <|
  .let_ "i" (.trunc (.bits64 (v# 1)))
    (crKerIR W))))

/-- The 128-bit Payne–Hanek path of `crSinVF`, in the context `[ax, ux, x]`: `crSlowIR` with the
sign applied to the binary64 value. -/
def crSlowVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "\nPayne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top byte of r is the index i, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ "i" (.trunc (.shr (v# 3) 56))
  (.let_ "y" (crKerIR W)
    (.note (.rem "The reduction used |x|; sine is odd.") <|
    .ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

/-- `crSinVF`, in the context `[ax, ux, x]`. -/
def crSinVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "The kernel's value in double, with the sign of x, before any rounding.") <|
  .ite (.lt (.abs (v# 2)) (.f32 0x49800000)) (crFastVIR W) (crSlowVIR W)

theorem crSinVIR_eval (W : CRWords) (x : Binary32) :
    (crSinVIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = crSinVF W x := by
  simp only [crSinVIR, crFastVIR, crSlowVIR, Exp.evalP, Env.get, crKerIR_eval, decide_eq_true_eq]
  rfl

/-- The program of `sinf_in` around the words `W`. -/
def sinInFn (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, absInShellIR true tinyBelowIR (crSinVIR W) ex H⟩

end Mathri.Sin
