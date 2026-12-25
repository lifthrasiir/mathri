/-
`mathri_sinf_p0_any`: the binary64 program of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Fn`) shaped to keep
its bound in every rounding mode, without the exceptions, with the kernel `k` (`KerImpl`: with FMA,
`KerImpl.fma`, or without, `KerImpl.plain`):

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → x
    |x| < 2^20          → rndB(kernel(t, i)) of the fast reduction (`crRedNM`, as
                          `Mathri.Tan.tfRedNM`): in round-to-nearest that of `mathri_sinf_cr`
                          (`Mathri.Tan.crRedSM`), in the other modes that of `mathri_tanf_p0`
                          (`Mathri.Tan.tfRedM`), which rounds the index to nearest on the word
    otherwise           → ±rndB(kernel(t, K mod 256)) of the 128-bit Payne–Hanek reduction of |x|

`rndB` is the binary64 to binary32 rounding `Mathri.F32.rndBIR`: the conversion in
round-to-nearest, on the words (`Mathri.F32.rndWIR`) in the other modes.
`anySinFnG_runM`: the program run in a mode `m` is the model `anySinFG m`.
-/
module

public import Mathri.Tan.F32.AnyMode.RedN
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Sin.F32.P0.AnyKer
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- The fast reduction in the mode `m`: the shift of `mathri_sinf_cr` in round-to-nearest, the
integer rounding of `mathri_tanf_p0` in the other modes. -/
noncomputable def crRedNM (m : Mode) (x : Binary32) : Binary64 × BitVec 32 :=
  if m = .nearest then Tan.crRedSM m x else Tan.tfRedM m x

/-- The whole function with the kernel `K` in the mode `m`. -/
noncomputable def anySinFG (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
      F32.rndBF m (kerAt K W (crRedNM m x).1 (crRedNM m x).2)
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

/-- The fast reduction of `x` (`crRedNM`), then `k` with the index at variable 0 and `t` at variable
1, then the last rounding (`Mathri.F32.rndBF`): the test of the mode (`Mathri.F32.rnTestIR`) picks
the integer rounding of `mathri_tanf_p0` and the rounding on the words outside round-to-nearest,
the shift of `mathri_sinf_cr` and the conversion in it, each arm with its own copy of `k`. In
round-to-nearest the branch is always predicted, the shift is 11 cycles shorter on the M4, and one
test serves both the reduction and the rounding. -/
def anyRedIRG {Γ : List Ty} (x : Var Γ .f32)
    (k : (Δ : List Ty) → Exp (.u32 :: .f64 :: Δ) .f64) : Exp Γ .f32 :=
  .note (.rem "\nFast reduction (2^-12 <= |x| < 2^20): x*128/pi = K + t, then the kernel.") <|
  .let_ "xd" (.ext (.var x))
  (.note (.rem "One test of the mode picks both the reduction and the last rounding.") <|
  .ite F32.rnTestIR
    -- [xd, ...]: kf, n, t, i
    (.note (.rem "Any mode: K is rounded to nearest on the bits of kf = x*128/pi + 1.5*2^30.") <|
    .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 Tan.wC30))
    (.let_ "n"
      (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
    (.let_ "t" (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI))
        (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
      (.mul64 (v# 2) (.f64 wMLO)))
    (.let_ "i" (.trunc (v# 1))
      (F32.rndWIR (k _))))))
    -- [xd, ...]: kf, t, i
    (.note (.rem "Round-to-nearest: kf = x*128/pi + 1.5*2^52 holds K in its low bits.") <|
    .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
    (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
      (.mul64 (v# 1) (.f64 wMLO)))
    (.let_ "i" (.trunc (.bits64 (v# 1)))
      (.rnd (k _))))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crSlowIR` with the kernel `k` and
the last rounding `rndBIR`. -/
def anySlowIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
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
  (.let_ "y" (F32.rndBIR (k.IR W _))
    (.note (.rem "The reduction used |x|; sine is odd.") <|
    .ite (.lt (v# 16)
        (.f32 0))
      (.neg (v# 0)) (v# 0)))))))))))))))

/-- The whole program. -/
def anySinIRG (k : KerImpl) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "sinf within the faithful bound in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem "|x| < 2^-12 gives x.") <|
      .ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (anyRedIRG (.succ (.succ .zero)) (k.IR W))
          (anySlowIRG k W)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

private theorem anyRedIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (anyRedIRG (Γ := [.u32, .u32, .f32]) (.succ (.succ .zero)) (k.IR W)).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      F32.rndBF m (kerAt (k.F m) W (crRedNM m x).1 (crRedNM m x).2) := by
  simp only [anyRedIRG, Exp.evalM, Env.get, k.evalM, F32.rnTestIR_evalM, F32.rndWIR_evalM,
    F32.rndBF]
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [crRedNM, hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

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
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, anyRedIRG_evalM,
    anySlowIRG_evalM]
  unfold anySinFG
  rfl

end Mathri.Sin
