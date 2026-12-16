/-
The FMA-free `mathri_tanf_p0` in any rounding mode (`nfFn`): the program of
`Mathri.Tan.F32.P0.Fn` (the reductions `tfRedM` below `2^20` and Payne–Hanek above, the last
rounding `Mathri.F32.rndBIR`) with the table-free kernel of `Mathri.Tan.nfQIR` in place of the
quotient of the `sinf_cr` table kernel. Only the Payne–Hanek tables of the words `W` are read.

`nfFn_runM`: the program run in the mode `m` (`Mathri.IR.Fn1.runM`) is the model `nfFM m`.
-/
module

public import Mathri.Tan.F32.P0.NoFma.Kernel
public import Mathri.Tan.F32.P0.Fn

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The two reductions and the kernel's quotient in the mode `m`: `q ≈ tan x`. -/
def nfMainQM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    nfQM m P (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- The whole function in the mode `m`. -/
def nfFM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndBF m (nfMainQM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The fast path, in the context `[ax, ux, x]`, with the reduction `tfRedM`. -/
def nfFastIR (P : NFPoly) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.ext (v# 2))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC30))
  (.let_ (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI)) (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
    (.mul64 (v# 2) (.f64 wMLO)))
  (.let_ (.trunc (v# 1))
    (nfQIR P)))))

private theorem nfFastIR_evalM (m : Mode) (P : NFPoly) (ax ux : BitVec 32) (x : Binary32) :
    (nfFastIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = nfQM m P (tfRedM m x).1 (tfRedM m x).2 := by
  simp only [nfFastIR, Exp.evalM, Env.get, nfQIR_evalM]
  rfl

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]` (`Mathri.Tan.tfSlowIRG` with the
kernel `nfQIR`). -/
def nfSlowIR (P : NFPoly) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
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
  (.let_ (nfQIR P)
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

private theorem nfSlowIR_evalM (m : Mode) (P : NFPoly) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (nfSlowIR P W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else
        nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  simp only [nfSlowIR, Exp.evalM, Env.get, nfQIR_evalM, decide_eq_true_eq]
  rfl

/-- The whole program in any mode: no exceptions, the last rounding `rndBIR`. -/
def nfIR (P : NFPoly) (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (nfFastIR P) (nfSlowIR P W))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def nfFn (P : NFPoly) (W : CRWords) (name : String) : Fn1 := ⟨name, nfIR P W⟩

/-- **The program in the mode `m` is the model.** -/
theorem nfFn_runM (m : Mode) (P : NFPoly) (W : CRWords) (name : String) (x : Binary32) :
    (nfFn P W name).runM m x = nfFM m P W x := by
  unfold nfFn Fn1.runM nfIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq, nfFastIR_evalM,
    nfSlowIR_evalM]
  unfold nfFM nfMainQM
  rfl

end Mathri.Tan
