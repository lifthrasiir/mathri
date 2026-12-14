/-
The binary32 `exp2` `p0` programs, in a rounding mode `m`: the shell `e2IRGB` is `e2IRGW` with
the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes),
around the kernel with FMA (`e2FnFma`, `mathri_exp2f_p0`) or the FMA-free kernel (`e2FnB`, its
FMA-free variant). `e2FnFma_runM`, `e2FnB_runM`: the program run in `m` is the model.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.Exp2.F32.P0.Core
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The MathriIR of `e2FGW` with the last rounding `rndBIR`. -/
def e2IRGB (hi lo : Nat) (ker : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 hi))
      (.ite (.lt (v# 1) (.f32 lo)) (.flag .underflow (.f32 1) (.f32 0))
        (F32.rndBIR ker))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32)))))

theorem e2IRGB_evalM (m : Mode) (hi lo : Nat) {ker : Exp [.u32, .f32] .f64}
    {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (x : Binary32) :
    (e2IRGB hi lo ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      e2FGW hi lo (fun x => F32.rndBF m (kerF x)) x := by
  unfold e2IRGB
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, hk]
  rfl

/-- The kernel with FMA, in the context `[ux, x]`. -/
def e2KerFmaIR (W : E2Words) : Exp [.u32, .f32] .f64 :=
  .let_ (.ext (v# 1))
  (.let_ (.add64 (v# 0) (.f64 wSH))
  (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
  (.let_ (.bits64 (v# 1)) (e2CoreFmaIR W))))

/-- The binary64 kernel with FMA in the mode `m`. -/
def e2KerFmaM (m : Mode) (W : E2Words) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let s := add64M m xd (f64w wSH)
  let r := sub64M m xd (sub64M m s (f64w wSH))
  e2CoreFmaM m W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

private theorem e2KerFmaIR_evalM (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerFmaIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerFmaM m W x := by
  simp only [e2KerFmaIR, Exp.evalM, Env.get, e2CoreFmaIR_evalM]
  rfl

private theorem e2KerIR_evalM' (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program with FMA: `mathri_exp2f_p0`. -/
def e2FnFma (W : E2Words) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHi32 wLo32 (e2KerFmaIR W)⟩

/-- The FMA-free program with the same last rounding: `mathri_exp2f_p0` without FMA. -/
def e2FnB (W : E2Words) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHi32 wLo32 (e2KerIR W)⟩

/-- **The program with FMA in the mode `m` is the model.** -/
theorem e2FnFma_runM (m : Mode) (W : E2Words) (name : String) (x : Binary32) :
    (e2FnFma W name).runM m x = e2FGW wHi32 wLo32 (fun x => F32.rndBF m (e2KerFmaM m W x)) x :=
  e2IRGB_evalM m wHi32 wLo32 (e2KerFmaIR_evalM m W) x

/-- **The FMA-free program in the mode `m` is the model.** -/
theorem e2FnB_runM (m : Mode) (W : E2Words) (name : String) (x : Binary32) :
    (e2FnB W name).runM m x = e2FGW wHi32 wLo32 (fun x => F32.rndBF m (e2KerM m W x)) x :=
  e2IRGB_evalM m wHi32 wLo32 (e2KerIR_evalM' m W) x

end Mathri.Exp2
