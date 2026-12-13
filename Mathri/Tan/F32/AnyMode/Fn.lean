/-
`mathri_tanf_p0` in any rounding mode (`tfFnW`): the program of `Mathri.Tan.F32.Fn` without
exceptions, with two changes.

* The fast reduction is `tfRedM` (`Mathri.Tan.F32.AnyMode.Red`): `xd·MK` is rounded with
  `1.5·2^30` to 22 fraction bits, and the integer `K` is rounded to nearest on the word, so the
  table index does not move to a neighbouring entry in a directed mode.
* The last rounding is on the words (`Mathri.F32.rndWIR`), mode-independent.

`tfFnW_runM`: the program run in the mode `m` (`Mathri.IR.Fn1.runM`) is the model `tfFW m`, whose
binary64 operations, extension and conversions round in `m`.
-/
module

public import Mathri.Tan.F32.Fn
public import Mathri.Tan.F32.AnyMode.Err
public import Mathri.F32.RndW
public import Mathri.Sin.F32.AnyMode.Slow

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The two reductions and the quotient in the mode `m`: `q ≈ tan x`. -/
def tfMainQM (m : Mode) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    tfQM m W (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -tfQM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else tfQM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- The whole function in the mode `m`. -/
def tfFW (m : Mode) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndWF (tfMainQM m W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

private theorem crKerIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalM m pool (.cons i (.cons t ρ)) = crKerFM m W t i := by
  simp only [crKerIR, Exp.evalM, Env.get, crKerFM, crKFM]

private theorem tfQIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (tfQIR W).evalM m pool (.cons i (.cons t ρ)) = tfQM m W t i := by
  simp only [tfQIR, Exp.evalM, Env.get, crKerIR_evalM, tfQM]

/-- The fast path, in the context `[ax, ux, x]`, with the reduction `tfRedM`. -/
def tfFastIRW (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.ext (v# 2))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC30))
  (.let_ (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI)) (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
    (.mul64 (v# 2) (.f64 wMLO)))
  (.let_ (.trunc (v# 1))
    (tfQIR W)))))

private theorem tfFastIRW_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (tfFastIRW W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = tfQM m W (tfRedM m x).1 (tfRedM m x).2 := by
  simp only [tfFastIRW, Exp.evalM, Env.get, tfQIR_evalM]
  rfl

private theorem tfSlowIR_evalM (m : Mode) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (tfSlowIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -tfQM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else tfQM m W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  simp only [tfSlowIR, Exp.evalM, Env.get, tfQIR_evalM, decide_eq_true_eq]
  rfl

/-- The whole program in any mode: no exceptions, the last rounding on the words. -/
def tfIRW (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (F32.rndWIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (tfFastIRW W) (tfSlowIR W))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def tfFnW (W : CRWords) (name : String) : Fn1 := ⟨name, tfIRW W⟩

/-- **The program in the mode `m` is the model.** -/
theorem tfFnW_runM (m : Mode) (W : CRWords) (name : String) (x : Binary32) :
    (tfFnW W name).runM m x = tfFW m W x := by
  unfold tfFnW Fn1.runM tfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq, tfFastIRW_evalM,
    tfSlowIR_evalM]
  unfold tfFW tfMainQM
  rfl

end Mathri.Tan
