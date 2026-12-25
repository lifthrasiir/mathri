/-
`mathri_tanf_p0` in any rounding mode (`tfFnG`), with the kernel `k` (`Mathri.Sin.KerImpl`: with
FMA, `KerImpl.fma`, or without, `KerImpl.plain`): the program of `Mathri.Tan.F32.Fn` without
exceptions, with two changes.

* The fast reduction is `tfRedM` (`Mathri.Tan.F32.AnyMode.Red`): `xd·MK` is rounded with
  `1.5·2^30` to 22 fraction bits, and the integer `K` is rounded to nearest on the word, so the
  table index does not move to a neighbouring entry in a directed mode.
* The last rounding is `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words
  (`Mathri.F32.rndWIR`) in the other modes.

`tfFnG_runM`: the program run in the mode `m` (`Mathri.IR.Fn1.runM`) is the model `tfFGM m`, whose
binary64 operations, extension and conversions round in `m`.
-/
module

public import Mathri.Tan.F32.Fn
public import Mathri.Tan.F32.P0.Err
public import Mathri.F32.RndB
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Tan.F32.AnyMode.Red
public import Mathri.Tan.F32.P0.Paths

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The two reductions and the quotient of the kernel `K` in the mode `m`: `q ≈ tan x`. -/
def tfMainQGM (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    tfQGM m K W (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -tfQGM m K W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else tfQGM m K W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- The whole function with the kernel `K` in the mode `m`. -/
def tfFGM (m : Mode) (K : Ker7) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndBF m (tfMainQGM m K W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The quotient of the kernel `k`, with the index at variable 0 and `t` at variable 1. -/
def tfQIRG {Γ : List Ty} (k : KerImpl) (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "tan = sin/cos: the sine kernel at index idx, and at idx + 64 (a quarter period") <|
  .note (.rem "further) for the cosine.") <|
  .div64 (k.IR W _)
    (.let_ "idx" (v# 1)
      (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (k.IR W _)))

private theorem tfQIRG_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (k : KerImpl)
    (W : CRWords) (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (tfQIRG k W).evalM m pool (.cons i (.cons t ρ)) = tfQGM m (k.F m) W t i := by
  simp only [tfQIRG, Exp.evalM, Env.get, k.evalM, tfQGM]

/-- The fast path, in the context `[ax, ux, x]`, with the reduction `tfRedM`. -/
def tfFastIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  fastIRK (fun _ => tfQIRG k W)

private theorem tfFastIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (tfFastIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = tfQGM m (k.F m) W (tfRedM m x).1 (tfRedM m x).2 :=
  fastIRK_evalM m _ _ (fun _ ρ i t => tfQIRG_evalM m _ k W i t ρ) ax ux x

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`, with the kernel `k`. -/
def tfSlowIRG (k : KerImpl) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  slowIRK W true (fun _ => tfQIRG k W)

private theorem tfSlowIRG_evalM (m : Mode) (k : KerImpl) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (tfSlowIRG k W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -tfQGM m (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else
        tfQGM m (k.F m) W (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  rw [tfSlowIRG, slowIRK_evalM m W true _ _ (fun _ ρ i t => tfQIRG_evalM m _ k W i t ρ)]
  simp only [true_and]
/-- The whole program in any mode: no exceptions, the last rounding `rndBIR`. -/
def tfIRG (k : KerImpl) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "Binary32 tan in any rounding mode: NaN for NaN and infinities, x itself below") <|
  .note (.rem "2^-12, otherwise the binary64 quotient sin/cos rounded to binary32.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.note (.rem "\nBelow 2^20 the fast reduction, above it Payne-Hanek.") <|
         F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (tfFastIRG k W) (tfSlowIRG k W))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def tfFnG (k : KerImpl) (W : CRWords) (name : String) : Fn1 := ⟨name, tfIRG k W⟩

/-- **The program in the mode `m` is the model.** -/
theorem tfFnG_runM (m : Mode) (k : KerImpl) (W : CRWords) (name : String) (x : Binary32) :
    (tfFnG k W name).runM m x = tfFGM m (k.F m) W x := by
  unfold tfFnG Fn1.runM tfIRG
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq, tfFastIRG_evalM,
    tfSlowIRG_evalM]
  unfold tfFGM tfMainQGM
  rfl

end Mathri.Tan
