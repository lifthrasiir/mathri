/-
The FMA-free `mathri_tanf_p0` in any rounding mode (`nfFn`): the program of
`Mathri.Tan.F32.P0.Fn` (`Mathri.Tan.fastIRK`, `slowIRK`: the reductions `tfRedM` below `2^20` and Payne–Hanek above, the last
rounding `Mathri.F32.rndBIR`) with the table-free kernel of `Mathri.Tan.nfQIR` in place of the
quotient of the `sinf_cr` table kernel. Only the Payne–Hanek tables of the words `W` are read.

`nfFn_runM`: the program run in the mode `m` (`Mathri.IR.Fn1.runM`) is the model `nfFM m`.
-/
module

public import Mathri.Tan.F32.P0.NoFma.Kernel
public import Mathri.Tan.F32.P0.Paths
public import Mathri.F32.RndB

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
  fastIRK (fun _ => nfQIR P)

private theorem nfFastIR_evalM (m : Mode) (P : NFPoly) (ax ux : BitVec 32) (x : Binary32) :
    (nfFastIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = nfQM m P (tfRedM m x).1 (tfRedM m x).2 :=
  fastIRK_evalM m _ _ (fun _ ρ i t => nfQIR_evalM m _ P i t ρ) ax ux x

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`, with the kernel `nfQIR`. -/
def nfSlowIR (P : NFPoly) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  slowIRK W true (fun _ => nfQIR P)

private theorem nfSlowIR_evalM (m : Mode) (P : NFPoly) (W : CRWords) (ax ux : BitVec 32)
    (x : Binary32) :
    (nfSlowIR P W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else
        nfQM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  rw [nfSlowIR, slowIRK_evalM m W true _ _ (fun _ ρ i t => nfQIR_evalM m _ P i t ρ)]
  simp only [true_and]
/-- The whole program in any mode: no exceptions, the last rounding `rndBIR`. -/
def nfIR (P : NFPoly) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "Binary32 tan in any rounding mode, without FMA or kernel tables: NaN for NaN and") <|
  .note (.rem "infinities, x itself below 2^-12, otherwise a binary64 quotient rounded to") <|
  .note (.rem "binary32.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.note (.rem "\nBelow 2^20 the fast reduction, above it Payne-Hanek.") <|
         F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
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
