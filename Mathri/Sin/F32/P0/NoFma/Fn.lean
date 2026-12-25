/-
The FMA-free SPMD programs of `sinf` (`nsFn`) and `cosf` (`ncFn`) in any rounding mode: the paths of
the FMA-free `mathri_tanf_p0` (`Mathri.Tan.fastIRK`, `slowIRK`: the reduction `tfRedM` below `2^20`,
the 128-bit Payne–Hanek reduction of `|x|` above) with the kernel `nsKIR` at the index `i` (`sin`) or
`i + 64` (`cos`), and the last rounding `Mathri.F32.rndBIR`. Below `2^-12` they return `x` and `1`.
Only the Payne–Hanek tables of the words `W` are read.

`nsFn_runM`, `ncFn_runM`: the programs run in the mode `m` are the models `nsFM m`, `ncFM m`.
-/
module

public import Mathri.Sin.F32.P0.NoFma.Kernel
public import Mathri.Tan.F32.P0.Paths
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Tan

/-! ## The Lean models -/

/-- The two reductions and the kernel in the mode `m`: `r ≈ sin x`. -/
def nsMainM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    nsKM m P (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -nsKM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else nsKM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- `sinf` in the mode `m`. -/
def nsFM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndBF m (nsMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The two reductions and the kernel at `i + 64` in the mode `m`: `r ≈ cos x`. -/
def ncMainM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    nsKM m P (tfRedM m x).1 ((tfRedM m x).2 + 64#32)
  else nsKM m P (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 ((crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32)

/-- `cosf` in the mode `m`. -/
def ncFM (m : Mode) (P : NFPoly) (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then
      ExecFloat.Binary.ofNatBits 0x3f800000
    else F32.rndBF m (ncMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The programs -/

/-- `sinf` in any mode: no exceptions, the last rounding `rndBIR`. -/
def nsIR (P : NFPoly) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "sinf without FMA, in any rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.note (.rem "Below 2^20 the fast reduction, else Payne-Hanek; then round to float.") <|
        F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (fastIRK (fun _ => nsKIR P)) (slowIRK W true (fun _ => nsKIR P)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The `sinf` function an instance names. -/
def nsFn (P : NFPoly) (W : CRWords) (name : String) : Fn1 := ⟨name, nsIR P W⟩

/-- **The `sinf` program in the mode `m` is the model.** -/
theorem nsFn_runM (m : Mode) (P : NFPoly) (W : CRWords) (name : String) (x : Binary32) :
    (nsFn P W name).runM m x = nsFM m P W x := by
  unfold nsFn Fn1.runM nsIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    fastIRK_evalM m _ _ (fun _ ρ i t => nsKIR_evalM m _ P i t ρ),
    slowIRK_evalM m W true _ _ (fun _ ρ i t => nsKIR_evalM m _ P i t ρ), true_and]
  unfold nsFM nsMainM
  rfl

/-- `cosf` in any mode: no exceptions, the last rounding `rndBIR`. -/
def ncIR (P : NFPoly) (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "cosf without FMA, in any rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.f32 0x3f800000)
        (.note (.rem "Below 2^20 the fast reduction, else Payne-Hanek; then round to float.") <|
        F32.rndBIR (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (fastIRK (fun _ => ncKIR P)) (slowIRK W false (fun _ => ncKIR P)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The `cosf` function an instance names. -/
def ncFn (P : NFPoly) (W : CRWords) (name : String) : Fn1 := ⟨name, ncIR P W⟩

/-- **The `cosf` program in the mode `m` is the model.** -/
theorem ncFn_runM (m : Mode) (P : NFPoly) (W : CRWords) (name : String) (x : Binary32) :
    (ncFn P W name).runM m x = ncFM m P W x := by
  unfold ncFn Fn1.runM ncIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    fastIRK_evalM m _ _ (fun _ ρ i t => ncKIR_evalM m _ P i t ρ),
    slowIRK_evalM m W false _ _ (fun _ ρ i t => ncKIR_evalM m _ P i t ρ), Bool.false_eq_true,
    false_and, ite_false]
  unfold ncFM ncMainM
  rfl

end Mathri.Sin
