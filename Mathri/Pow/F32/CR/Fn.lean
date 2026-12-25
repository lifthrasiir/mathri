/-
The tail of the correctly rounded binary32 powers: Ziv's test on `E`, then the accurate path.

    lo = RN32(E·(1 - 2^-40)),  hi = RN32(E·(1 + 2^-40))      (products in binary64)
    lo = hi        → hi
    otherwise      → powf_accurate((double)|x|, yd)          (`Mathri.Pow.pfAccIR`)
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Pow.F32.CR.LinAcc
public import Mathri.Pow.F32.CR.Ziv

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Log2 (L64AccData)
open Mathri.Exp2 (A64Data)

/-- The words of the accurate path's arguments: `(double)|x|` and `yd`. -/
def pfEnv (ax : BitVec 32) (yd : Binary64) : Env [.u64, .u64] :=
  .cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd)) .nil)

/-- The correctly rounded tail (the accurate path as its program computes it). -/
def pwTailCR (DL : L64AccData) (DE : A64Data) (e yd : Binary64) (ax : BitVec 32) : BitVec 32 :=
  let lo := wordOf (rndF (e * f64w wPlo))
  let hi := wordOf (rndF (e * f64w wPhi))
  if decide (hi = lo) then hi
  else (pfAccIR DL DE [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (pfEnv ax yd)

/-- The correctly rounded tail, in the context `[E, yd, ax, …]`. -/
def pwTailCRIR (DL : L64AccData) (DE : A64Data) {Γ : List Ty} : Exp (PwTailCtx Γ) .u32 :=
  -- lo: [E, yd, ax, …]
  .note (.rem "Ziv test: E is within 2^-41 of |x|^y; round E*(1 - 2^-40) and E*(1 + 2^-40).") <|
  .let_ "lo" (.bits (.rnd (.mul64 (v# 0) (.f64 wPlo))))
  -- hi: [lo, E, yd, ax, …]
  (.let_ "hi" (.bits (.rnd (.mul64 (v# 1) (.f64 wPhi))))
  -- [hi, lo, E, yd, ax, …]
  (.note (.rem "If both round alike that is the result; else take the accurate path.") <|
  .ite (.eq (v# 0) (v# 1)) (v# 0)
    (pfAccCall DL DE (.bits64 (.ext (.ofBits (v# 4)))) (.bits64 (v# 3)))))

theorem pwTailCR_ok (DL : L64AccData) (DE : A64Data) :
    PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) (pwTailCRIR DL DE) (pwTailCR DL DE) := by
  intro Γ' e yd ax ρ
  rfl

end Mathri.Pow
