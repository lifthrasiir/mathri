/-
The kernel of the binary32 `invgd` (`mathri_invgdf_p0`) as MathriIR and its model, on `a = |x| < π/2`,
in binary64 without FMA:

    a ≤ 2^-12        a
    otherwise        t = |tan x|, by the reduction and the table of `mathri_tanf_p0`
                     arsinh t = log(1 + (t + t²/(1 + √(1 + t²)))), the kernel of `asinhf`
-/
module

public import Mathri.Special.Gd.F32.P0.Fn
public import Mathri.Tan.F32.P0.Fn
public import Mathri.Sin.F32.CR.Gen
import all Mathri.Tan.F32.P0.Fn
import all Mathri.Asinh.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Special.Invgd

open Mathri.IR Mathri.F64 Mathri.Special.Gd Mathri.Tan Mathri.Sin FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `tan x`, signed. -/
noncomputable def tanK (x : Binary32) : Binary64 :=
  tfQGM .nearest (KerImpl.plain.F .nearest) Mathri.Sin.F32.CR.Gen.W (tfRedM .nearest x).1
    (tfRedM .nearest x).2

/-- `|t|`. -/
noncomputable def magK (t : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat

/-- `arsinh t` for `t ≥ 0`. -/
noncomputable def ashK (t : Binary64) : Binary64 :=
  lpK (ExecFloat.Binary.add t (ExecFloat.Binary.div (ExecFloat.Binary.mul t t .nearest)
    (ExecFloat.Binary.add (f64w Mathri.Special.Gd.wOne) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.add (f64w Mathri.Special.Gd.wOne) (ExecFloat.Binary.mul t t .nearest) .nearest)
      .nearest) .nearest) .nearest) .nearest)

/-- `arsinh(tan a)`, on `x`. -/
noncomputable def igK (x : Binary32) : Binary64 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800001#32).toNat then
    absK (wordOf x &&& 0x7fffffff#32)
  else ashK (magK (tanK x))

/-- `ashK`, on the binary64 on top of the context. -/
def ashIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0))
  (.let_ "" (.add64 (v# 1) (.div64 (v# 0) (.add64 (.f64 Mathri.Special.Gd.wOne)
    (.sqrt64 (.add64 (.f64 Mathri.Special.Gd.wOne) (v# 0))))))
    (Mathri.Asinh.lpIR Mathri.Log2.F64.Data.W))

/-- `igK`, on `[ax, ux, x]`. -/
def igKIR : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.ult (v# 0) (.word 0x39800001#32)) (.ext (.ofBits (v# 0)))
    (.let_ "" (tfFastIRG .plain Mathri.Sin.F32.CR.Gen.W)
      (.let_ "" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) ashIR))

private theorem ashIR_evalM {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    ashIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = ashK t := by
  unfold ashIR ashK lpK
  simp only [Exp.evalM, Env.get, Mathri.Asinh.lpIR_evalM]

theorem igKIR_evalM (x : Binary32) :
    igKIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf x) (.cons x .nil))) = igK x := by
  unfold igKIR igK
  simp only [Exp.evalM, Env.get, tfFastIRG_evalM, ashIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Special.Invgd
