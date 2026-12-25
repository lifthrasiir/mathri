/-
The kernels of the binary32 `gd` and `logcosh` (`mathri_gdf_p0`, `mathri_logcoshf_p0`) as MathriIR and
their models, on `a = |x|`, in binary64 without FMA. `s ≈ sinh a` is the kernel of `sinhf`
(`Mathri.Sinh.sinhKerM`), which is relatively accurate for every `a > 0`.

    gd a = atan(sinh a):
        a ≤ 2^-12        a
        a < 32           s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)         the core of `atanf`
        otherwise        π/2

    log(cosh a) = log(1 + sinh² a)/2,  u = s·s:
        a < 32           u < 2^-13: u·(1/2 - u/4);  otherwise log(1 + u)/2, the kernel of `asinhf`
        otherwise        a - log 2
-/
module

public import Mathri.Special.Gd.F32.P0.Shell
public import Mathri.Sinh.F32.AnyMode.Fn
public import Mathri.Sinh.F32.Inst
public import Mathri.Atan.F32.AnyMode.Fn
public import Mathri.Atan.F32.Data
public import Mathri.Asinh.F32.AnyMode.Fn
public import Mathri.Log2.F64.Data
import all Mathri.Sinh.F32.AnyMode.Fn
import all Mathri.Atan.F32.AnyMode.Fn
import all Mathri.Asinh.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `1`, `π/2`, `1/2`, `1/4` and `log 2` as binary64 words. -/
def wOne : Nat := 0x3ff0000000000000
def wPI2 : Nat := 0x3ff921fb54442d18
def wHalf : Nat := 0x3fe0000000000000
def wQuart : Nat := 0x3fd0000000000000
def wLn2 : Nat := 0x3fe62e42fefa39ef

/-- `sinh a` on the word of `a`. -/
noncomputable def shK (ax : BitVec 32) : Binary64 :=
  Mathri.Sinh.sinhKerM .nearest Mathri.Sinh.F32.Inst.S ax

/-- `atan q` for `q ∈ [0, 1]`. -/
noncomputable def atK (q : Binary64) : Binary64 :=
  Mathri.Atan.atKM .nearest Mathri.Atan.F32.Data.W q

/-- `log(1 + u)`. -/
noncomputable def lpK (u : Binary64) : Binary64 :=
  Mathri.Asinh.lpM .nearest Mathri.Log2.F64.Data.W u

/-- `|x|` in binary64. -/
noncomputable def absK (ax : BitVec 32) : Binary64 :=
  extM .nearest (ExecFloat.Binary.ofNatBits ax.toNat)

/-- `gd a` on the word of `a`. -/
noncomputable def gdK (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x39800001#32).toNat then absK ax
  else if ax.toNat < (0x42000000#32).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shK ax))).toNat <
        (0x3ff0000000000001#64).toNat then atK (shK ax)
    else sub64M .nearest (f64w wPI2) (atK (div64M .nearest (f64w wOne) (shK ax)))
  else f64w wPI2

/-- `log(cosh a)` on the word of `a`. -/
noncomputable def lcK (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x42000000#32).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mul64M .nearest (shK ax) (shK ax)))).toNat <
        (0x3f20000000000000#64).toNat then
      mul64M .nearest (mul64M .nearest (shK ax) (shK ax)) (sub64M .nearest (f64w wHalf)
        (mul64M .nearest (mul64M .nearest (shK ax) (shK ax)) (f64w wQuart)))
    else mul64M .nearest (lpK (mul64M .nearest (shK ax) (shK ax))) (f64w wHalf)
  else sub64M .nearest (absK ax) (f64w wLn2)

/-! ## The programs -/

/-- `gdK`, on `[ax, …]`. -/
def gdKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word 0x39800001#32)) (.ext (.ofBits (v# 0)))
  (.ite (.ult (v# 0) (.word 0x42000000#32))
    (.let_ "" (Mathri.Sinh.sinhKerIR Mathri.Sinh.F32.Inst.S)
      (.ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
        (Mathri.Atan.atKIR Mathri.Atan.F32.Data.W)
        (.sub64 (.f64 wPI2)
          (.let_ "" (.div64 (.f64 wOne) (v# 0)) (Mathri.Atan.atKIR Mathri.Atan.F32.Data.W)))))
    (.f64 wPI2))

/-- `lcK`, on `[ax, …]`. -/
def lcKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word 0x42000000#32))
    (.let_ "" (Mathri.Sinh.sinhKerIR Mathri.Sinh.F32.Inst.S)
      (.let_ "" (.mul64 (v# 0) (v# 0))
        (.ite (.ult (.bits64 (v# 0)) (.word 0x3f20000000000000#64))
          (.mul64 (v# 0) (.sub64 (.f64 wHalf) (.mul64 (v# 0) (.f64 wQuart))))
          (.mul64 (Mathri.Asinh.lpIR Mathri.Log2.F64.Data.W) (.f64 wHalf)))))
    (.sub64 (.ext (.ofBits (v# 0))) (.f64 wLn2))

theorem gdKIR_evalM {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    gdKIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = gdK ax := by
  unfold gdKIR gdK
  simp only [Exp.evalM, Env.get, Mathri.Sinh.sinhKerIR_evalM, Mathri.Atan.atKIR_evalM,
    decide_eq_true_eq]
  rfl

theorem lcKIR_evalM {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    lcKIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = lcK ax := by
  unfold lcKIR lcK
  simp only [Exp.evalM, Env.get, Mathri.Sinh.sinhKerIR_evalM, Mathri.Asinh.lpIR_evalM,
    decide_eq_true_eq]
  rfl

end Mathri.Special.Gd
