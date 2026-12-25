/-
The binary32 `expm1` `p0` programs as MathriIR, and their Lean models in a rounding mode `m`. With
`ux` the word of `x` and `ax = ux & 0x7fffffff`:

    ax < 2^-10                     y = x·(1' + x·(1/2 + x·C3))          ±0 stay ±0
    -18 < x < 0x1.62e43p6          y = K(x) - 1,  K the binary64 kernel of `expf_p0`
    x ≤ -18, -∞                    -1
    x ≥ 0x1.62e43p6, +∞            +∞ (overflow raised for a finite x)
    NaN                            NaN

and `rnd(y)` by `Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the
other modes). `C3 = RN(1/6)`, and `1' = 1 + 2^-30`: on a tiny `x`, `y = x·1'` is then not a
binary32, so that the last rounding is inexact and raises underflow on a subnormal result. With FMA
(`fma = true`) the polynomial is `x·fma(x, fma(x, C3, 1/2), 1')` and `K` is `Mathri.Exp.efKerFmaM`; without, `K` is
`Mathri.Exp.efKerM`. `em1P0Fn_runM`: the program run in `m` is the model.
-/
module

public import Mathri.Exp.F32.P0.Fn
public import Mathri.Expm1.Spec
import Mathri.Exp2.F32.AnyMode.Fn
import Mathri.Exp2.F32.P0.Core

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats

/-! ## The words -/

/-- `1`, `1 + 2^-30`, `1/2` and `C3 = RN(1/6)` in binary64. -/
def wOne : Nat := 0x3ff0000000000000
def wOneP : Nat := 0x3ff0000000400000
def wHalf : Nat := 0x3fe0000000000000
def wC3 : Nat := 0x3fc5555555555555

/-- `2^-10` (binary32 word): below it in magnitude, the polynomial. -/
def wSmall : Nat := 0x3a800000

/-- `18` and `0x1.62e43p6` (binary32 words): the ends of the kernel's range. -/
def wM18 : Nat := 0x41900000
def wHi : Nat := 0x42b17218

/-! ## The model -/

section
variable (m : Mode)

/-- The polynomial on `xd = x`, with or without FMA. -/
def em1SmallM (fma : Bool) (xd : Binary64) : Binary64 :=
  if fma then
    mul64M m xd (fma64M m xd (fma64M m xd (f64w wC3) (f64w wHalf)) (f64w wOneP))
  else
    mul64M m xd (add64M m (f64w wOneP) (mul64M m xd (add64M m (f64w wHalf) (mul64M m xd (f64w wC3)))))

/-- The kernel of `expf_p0`, with or without FMA. -/
def em1KerM (fma : Bool) (E : EfWords) (x : Binary32) : Binary64 :=
  if fma then efKerFmaM m E x else efKerM m E x

/-- **The model of the program** in the mode `m`. -/
def em1P0F (fma : Bool) (E : EfWords) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wSmall).toNat then
    F32.rndBF m (em1SmallM m fma (extM m x))
  else if (ux &&& 0x7fffffff#32).toNat <
      (if (0x7fffffff#32).toNat < ux.toNat then BitVec.ofNat 32 wM18 else BitVec.ofNat 32 wHi).toNat
  then F32.rndBF m (sub64M m (em1KerM m fma E x) (f64w wOne))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    (if (0x7fffffff#32).toNat < ux.toNat then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
     else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- The polynomial, in the context `[ux, x]`. -/
def em1SmallIR (fma : Bool) : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-10: y = x*(1p + x*(1/2 + x/6)); 1p = 1 + 2^-30 keeps y inexact") <|
  .let_ "xd" (.ext (v# 1))
    (if fma then
      .mul64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wC3) (.f64 wHalf)) (.f64 wOneP))
    else
      .mul64 (v# 0) (.add64 (.f64 wOneP) (.mul64 (v# 0) (.add64 (.f64 wHalf)
        (.mul64 (v# 0) (.f64 wC3))))))

/-- The kernel, in the context `[ux, x]`. -/
def em1KerIR (fma : Bool) (E : EfWords) : Exp [.u32, .f32] .f64 :=
  if fma then efKerFmaIR E else efKerIR E

/-- The MathriIR of the program. -/
def em1P0IR (fma : Bool) (E : EfWords) : Exp [.f32] .f32 :=
  .note (.rem "e^x - 1: binary64 value y, rounded to binary32 in the current mode") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wSmall)))
    (F32.rndBIR (em1SmallIR fma))
    (.note (.rem "-18 < x < 0x1.62e43p6: y = K(x) - 1 with the kernel of expf") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffff#32))
        (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.word (BitVec.ofNat 32 wM18))
          (.word (BitVec.ofNat 32 wHi))))
      (F32.rndBIR (.sub64 (em1KerIR fma E) (.f64 wOne)))
      (.note (.rem "\nOutside: x <= -18 gives -1, x large gives +inf (overflow), NaN gives") <|
      .note (.rem "NaN") <|
        .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800001#32))
        (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.ofBits (.word 0xbf800000#32))
          (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
            (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))
            (.ofBits (.word 0x7f800000#32))))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def em1P0Fn (fma : Bool) (E : EfWords) (name : String) : Fn1 :=
  ⟨name, em1P0IR fma E⟩

/-! ## The program is the model -/

private theorem em1SmallIR_evalM (m : Mode) (fma : Bool) (ux : BitVec 32) (x : Binary32) :
    (em1SmallIR fma).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      em1SmallM m fma (extM m x) := by
  cases fma <;> rfl

private theorem efKerIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, Exp2.e2CoreIR_evalM]
  rfl

private theorem efKerFmaIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerFmaIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerFmaM m E x := by
  simp only [efKerFmaIR, Exp.evalM, Env.get, Exp2.e2CoreFmaIR_evalM]
  rfl

private theorem em1KerIR_evalM (m : Mode) (fma : Bool) (E : EfWords) (ux : BitVec 32)
    (x : Binary32) :
    (em1KerIR fma E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      em1KerM m fma E x := by
  cases fma
  · exact efKerIR_evalM m E ux x
  · exact efKerFmaIR_evalM m E ux x

/-- **The program in the mode `m` is the model.** -/
theorem em1P0Fn_runM (m : Mode) (fma : Bool) (E : EfWords) (name : String) (x : Binary32) :
    (em1P0Fn fma E name).runM m x = em1P0F m fma E x := by
  unfold em1P0Fn Fn1.runM em1P0IR em1P0F
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, em1SmallIR_evalM,
    em1KerIR_evalM, ite_self]

end Mathri.Expm1
