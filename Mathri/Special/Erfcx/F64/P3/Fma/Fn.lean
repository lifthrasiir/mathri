/-
The binary64 `erfcx_p3` with FMA in every rounding mode (docs/erfcx.md): the ranges of
`Mathri.Special.Erfcx.F64.P3.NoFma.ncIR`, and its programs on those that are rare, but

    2^-30 ≤ |x| < 7/16:     y = E·(H + L),  E = exp(x·x) with FMA
    7/16 ≤ |x| < 26:        P ~ erfcx |x| as one binary64   (`Mathri.Special.F64.ecP`)
      x > 0:                y = P
      x < 0:                x² = p + e,  T = 2·exp(p),  y = T + (T·e - P)

since `erfcx (-a) = 2·e^(a²) - erfcx a`.
-/
module

public import Mathri.Special.F64.ErfcxFma.Fn
public import Mathri.Special.Erfcx.F64.P3.NoFma.Fn
import all Mathri.Special.Erfcx.F64.P3.NoFma.Fn

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.Fma

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Erfcx.F64.P3.NoFma FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64KerM)
open Mathri.Erfc (c64Tiny c64Small)

/-! ## The program -/

def midTailFIR : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "erfcx(x) = exp(x^2)*erfc(x)") <|
  .mul64 (.let_ "" (.mul64 (v# 6) (v# 6)) (expEFIR T512)) (.add64 (v# 1) (v# 0))

def smallFIR : Exp [.u64, .u64, .f64] .f64 := smallPairIR midTailFIR

/-- `7/16 ≤ |x| < 26`. -/
def cellFIR : Exp [.u64, .u64, .f64] .f64 :=
  .let_ "P" (ecPIR Mathri.Erfc.F64.Data.words) <|
  .ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 0) <|
    .note (.rem "x < 0: erfcx(x) = 2*exp(x^2) - erfcx(-x), x^2 = p + e exactly, T = 2*exp(p).") <|
    .let_ "p" (.mul64 (v# 3) (v# 3)) <|
    .let_ "e" (.fma64 (v# 4) (v# 4) (.neg64 (v# 0))) <|
    .let_ "E" (.let_ "" (v# 1) (expEFIR T512)) <|
    .let_ "T" (.add64 (v# 0) (v# 0)) <|
    -- [T, E, e, p, P, …]
    .add64 (v# 0) (.fma64 (v# 0) (v# 2) (.neg64 (v# 4)))

/-- The program on the finite `x`, in `[ax, ux, x]`. -/
def bodyFIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word NoFma.w54)) (.f64 Mathri.Erfc.wOne64) <|
  .ite (.ult (v# 0) (.word NoFma.w716)) (.ite (.ult (v# 0) (.word NoFma.w30)) tinyIR smallFIR) <|
  .ite (.ult (v# 0) (.word NoFma.w26)) cellFIR <|
  .ite (.ult (v# 1) (.word 0x8000000000000000#64))
    (.ite (.ult (v# 0) (.word NoFma.w230x)) asymCorrIR farIR) <|
  .ite (.ult (v# 0) (.word NoFma.wOverx)) hugeIR (.ofBits64 (.word 0x7ff0000000000000#64))

def ecFIR : Exp [.f64] .f64 :=
  .note (.rem "erfcx(x), in every rounding mode. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) bodyFIR <|
  .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-! ## The model -/

/-- `exp(x·x)·(H + L)`. -/
noncomputable def smallFM (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (expEF T512 m (mul64M m x x))
    (add64M m (c64Small m Mathri.Erf.F64.Data.words x).1 (c64Small m Mathri.Erf.F64.Data.words x).2)

/-- `2·e^(x²) - P`. -/
noncomputable def negFM (m : Mode) (x P : Binary64) : Binary64 :=
  let p := mul64M m x x
  let e := fma64M m x x (-p)
  let E := expEF T512 m p
  let T := add64M m E E
  add64M m T (fma64M m T e (-P))

noncomputable def bodyFM (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < NoFma.w54.toNat then f64w Mathri.Erfc.wOne64
  else if ax.toNat < NoFma.w716.toNat then
    (if ax.toNat < NoFma.w30.toNat then add64M m (c64Tiny m x).1 (c64Tiny m x).2 else smallFM m x)
  else if ax.toNat < NoFma.w26.toNat then
    (if ux.toNat < (0x8000000000000000#64).toNat then ecP m Mathri.Erfc.F64.Data.words ax
     else negFM m x (ecP m Mathri.Erfc.F64.Data.words ax))
  else if ux.toNat < (0x8000000000000000#64).toNat then
    (if ax.toNat < NoFma.w230x.toNat then asymCorrM m x else div64M m (f64w wISP) x)
  else if ax.toNat < NoFma.wOverx.toNat then hugeM m (f64w ax.toNat)
  else f64w 0x7ff0000000000000

/-- **The model**, in the mode `m`. -/
noncomputable def ecFM (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then bodyFM m x
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0x7ff0000000000000)
  else f64w 0x7ff8000000000000

private theorem small_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    smallFIR.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      smallFM m x := by
  simp only [smallFIR, smallPairIR, midTailFIR, smallFM, c64Small, Exp.evalM, e64KerIR_evalM,
    expEFIR_evalM, Env.pushT, List.reverseAux, Env.get]

private theorem cell_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (ax ux : BitVec 64) :
    cellFIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
      if ux.toNat < (0x8000000000000000#64).toNat then ecP m Mathri.Erfc.F64.Data.words ax
      else negFM m x (ecP m Mathri.Erfc.F64.Data.words ax) := by
  simp only [cellFIR, negFM, Exp.evalM, ecPIR_evalM, expEFIR_evalM, Env.get, decide_eq_true_eq]

private theorem body_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    bodyFIR.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      bodyFM m x := by
  unfold bodyFIR bodyFM
  simp only [Exp.evalM, tiny_evalM, small_evalM, cell_evalM, asym_evalM, far_evalM, huge_evalM, Env.get,
    decide_eq_true_eq]
  rfl

/-- **The program is the model**, in every mode. -/
theorem fn_runM (name : String) (m : Mode) (x : Binary64) :
    (⟨name, ecFIR⟩ : Fn1D).runM m x = ecFM m x := by
  unfold Fn1D.runM ecFIR ecFM
  simp only [Exp.evalM, body_evalM, Env.get, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]

end Mathri.Special.Erfcx.F64.P3.Fma
