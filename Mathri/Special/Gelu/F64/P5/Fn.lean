/-
`mathri_gelu_p5`: the binary64 `gelu x = x·Φ(x)`, without FMA. With `a = |x|`:

    a < 2^-55:            x/2
    a ≥ 38.5:             x for x > 0, -0 for x < 0
    2^-55 ≤ a < 7/8:      K = `geluf`'s kernel `Mathri.Special.Gelu.geluK` ≈ Φ(-a)
                          x·K for x < 0, x·(1 - K) for x > 0
    7/8 ≤ a < 38.5:       (a/2)² = Xh + Xl                     (`Mathri.Erfc.c64Sq`)
                          E = e^(-Xh),  F = e^(-2·Xl)          `exp`'s kernel `Mathri.Exp.expE`
                          p = Ph + Pl ≈ erfcx(a·(1/√2))        the cells of `erfc_p0`
                          v = (((s·p)·F)·E)·E ≈ 2s·Φ(-a)
                          v with s = x/2 for x < 0, x·(1 - v) with s = 1/2 for x > 0
    ±∞, NaN:              +∞, -0, NaN

`e^(-a²/2) = F·E²`: only the last product can underflow.
-/
module

public import Mathri.Special.Gelu.F32.Fn
public import Mathri.Erfc.F64.Fn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Special.Gelu.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erfc (ErfcWords C64Words c64Sq c64CellM c64CellIR c64CellIR_evalM)

/-- `2^-55`, `7/8` and `38.5` as word magnitudes. -/
def wLo : Nat := 0x3c80000000000000
def wMid : Nat := 0x3fec000000000000
def wEnd : Nat := 0x4043400000000000

/-- `(((s·p)·F)·E)·E ≈ 2s·Φ(-a)`, for `7/8 ≤ a < 38.5`. -/
noncomputable def bigV (TE : List (BitVec 64)) (W : C64Words) (m : Mode) (s a : Binary64) :
    Binary64 :=
  let XX := c64Sq m (mul64M m a (f64w wHalf))
  let E := Exp.expE TE m (-XX.1)
  let F := Exp.expE TE m (-(add64M m XX.2 XX.2))
  let P := c64CellM m W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mul64M m a (f64w wRS2))) &&&
    0x7fffffffffffffff#64)
  mul64M m (mul64M m (mul64M m (mul64M m s (add64M m P.1 P.2)) F) E) E

/-- The model in the mode `m`. -/
noncomputable def geluD (TE : List (BitVec 64)) (W32 : ErfcWords) (W : C64Words) (m : Mode)
    (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if ax.toNat < (BitVec.ofNat 64 wLo).toNat then mul64M m x (f64w wHalf)
  else if ax.toNat < (BitVec.ofNat 64 wMid).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then
      mul64M m x (sub64M m (f64w wOne) (geluK TE W32 m a))
    else mul64M m x (geluK TE W32 m a)
  else if ax.toNat < (BitVec.ofNat 64 wEnd).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then
      mul64M m x (sub64M m (f64w wOne) (bigV TE W m (f64w wHalf) a))
    else bigV TE W m (mul64M m x (f64w wHalf)) a
  else if (0x7ff0000000000000#64).toNat < ax.toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if ux.toNat < (0x8000000000000000#64).toNat then x
  else ExecFloat.Binary.ofNatBits (0x8000000000000000#64).toNat

section
variable {Γ : List Ty}

/-- `bigV`, on `[s, a, …]`. -/
def bigVIR (TE : List (BitVec 64)) (W : C64Words) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, s, a, …]
  .let_ "y" (.mul64 (v# 1) (.f64 wHalf)) <|
  -- xh: [xh, y, s, a, …], xl: [xl, xh, y, s, a, …]
  .let_ "xh" (NoFma.hiIR (v# 0) 27) <|
  .let_ "xl" (.sub64 (v# 1) (v# 0)) <|
  -- E: [E, xl, xh, y, s, a, …]
  .let_ "E" (.let_ "" (.neg64 (.mul64 (v# 1) (v# 1))) (Exp.expEIR TE)) <|
  -- Xl: [Xl, E, xl, xh, y, s, a, …]
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  -- F: [F, Xl, E, xl, xh, y, s, a, …]
  .let_ "F" (.let_ "" (.neg64 (.add64 (v# 0) (v# 0))) (Exp.expEIR TE)) <|
  -- [Pl, Ph, F, Xl, E, xl, xh, y, s, a, …]
  .unpack (names := ["Ph", "Pl"]) (.let_ "" (.and (.bits64 (.mul64 (v# 7) (.f64 wRS2))) (.word 0x7fffffffffffffff#64))
    (c64CellIR W)) <|
  .mul64 (.mul64 (.mul64 (.mul64 (v# 8) (.add64 (v# 1) (v# 0))) (v# 2)) (v# 4)) (v# 4)

end

/-- The program. -/
def geluIR (TE : List (BitVec 64)) (W32 : ErfcWords) (W : C64Words) : Exp [.f64] .f64 :=
  -- ux: [ux, x], ax: [ax, ux, x], a: [a, ax, ux, x]
  .let_ "" (.bits64 (v# 0)) <|
  .let_ "" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "" (.ofBits64 (v# 0)) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 64 wLo))) (.mul64 (v# 3) (.f64 wHalf)) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 64 wMid)))
    (.let_ "" (geluKIR TE W32) <|
      .ite (.ult (v# 3) (.word 0x8000000000000000#64))
        (.mul64 (v# 4) (.sub64 (.f64 wOne) (v# 0))) (.mul64 (v# 4) (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 64 wEnd)))
    (.ite (.ult (v# 2) (.word 0x8000000000000000#64))
      (.mul64 (v# 3) (.sub64 (.f64 wOne) (.let_ "" (.f64 wHalf) (bigVIR TE W))))
      (.let_ "" (.mul64 (v# 3) (.f64 wHalf)) (bigVIR TE W))) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 3) (.ofBits64 (.word 0x8000000000000000#64))

/-- **The program in the mode `m` is its model.** -/
theorem geluIR_runM (TE : List (BitVec 64)) (W32 : ErfcWords) (W : C64Words) (name : String)
    (m : Mode) (x : Binary64) :
    (⟨name, geluIR TE W32 W⟩ : Fn1D).runM m x = geluD TE W32 W m x := by
  unfold Fn1D.runM geluIR geluD
  simp only [geluKIR, bigVIR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.expEIR_evalM,
    Mathri.Erf.hornerTIR_evalM, c64CellIR_evalM, geluK, geluP, cellIdx, bigV, c64Sq]
  rfl

end Mathri.Special.Gelu.F64
