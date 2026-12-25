/-
The kernels of the FMA-free binary32 `asinf_p0` and `acosf_p0`: those of `Mathri.Atan.F32.P0.SqFn`
with the core's last step `t = RN(u + RN(RN(u·w)·P̃(w)))` (`nfStep`, `P̃` by Estrin's scheme
without FMA, `Mathri.Atan.F32.P0.NoFma.SqPoly`) and the last operation `RN(RN(t·k) + c)`
(`nfLast`; `t·k` is exact for `k = ±1, ±2`, so it is the FMA's `RN(t·k + c)`), as Lean models
(`sfAsinKG nfStep nfLast`, `sfAcosKG nfStep nfLast`) and as MathriIR, and the proof that the
MathriIR computes the models.
-/
module

public import Mathri.Atan.F32.P0.SqFn
public import Mathri.Atan.F32.P0.NoFma.SqPoly

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Atan.F32.P0.SqData Mathri.Atan.F32.P0.NoFma.SqPoly

/-! ## The models -/

/-- The core's last step without FMA: `u + (u·w)·P̃(w)`. -/
def nfStep (u w : Binary64) : Binary64 := u + u * w * nfSqPoly w

/-- The last operation without FMA: `t·k + c`. -/
def nfLast (t k c : Binary64) : Binary64 := t * k + c

/-! ## The programs -/

/-- `t`, on `[lo, ax, …]`. -/
def nfCoreIR {Γ : List Ty} : Exp (.bool :: .u32 :: Γ) .f64 :=
  -- [a, lo, ax]
  .note (.rem "t = arcsin u. a < 1/2: w = a^2, u = a. a >= 1/2: w = (1 - a)/2 (exact), u =
      sqrt(w).
      Both arms are computed and selected.") <|
  .let_ "a" (.ext (.ofBits (v# 1)))
  -- [wA, a, lo, ax]
  (.let_ "wA" (.mul64 (v# 0) (v# 0))
  -- [wB, wA, a, lo, ax]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 1)) (.f64 wHalf64))
  -- [w, wB, wA, a, lo, ax]
  (.let_ "w" (.ite (v# 3) (v# 1) (v# 0))
  -- [zh, w, …]
  (.let_ "s" (.sqrt64 (v# 0))
  -- [u, zh, w, wB, wA, a, lo, ax]
  (.let_ "u" (.ite (v# 5) (v# 4) (v# 0))
  -- [p, u, zh, w, …]
  (.note (.rem "arcsin u = u + u*w*P(w), without FMA.") <|
   .let_ "p" (.let_ "w" (v# 2) nfSqPolyIR)
  (.add64 (v# 1) (.mul64 (.mul64 (v# 1) (v# 3)) (v# 0)))))))))

/-- `arcsin a`, on `[ax, …]`. -/
def nfAsinKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [lo, ax]
  .note (.rem "arcsin a = t below 1/2, else pi/2 - 2*t.") <|
  .let_ "lo" (.ult (v# 0) (.word 0x3f000000#32))
  -- [t, lo, ax]
  (.let_ "t" nfCoreIR
  (.let_ "tc" (.add64 (.mul64 (v# 0) (.f64 wMTwo64)) (.f64 wPI2h))
  (.ite (v# 2) (v# 1) (v# 0))))

/-- `arccos x`, on `[ax, ux, …]`. -/
def nfAcosKIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 :=
  -- [lo, ax, ux]
  .note (.rem "arccos x = k*t + c: pi/2 - t or pi/2 + t for |x| < 1/2 by the sign of x, 2t for x
      >= 1/2, pi - 2t for x <= -1/2.") <|
  .let_ "lo" (.ult (v# 0) (.word 0x3f000000#32))
  -- [t, lo, ax, ux]
  (.let_ "t" nfCoreIR
  -- [pos, t, lo, ax, ux]
  (.let_ "pos" (.ult (v# 3) (.word 0x80000000#32))
  -- [k, pos, t, lo, ax, ux]
  (.let_ "k" (.ite (v# 2) (.ite (v# 0) (.f64 wMOne64') (.f64 wOne64))
    (.ite (v# 0) (.f64 wTwo64) (.f64 wMTwo64)))
  -- [c, k, pos, t, lo, ax, ux]
  (.let_ "c" (.ite (v# 3) (.f64 wPI2h) (.ite (v# 1) (.f64 wZero64) (.f64 wPIh)))
  (.add64 (.mul64 (v# 3) (v# 1)) (v# 0))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

set_option maxRecDepth 20000 in
private theorem nfCoreIR_eval (ax : BitVec 32) (ρ : Env Γ) :
    (nfCoreIR (Γ := Γ)).evalP pool (.cons (sfLo ax) (.cons ax ρ)) = sfCoreG nfStep ax := by
  simp only [nfCoreIR, Exp.evalP, Env.get, nfSqPolyIR_eval]
  unfold sfCoreG nfStep sfW
  cases sfLo ax <;> rfl

set_option maxRecDepth 20000 in
theorem nfAsinKIR_eval (ax : BitVec 32) (ρ : Env Γ) :
    (nfAsinKIR (Γ := Γ)).evalP pool (.cons ax ρ) = sfAsinKG nfStep nfLast ax := by
  simp only [nfAsinKIR, Exp.evalP, Env.get]
  rw [show decide (ax.toNat < (0x3f000000#32).toNat) = sfLo ax from rfl, nfCoreIR_eval]
  unfold sfAsinKG nfLast
  cases sfLo ax <;> rfl

set_option maxRecDepth 20000 in
theorem nfAcosKIR_eval (ux : BitVec 32) (ρ : Env Γ) :
    (nfAcosKIR (Γ := Γ)).evalP pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) =
      sfAcosKG nfStep nfLast ux := by
  simp only [nfAcosKIR, Exp.evalP, Env.get]
  rw [show decide ((ux &&& 0x7fffffff#32).toNat < (0x3f000000#32).toNat) =
    sfLo (ux &&& 0x7fffffff#32) from rfl, nfCoreIR_eval]
  unfold sfAcosKG sfAcosKk sfAcosKc nfLast
  cases sfLo (ux &&& 0x7fffffff#32) <;> cases decide (ux.toNat < (0x80000000#32).toNat) <;> rfl

end

end Mathri.Atan
