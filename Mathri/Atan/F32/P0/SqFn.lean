/-
The kernels of the binary32 `asinf_p0` and `acosf_p0` on the square-root reduction, in binary64
with FMA, as Lean models and as MathriIR, and the proof that the MathriIR computes the models. With
`a = |x|` (exact in binary64):

    a < 1/2:   w = RN(a·a),       u = a
    a ≥ 1/2:   w = (1 - a)·1/2,   exact,  u = RN(√w)

and `t = fma(u·w, P(w), u) ≈ arcsin u` (`sfCore`; `P` of `Mathri.Atan.F32.P0.SqData`, by Estrin's
scheme, `sfPoly`). `asin` returns `t` below `1/2` and `fma(t, -2, π/2)` above
(`arcsin a = π/2 - 2·arcsin √w`); `acos` returns `fma(t, k, c)` with `(k, c) = (∓1, π/2)` below `1/2`
(`arccos x = π/2 - arcsin x`), `(2, 0)` for `x ≥ 1/2` and `(-2, π)` for `x ≤ -1/2`. Every operand
is computed and the arms are selects (`?:` in C), so the kernels have no branch, for the scalar and
the SPMD versions alike.
-/
module

public import Mathri.Atan.F32.P0.SqData
public import Mathri.Atan.F64.P0.SqFn
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Atan.F32.P0.SqData
open Mathri.F32 (ofW)

/-- The word of `-1`. -/
def wMOne64' : Nat := 0xbff0000000000000

/-! ## The models -/

/-- `P(w)` by Estrin's scheme. -/
def sfPoly (w : Binary64) : Binary64 :=
  let w2 := w * w
  let w4 := w2 * w2
  let p01 := ExecFloat.Binary.fma w (d64 wC1) (d64 wC0)
  let p23 := ExecFloat.Binary.fma w (d64 wC3) (d64 wC2)
  let p45 := ExecFloat.Binary.fma w (d64 wC5) (d64 wC4)
  let q0 := ExecFloat.Binary.fma w2 p23 p01
  let q1 := ExecFloat.Binary.fma w2 (d64 wC6) p45
  ExecFloat.Binary.fma w4 q1 q0

/-- Below `1/2`: the magnitude word `ax` is that of a binary32 below `1/2`. -/
def sfLo (ax : BitVec 32) : Bool := decide (ax.toNat < (0x3f000000#32).toNat)

/-- `w`, from `a` and `lo`. -/
def sfW (lo : Bool) (a : Binary64) : Binary64 :=
  if lo = true then a * a else (d64 wOne64 - a) * d64 wHalf64

/-- `t ≈ arcsin u` on the magnitude word `ax`, the last step `st u w` given. -/
def sfCoreG (st : Binary64 → Binary64 → Binary64) (ax : BitVec 32) : Binary64 :=
  let a := ofW ax
  let w := sfW (sfLo ax) a
  let u := if sfLo ax = true then a else ExecFloat.Binary.sqrt w
  st u w

/-- The last step of the core: `fma(u·w, P(w), u)`. -/
def sfStep (u w : Binary64) : Binary64 := ExecFloat.Binary.fma (u * w) (sfPoly w) u

/-- `t ≈ arcsin u` on the magnitude word `ax`. -/
def sfCore (ax : BitVec 32) : Binary64 := sfCoreG sfStep ax

/-- `arcsin a` on the magnitude word `ax`, around the core's step `st` and the last operation
`lst t k c ≈ t·k + c`. -/
def sfAsinKG (st : Binary64 → Binary64 → Binary64) (lst : Binary64 → Binary64 → Binary64 → Binary64)
    (ax : BitVec 32) : Binary64 :=
  if sfLo ax = true then sfCoreG st ax
  else lst (sfCoreG st ax) (d64 wMTwo64) (d64 wPI2h)

/-- `arcsin a` on the magnitude word `ax`. -/
def sfAsinK (ax : BitVec 32) : Binary64 := sfAsinKG sfStep ExecFloat.Binary.fma ax

/-- The factor `k` of `acos` on the word `ux`. -/
def sfAcosKk (ux : BitVec 32) : Binary64 :=
  let pos := decide (ux.toNat < (0x80000000#32).toNat)
  if sfLo (ux &&& 0x7fffffff#32) = true then (if pos = true then d64 wMOne64' else d64 wOne64)
  else (if pos = true then d64 wTwo64 else d64 wMTwo64)

/-- The term `c` of `acos` on the word `ux`. -/
def sfAcosKc (ux : BitVec 32) : Binary64 :=
  let pos := decide (ux.toNat < (0x80000000#32).toNat)
  if sfLo (ux &&& 0x7fffffff#32) = true then d64 wPI2h
  else (if pos = true then d64 wZero64 else d64 wPIh)

/-- `arccos x` on the word `ux` of `x`, around `st` and `lst` (as `sfAsinKG`). -/
def sfAcosKG (st : Binary64 → Binary64 → Binary64) (lst : Binary64 → Binary64 → Binary64 → Binary64)
    (ux : BitVec 32) : Binary64 :=
  lst (sfCoreG st (ux &&& 0x7fffffff#32)) (sfAcosKk ux) (sfAcosKc ux)

/-- `arccos x` on the word `ux` of `x`. -/
def sfAcosK (ux : BitVec 32) : Binary64 := sfAcosKG sfStep ExecFloat.Binary.fma ux

/-! ## The programs -/

/-- `P(w)`, on `[w, …]`. -/
def sfPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w2, w]
  .note (.rem "P(w) by Estrin's scheme, where arcsin u = u + u*w*P(w), w = u^2.") <|
  .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- [w4, w2, w]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [p01, w4, w2, w]
  (.let_ "p01" (.fma64 (v# 2) (.f64 wC1) (.f64 wC0))
  -- [p23, p01, w4, w2, w]
  (.let_ "p23" (.fma64 (v# 3) (.f64 wC3) (.f64 wC2))
  -- [p45, p23, p01, w4, w2, w]
  (.let_ "p45" (.fma64 (v# 4) (.f64 wC5) (.f64 wC4))
  -- [q0, p45, p23, p01, w4, w2, w]
  (.let_ "q0" (.fma64 (v# 4) (v# 1) (v# 2))
  -- [q1, q0, p45, p23, p01, w4, w2, w]
  (.let_ "q1" (.fma64 (v# 5) (.f64 wC6) (v# 1))
  (.fma64 (v# 5) (v# 0) (v# 1))))))))

/-- `t`, on `[lo, ax, …]`. -/
def sfCoreIR {Γ : List Ty} : Exp (.bool :: .u32 :: Γ) .f64 :=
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
  (.note (.rem "arcsin u = u + u*w*P(w).") <|
   .let_ "p" (.let_ "w" (v# 2) sfPolyIR)
  (.fma64 (.mul64 (v# 1) (v# 3)) (v# 0) (v# 1))))))))

/-- `arcsin a`, on `[ax, …]`. -/
def sfAsinKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [lo, ax]
  .note (.rem "arcsin a = t below 1/2, else pi/2 - 2*t.") <|
  .let_ "lo" (.ult (v# 0) (.word 0x3f000000#32))
  -- [t, lo, ax]
  (.let_ "t" sfCoreIR
  (.let_ "tc" (.fma64 (v# 0) (.f64 wMTwo64) (.f64 wPI2h))
  (.ite (v# 2) (v# 1) (v# 0))))

/-- `arccos x`, on `[ax, ux, …]`. -/
def sfAcosKIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 :=
  -- [lo, ax, ux]
  .note (.rem "arccos x = k*t + c: pi/2 - t or pi/2 + t for |x| < 1/2 by the sign of x, 2t for x
      >= 1/2, pi - 2t for x <= -1/2.") <|
  .let_ "lo" (.ult (v# 0) (.word 0x3f000000#32))
  -- [t, lo, ax, ux]
  (.let_ "t" sfCoreIR
  -- [pos, t, lo, ax, ux]
  (.let_ "pos" (.ult (v# 3) (.word 0x80000000#32))
  -- [k, pos, t, lo, ax, ux]
  (.let_ "k" (.ite (v# 2) (.ite (v# 0) (.f64 wMOne64') (.f64 wOne64))
    (.ite (v# 0) (.f64 wTwo64) (.f64 wMTwo64)))
  -- [c, k, pos, t, lo, ax, ux]
  (.let_ "c" (.ite (v# 3) (.f64 wPI2h) (.ite (v# 1) (.f64 wZero64) (.f64 wPIh)))
  (.fma64 (v# 3) (v# 1) (v# 0))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

set_option maxRecDepth 20000 in
private theorem sfPolyIR_eval (w : Binary64) (ρ : Env Γ) :
    (sfPolyIR (Γ := Γ)).evalP pool (.cons w ρ) = sfPoly w := by
  simp only [sfPolyIR, sfPoly, Exp.evalP, Env.get]

set_option maxRecDepth 20000 in
private theorem sfCoreIR_eval (ax : BitVec 32) (ρ : Env Γ) :
    (sfCoreIR (Γ := Γ)).evalP pool (.cons (sfLo ax) (.cons ax ρ)) = sfCore ax := by
  simp only [sfCoreIR, Exp.evalP, Env.get, sfPolyIR_eval]
  unfold sfCore sfCoreG sfStep sfW
  cases sfLo ax <;> rfl

set_option maxRecDepth 20000 in
theorem sfAsinKIR_eval (ax : BitVec 32) (ρ : Env Γ) :
    (sfAsinKIR (Γ := Γ)).evalP pool (.cons ax ρ) = sfAsinK ax := by
  simp only [sfAsinKIR, Exp.evalP, Env.get]
  rw [show decide (ax.toNat < (0x3f000000#32).toNat) = sfLo ax from rfl, sfCoreIR_eval]
  unfold sfAsinK sfAsinKG
  cases sfLo ax <;> rfl

set_option maxRecDepth 20000 in
theorem sfAcosKIR_eval (ux : BitVec 32) (ρ : Env Γ) :
    (sfAcosKIR (Γ := Γ)).evalP pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) =
      sfAcosK ux := by
  simp only [sfAcosKIR, Exp.evalP, Env.get]
  rw [show decide ((ux &&& 0x7fffffff#32).toNat < (0x3f000000#32).toNat) =
    sfLo (ux &&& 0x7fffffff#32) from rfl, sfCoreIR_eval]
  unfold sfAcosK sfAcosKG sfAcosKk sfAcosKc
  cases sfLo (ux &&& 0x7fffffff#32) <;> cases decide (ux.toNat < (0x80000000#32).toNat) <;> rfl

end

end Mathri.Atan
