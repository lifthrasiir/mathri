/-
The program of `mathri_hypot3f_in` in the caller's rounding mode (`Mathri.Special.Hypot3.F32.IN.AnyMode`),
and its model. With `X = |x|`, `Y = |y|`, `Z = |z|` in binary64, for `2^-124 ≤ max(X, Y, Z) < 1.5·2^126`:

    k = √((X² + Y²) + Z²);  the two binary32 around k, unless k is within 64 of its last places of one

Where that test fails, and for the other arguments (`axisIR`, on the words): if the other two are below
`2^-12` of the largest magnitude, the ends are next to it; else NaN.
-/
module

public import Mathri.Special.F32.CutTry
public import Mathri.F32.TruncEnds
public import Mathri.F64.Mode
public import Mathri.IR.ThreeIn
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.Hypot3.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (truncF truncIR nanEnds nanEndsIR EnclX)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The ends from `md` and `m`. -/
def endIR : Exp [.u32, .u32, .u32, .u32, .u32, .u32, .u32, .u32] (.tup [.f32, .f32]) :=
  .ite (.ult (.iadd (v# 0) (.word 0x067fffff#32)) (v# 2))
    (.ite (.ult (v# 2) (.word 0x7f7fffff#32))
      (.tcons (.ofBits (v# 2))
        (.tcons (.ofBits (.ite (.eq (v# 0) (.word 0#32)) (v# 2) (.iadd (v# 2) (.word 1#32)))) .tnil))
      nanEndsIR)
    nanEndsIR

/-- The ends on the words `[wz, wy, wx]` of the magnitudes alone. -/
def axisIR : Exp [.u32, .u32, .u32] (.tup [.f32, .f32]) :=
  .note (.rem "m the largest magnitude, md the second. With md below 2^-12 m, h is m, or just above it.") <|
  -- [a, wz, wy, wx]
  .let_ "a" (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))
  -- [b, a, wz, wy, wx]
  (.let_ "b" (.ite (.ult (v# 3) (v# 2)) (v# 3) (v# 2))
  -- [m, b, a, wz, wy, wx]
  (.let_ "m" (.ite (.ult (v# 1) (v# 2)) (v# 2) (v# 1))
  -- [c, m, b, a, wz, wy, wx]
  (.let_ "c" (.ite (.ult (v# 2) (v# 3)) (v# 2) (v# 3))
  -- [md, c, m, b, a, wz, wy, wx]
  (.let_ "md" (.ite (.ult (v# 2) (v# 0)) (v# 0) (v# 2))
    endIR))))

/-- The call of `axisIR`. -/
def axisCall {Γ : List Ty} (wx wy wz : Exp Γ .u32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.u32, .u32, .u32]) (params := ["wx", "wy", "wz"]) "hypot3f_in_axis" .dontCare axisIR
    (.tcons wx (.tcons wy (.tcons wz .tnil)))

/-- The kernel and the test of its word, on `[m, a, wz, wy, wx, z, y, x]`. -/
def hitIR : Exp [.u32, .u32, .u32, .u32, .u32, .f32, .f32, .f32] (.tup [.f32, .f32]) :=
  -- [X, m, a, wz, wy, wx, z, y, x]
  .let_ "X" (.ext (.abs (v# 7)))
  (.let_ "Y" (.ext (.abs (v# 7)))
  -- [Z, Y, X, m, a, wz, wy, wx, z, y, x]
  (.let_ "Z" (.ext (.abs (v# 7)))
    (.note (.rem "h = sqrt(X^2 + Y^2 + Z^2), within 5*2^-53 of the root, relatively.") <|
     truncIR 64#32 (.sqrt64 (.add64 (.add64 (.mul64 (v# 2) (v# 2)) (.mul64 (v# 1) (v# 1)))
        (.mul64 (v# 0) (v# 0))))
      (axisCall (v# 8) (v# 7) (v# 6)))))

/-- The kernel where `m` is in range, on `[m, a, wz, wy, wx, z, y, x]`. -/
def tailIR : Exp [.u32, .u32, .u32, .u32, .u32, .f32, .f32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (v# 0) (.word 0x01800000#32)) (.word 0x7d400000#32)) true)
    hitIR
    (axisCall (v# 4) (v# 3) (v# 2))

/-- The program. -/
def inBody : Exp [.f32, .f32, .f32] (.tup [.f32, .f32]) :=
  -- [z, y, x]; wx: [wx, z, y, x]
  .note (.rem "wx, wy, wz: the bits of |x|, |y|, |z|.") <|
  .let_ "wx" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  -- [wz, wy, wx, z, y, x]
  (.let_ "wz" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  -- [a, wz, wy, wx, z, y, x]
  (.let_ "a" (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))
  -- [m, a, wz, wy, wx, z, y, x]
  (.let_ "m" (.ite (.ult (v# 0) (v# 1)) (v# 1) (v# 0))
    tailIR))))

/-- The program. -/
def inFn : Fn3I := ⟨"mathri_hypot3f_in", inBody⟩

/-! ## The model -/

/-- The larger word. -/
noncomputable def maxW (a b : BitVec 32) : BitVec 32 := if decide (a.toNat < b.toNat) then b else a

/-- The smaller. -/
noncomputable def minW (a b : BitVec 32) : BitVec 32 := if decide (a.toNat < b.toNat) then a else b

/-- The ends from `md` and `m`. -/
noncomputable def endF (md m : BitVec 32) : Binary32 × Binary32 :=
  if decide ((md + 0x067fffff#32).toNat < m.toNat) then
    if decide (m.toNat < 0x7f7fffff) then
      (ExecFloat.Binary.ofNatBits m.toNat,
        ExecFloat.Binary.ofNatBits (if decide (md = 0#32) then m else m + 1#32).toNat)
    else nanEnds
  else nanEnds

/-- The value of `axisIR`. -/
noncomputable def axisF (wx wy wz : BitVec 32) : Binary32 × Binary32 :=
  endF (maxW (minW wx wy) (minW (maxW wx wy) wz)) (maxW (maxW wx wy) wz)

/-- The kernel. -/
noncomputable def kerM (m : Mode) (a b c : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul a a m)
    (ExecFloat.Binary.mul b b m) m) (ExecFloat.Binary.mul c c m) m) m

/-- `|x|` in binary64. -/
noncomputable def x64 (m : Mode) (x : Binary32) : Binary64 := extM m (ExecFloat.Binary.abs x)

/-- The word of `|x|`. -/
noncomputable def aw (x : Binary32) : BitVec 32 :=
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- The test of the range. -/
noncomputable def okW (w : BitVec 32) : Bool := (w - 0x01800000#32).ult 0x7d400000#32

/-- The model of the program. -/
noncomputable def inM (m : Mode) (x y z : Binary32) : Binary32 × Binary32 :=
  if okW (maxW (maxW (aw x) (aw y)) (aw z)) then
    truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) (axisF (aw x) (aw y) (aw z))
  else axisF (aw x) (aw y) (aw z)

private theorem endIR_evalM (m : Mode) (pool : Nat → Binary32) (md c t b a wz wy wx : BitVec 32) :
    endIR.evalM m pool
        (.cons md (.cons c (.cons t (.cons b (.cons a (.cons wz (.cons wy (.cons wx .nil)))))))) =
      ((endF md t).1, (endF md t).2, ()) := by
  unfold endIR endF
  simp only [Exp.evalM, Env.get, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  split_ifs <;> rfl

private theorem axisIR_evalM (m : Mode) (pool : Nat → Binary32) (wx wy wz : BitVec 32) :
    axisIR.evalM m pool (.cons wz (.cons wy (.cons wx .nil))) =
      ((axisF wx wy wz).1, (axisF wx wy wz).2, ()) := by
  simp only [axisIR, Exp.evalM, Env.get]
  exact endIR_evalM m pool _ _ _ _ _ _ _ _

private theorem axisCall_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b c : Exp Γ .u32)
    (ρ : Env Γ) : (axisCall a b c).evalM m pool ρ =
      ((axisF (a.evalM m pool ρ) (b.evalM m pool ρ) (c.evalM m pool ρ)).1,
        (axisF (a.evalM m pool ρ) (b.evalM m pool ρ) (c.evalM m pool ρ)).2, ()) :=
  axisIR_evalM m pool _ _ _

private theorem hitIR_evalM (m : Mode) (pool : Nat → Binary32) (t a wz wy wx : BitVec 32)
    (x y z : Binary32) :
    hitIR.evalM m pool
        (.cons t (.cons a (.cons wz (.cons wy (.cons wx (.cons z (.cons y (.cons x .nil)))))))) =
      ((truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) (axisF wx wy wz)).1,
        (truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) (axisF wx wy wz)).2, ()) := by
  simp only [hitIR, Exp.evalM, Env.get]
  exact Mathri.F32.truncIR_evalM m pool _ rfl fun _ => axisCall_evalM m pool _ _ _ _

private theorem tailIR_evalM (m : Mode) (pool : Nat → Binary32) (t a wz wy wx : BitVec 32)
    (x y z : Binary32) :
    tailIR.evalM m pool
        (.cons t (.cons a (.cons wz (.cons wy (.cons wx (.cons z (.cons y (.cons x .nil)))))))) =
      if okW t then ((truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) (axisF wx wy wz)).1,
        (truncF 64#32 (kerM m (x64 m x) (x64 m y) (x64 m z)) (axisF wx wy wz)).2, ())
      else ((axisF wx wy wz).1, (axisF wx wy wz).2, ()) := by
  unfold okW
  simp only [tailIR, Exp.evalM, Env.get, BitVec.ult_eq_decide,
    show (0x7d400000#32).toNat = 0x7d400000 from rfl]
  rw [hitIR_evalM, axisCall_evalM]
  rfl

private theorem body_evalM (m : Mode) (pool : Nat → Binary32) (x y z : Binary32) :
    inBody.evalM m pool (.cons z (.cons y (.cons x .nil))) =
      ((inM m x y z).1, (inM m x y z).2, ()) := by
  simp only [inBody, Exp.evalM, Env.get]
  rw [tailIR_evalM]
  unfold inM aw maxW
  split_ifs <;> rfl

theorem inFn_runM (m : Mode) (x y z : Binary32) : inFn.runM m x y z = inM m x y z := by
  have e : inFn.body = inBody := rfl
  unfold Fn3I.runM
  rw [e, body_evalM]

end Mathri.Special.Hypot3.F32.IN.AnyMode
