/-
`mathri_i0f_cr`, `mathri_i1f_cr` and their interval versions as MathriIR programs and their Lean models,
on the series of `Mathri.Special.BesselI.F32.Fn` with enough terms for 45 to 47 bits.

    the kernel y (`besK`), a binary64 in the cell of the function on the 25-bit grid (docs/besseli.md):
      ax < 2^-12        1 + 2^-40 (`I₀`), (x/2)·(1 + 2^-28) (`I₁`)
      otherwise         p(t) or h·p(t)

`_cr` returns `rnd(y)`, or `rnd(z)` for the binary64 `z` listed for the word `ux`
(`Mathri.CellPoly.cpExcIR`); `_in` the ends of the same binary64 (`Mathri.F32.cpTail2IR`), but of constants
where the function is past the largest binary32 or `|I₁ x|` below the smallest (`|x| = 2^-149`).
`p` is evaluated by Horner's scheme in `t` for `_cr` (`q = false`), four coefficients at a time for `_in`
(`q = true`, `Mathri.Special.BesselI.polyIR`). The models of the kernel and of the interval programs take the
rounding mode `m` of the operations; the model of `_cr` is in round-to-nearest.
-/
module

public import Mathri.Special.BesselI.F32.Fn
public import Mathri.Special.Sech.F32.Fn

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 cpTail2FM cpTail2IR cpTail2IR_evalM)
open Mathri.Special.Sech (zOf cpExc_zOf cpTail2_zOf endsIR fw)

/-- The word of `|x|` in the context `[ux, x]`. -/
def axIR : Exp [.u32, .f32] .u32 := .and (v# 0) (.word 0x7fffffff#32)

/-- The kernel, in the context `[ux, x]`. -/
def besKIR (q fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    Exp [.u32, .f32] .f64 :=
  .let_ "" (.and (v# 0) (.word 0x7fffffff#32)) (.ite (.ult (v# 0) (.word 0x39800000#32))
    (if odd then .mul64 (.mul64 (.ext (v# 2)) (.f64 0x3fe0000000000000)) (.f64 0x3ff0000001000000)
      else .opq64 (.f64 0x3ff0000000001000))
    (.let_ "" (.mul64 (.ext (v# 2)) (.f64 0x3fe0000000000000)) (.let_ "" (.mul64 (v# 0) (v# 0))
      (if odd then .mul64 (v# 1) (polyIR q fm w ws S) else polyIR q fm w ws S))))

/-- The model of `besKIR`. -/
def besK (m : Mode) (q fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (x : Binary32) :
    Binary64 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    if odd then mul64M m (halfF m x) (f64w 0x3ff0000001000000) else f64w 0x3ff0000000001000
  else besY m q fm odd w ws S x

/-- The MathriIR of the correctly rounded programs. -/
def besCRIR (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult axIR (.word T))
    (if odd then .ite (.eq axIR (.word 0#32)) (v# 1) (cpExcIR H X (.rnd (besKIR q fm odd w ws S)))
      else cpExcIR H X (.rnd (besKIR q fm odd w ws S)))
    (.ite (.ult axIR (.word 0x7f800000#32)) (.flag .overflow (.f32 0x7f000000) (.ofBits (infE odd)))
      (.ite (.eq axIR (.word 0x7f800000#32)) (.ofBits (infE odd)) (.ofBits (.word 0x7fc00000#32)))))
where
  /-- `∞`, with the sign of `x` for an odd function. -/
  infE (odd : Bool) : Exp [.u32, .f32] .u32 :=
    if odd then .or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32) else .word 0x7f800000#32

/-- The model of `besCRIR`, in round-to-nearest. -/
def besCRF (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < T.toNat then
    if odd = true ∧ F32.wordOf x &&& 0x7fffffff#32 = 0#32 then x
    else rndM .nearest (zOf X (F32.wordOf x) (besK .nearest q fm odd w ws S x))
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then infF odd (F32.wordOf x)
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then infF odd (F32.wordOf x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- By the sign of `x` for an odd function, else the first. -/
def bySign (odd : Bool) (a b : Exp [.u32, .f32] (.tup [.f32, .f32])) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  if odd then .ite (.ult (v# 0) (.word 0x80000000#32)) a b else a

/-- The MathriIR of the interval programs. -/
def besInIR (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult axIR (.word T))
    (.ite (.eq axIR (.word 0#32))
      (if odd then .tcons (v# 1) (.tcons (v# 1) .tnil)
        else endsIR (.word 0x3f800000#32) (.word 0x3f800000#32))
      (if odd then .ite (.eq axIR (.word 1#32))
          (bySign odd (endsIR (.word 0#32) (.word 1#32)) (endsIR (.word 0x80000001#32) (.word 0x80000000#32)))
          (cpTail2IR H X (besKIR q fm odd w ws S))
        else cpTail2IR H X (besKIR q fm odd w ws S)))
    (.ite (.ult axIR (.word 0x7f800000#32))
      (bySign odd (endsIR (.word 0x7f7fffff#32) (.word 0x7f800000#32))
        (endsIR (.word 0xff800000#32) (.word 0xff7fffff#32)))
      (.ite (.eq axIR (.word 0x7f800000#32)) (endsIR (besCRIR.infE odd) (besCRIR.infE odd))
        (endsIR (.word 0x7fc00000#32) (.word 0x7fc00000#32)))))

/-- The model of `bySign`. -/
def bySignF (odd : Bool) (x : Binary32) (a b : Ends32) : Ends32 :=
  if odd = true ∧ ¬ (F32.wordOf x).toNat < (0x80000000#32).toNat then b else a

/-- The model of `besInIR`. -/
def besInF (m : Mode) (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < T.toNat then
    if F32.wordOf x &&& 0x7fffffff#32 = 0#32 then
      if odd then (x, x, ()) else (fw 0x3f800000#32, fw 0x3f800000#32, ())
    else if odd = true ∧ F32.wordOf x &&& 0x7fffffff#32 = 1#32 then
      bySignF odd x (fw 0#32, fw 1#32, ()) (fw 0x80000001#32, fw 0x80000000#32, ())
    else F32.tail2FM m (zOf X (F32.wordOf x) (besK m q fm odd w ws S x))
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    bySignF odd x (fw 0x7f7fffff#32, fw 0x7f800000#32, ()) (fw 0xff800000#32, fw 0xff7fffff#32, ())
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then
    (infF odd (F32.wordOf x), infF odd (F32.wordOf x), ())
  else (fw 0x7fc00000#32, fw 0x7fc00000#32, ())

theorem besKIR_evalM (m : Mode) (q fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) :
    (besKIR q fm odd w ws S).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x) (.cons x .nil)) = besK m q fm odd w ws S x := by
  have h := fun t X ax ux =>
    polyIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) q fm t X ax ux x w ws S
  unfold besKIR besK besY
  dsimp only
  cases odd <;>
  · simp only [Exp.evalM, Env.get, h, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true]
    split_ifs <;> rfl

/-- The ends of the listed binary64, or of `y`. -/
private theorem cpTail2_zOfM (m : Mode) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) :
    cpTail2FM m X ux y = F32.tail2FM m (zOf X ux y) := by
  unfold cpTail2FM zOf; cases cpLook X ux <;> rfl

section
variable {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
  (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
include hok

theorem besCR_run : (Fn1.mk name (besCRIR q fm odd T w ws S X H)).run = besCRF q fm odd T w ws S X := by
  funext x
  rw [← Fn1.runM_nearest]
  have h := besKIR_evalM .nearest q fm odd w ws S x
  unfold Fn1.runM besCRIR besCRF infF besCRIR.infE axIR
  dsimp only
  rw [← cpExc_zOf]
  cases odd <;>
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM _ hok, h, ite_true, ite_false,
      Bool.false_eq_true, false_and, true_and]
    split_ifs <;> rfl

theorem besIn_runM (m : Mode) : (Fn1I.mk name (besInIR q fm odd T w ws S X H)).runM m = fun x =>
    ((besInF m q fm odd T w ws S X x).1, (besInF m q fm odd T w ws S X x).2.1) := by
  funext x
  have h := besKIR_evalM m q fm odd w ws S x
  unfold Fn1I.runM besInIR besInF bySign bySignF infF besCRIR.infE axIR
  cases odd <;>
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTail2IR_evalM _ hok, h, endsIR, cpTail2_zOfM,
      ite_true, ite_false, Bool.false_eq_true, false_and, true_and, ite_not]
    split_ifs <;> rfl

end

end Mathri.Special.BesselI
