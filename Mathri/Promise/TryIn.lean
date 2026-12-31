/-
A fast path of an interval version for the directed modes (`Mathri.TryIn`): outside round-to-nearest the C
entry `MATHRI_RM_TRYI(T, f, params, args, g, args)` runs `g` in the caller's mode, with no change of mode, and
returns its ends unless the lower one is NaN, undecided; then it runs `f` in round-to-nearest (`f__rn`). It is
to an interval version what `Mathri.TryDir` is to a correctly rounded program.
-/
module

public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- What the program `f` behind `MATHRI_RM_TRYI` computes from `g`: the ends of `g`, or those of `f` where the
lower one of `g` is NaN (the C's `y.lo != y.lo`). -/
def InKind.orElse : {Fn : Type} → (k : InKind Fn) → k.RunTy → k.RunTy → k.RunTy
  | _, .f32, g, f => fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x
  | _, .f64, g, f => fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x
  | _, .f32x2, g, f => fun x y => if ExecFloat.Binary.isNaN (g x y).1 then f x y else g x y
  | _, .f64x2, g, f => fun x y => if ExecFloat.Binary.isNaN (g x y).1 then f x y else g x y
  | _, .f32n, g, f => fun x n => if ExecFloat.Binary.isNaN (g x n).1 then f x n else g x n
  | _, .f64n, g, f => fun x n => if ExecFloat.Binary.isNaN (g x n).1 then f x n else g x n
  | _, .f32x3, g, f => fun x y z => if ExecFloat.Binary.isNaN (g x y z).1 then f x y z else g x y z

/-- A program `fn` of the caller's mode for an interval version of the family `F`: in every mode its ends are
right, or the lower one is NaN. Where it is, `fn` must raise no flag but inexact. -/
structure TryIn where
  {Fn : Type}
  F : InFamily Fn
  onRun : F.progs.RunTy → Prop
  promise_iff : ∀ f, F.promise f ↔ onRun (F.progs.runM .nearest f)
  /-- Its name is the public one, `mathri_<func>_in`; it is printed hidden and guard-free as
  `mathri_<func>_in_any`. -/
  fn : Fn
  /-- Whatever interval version takes the arguments that `fn` leaves, the two together keep the promise. -/
  anyMode : ∀ (m : IR.Mode) (f : F.progs.RunTy), onRun f → onRun (F.progs.orElse (F.progs.runM m fn) f)
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String
  /-- A scalar specialization that agrees with `fn` for all inputs and modes,
  including the NaN requests to the fallback. -/
  scalar : Option {g : Fn // ∀ m, F.progs.runM m g = F.progs.runM m fn} := none

end Mathri
