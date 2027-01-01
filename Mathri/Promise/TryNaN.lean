/-
Programs that outside round-to-nearest first try a program of the caller's mode, as `Mathri.TryMode`, where NaN is also a result: the
program `g` tried says "undecided" by the NaN of one word, `undW32` or `undW64`, and every other value of it, NaN included, is the
result (`MATHRI_RM_TRYN` in C). Without it a function with many arguments outside its domain, such as `digamma` at the negative
integers, would change the rounding mode for each of them.
-/
module

public import Mathri.Promise.Try

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- The words of the NaNs that say "undecided". -/
def undW32 : BitVec 32 := 0x7fc00001#32
def undW64 : BitVec 64 := 0x7ff8000000000001#64

namespace Kind

/-- Whether a result says "undecided". -/
def isUnd : {Fn : Type} → (k : Kind Fn) → k.Out → Bool
  | _, .f32, y | _, .f32x2, y | _, .f32n, y | _, .f32x3, y =>
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (show Binary32 from y)) == undW32
  | _, .f64, y | _, .f64x2, y | _, .f64n, y | _, .f64x3, y =>
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (show Binary64 from y)) == undW64

/-- What `f` does behind `MATHRI_RM_TRYN(T, f, args, g, args)` in the mode `m`. -/
def runTryN {Fn : Type} (k : Kind Fn) (f g : Fn) (m : IR.Mode) (d : k.Dom) : k.Out :=
  if m ≠ .nearest ∧ k.isUnd (k.runMD g m d) = false then k.runMD g m d else k.runD f d

end Kind

/-- `TryMode`, with `Kind.runTryN` in place of `Kind.runTry`. -/
structure TryModeN where
  {Fn : Type}
  F : Family Fn
  /-- The promise, of the results and the runs that fail. -/
  onRun : (F.progs.Dom → F.progs.Out) → (F.progs.Dom → Bool) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun (F.progs.runD f) (F.progs.failsD f) a
  impl : Impl F
  /-- The program of the caller's mode: printed hidden and guard-free, `MATHRI_IMPL_ALT`. -/
  alt : Fn
  anyMode : ∀ m : IR.Mode, m.InC → onRun (F.progs.runTryN impl.fn alt m) (F.progs.failsD impl.fn) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
