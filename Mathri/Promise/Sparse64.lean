/-
A short expression for the small lanes of a directed binary64 program.
The certificate compares the result with the actual fast path, including signed zeros.
-/
module

public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

inductive Small64 where
  | sub (c : BitVec 64)
  | addSub (a b : BitVec 64)

/-- The emitter prints these operations in order, in the caller's mode. -/
def Small64.eval (f : Small64) (m : IR.Mode) (x : Binary64) : Binary64 :=
  match f with
  | .sub c => ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits c.toNat) x m
  | .addSub a b => ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits a.toNat)
      (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits b.toNat) x m) m

structure Sparse64 where
  cut : BitVec 64
  expr : Small64
  lanes : List Nat

/-- On the small lanes the test for the directed program succeeds, and the short
expression equals that program. The remaining lanes use the scalar entry. -/
structure Sparse64.Valid (s : Sparse64) (f : IR.Fn1D) (lo bound : BitVec 64) : Prop where
  zero : lo = 0#64
  inside : s.cut.toNat ≤ bound.toNat
  same : ∀ m x, alt64Cond s.cut x → f.runM m x = s.expr.eval m x

structure SparseMode64 where
  entry : AltMode64
  small : Sparse64
  valid : small.Valid entry.alt 0#64 entry.bound

structure SparseDir64 where
  entry : AltDir64
  small : Sparse64
  valid : small.Valid entry.alt entry.lo entry.bound

/-- A round-to-nearest entry that only copies a word on small arguments.
`none` copies the input, including its sign bit. -/
structure SmallRn64 where
  F : Family IR.Fn1D
  impl : Impl F
  cut : BitVec 64
  word : Option (BitVec 64)
  same : ∀ x, alt64Cond cut x → impl.fn.run x =
    match word with
    | none => x
    | some c => ExecFloat.Binary.ofNatBits c.toNat

end Mathri
