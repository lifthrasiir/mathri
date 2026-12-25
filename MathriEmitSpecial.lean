/-
Print the special functions (`Mathri.Registry.special`: `Mathri.Special`) as C into `DIR` (`c/` in
the repository, where it is committed), beside the library that `mathri-emit` prints:

* `mathri_special.h`: their public names, as `mathri.h` declares the library's;
* `special/`: the rest, as `mathri-emit` lays it out in `DIR` itself (`MathriEmit.lean`): `impl/`,
  `shared/`, `inline/`, `table/`, `internal.h`, `impls.c` (`mathri_special_impls`) and the manifests.

A program that calls a function or a table that has a file of its own in `DIR` runs that one: so
`mathri-emit` goes first, and this program again after any change it makes to those files. It
refuses to run when one of them is not what its programs call.

Usage: lake build Mathri.Emit.Library Mathri.Registry.Special Mathri.Registry.Tables, then
lake env lean --run MathriEmitSpecial.lean DIR
-/
import Mathri.Emit.Library
import Mathri.Registry.Special
import Mathri.Registry.Tables

open Mathri Mathri.Emit.Library

/-- The names of the tables. -/
instance : Tables := ⟨Registry.tables⟩

/-- The library of `Mathri.Registry.Special`. -/
instance : Lib where
  reg := Registry.special
  by_ := "MathriEmitSpecial.lean"
  name := some "special"
  doc := "/* The special functions of mathri, beside the functions of mathri.h, which this header includes:
   the same suffixes, promises and SPMD versions. */\n"

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: MathriEmitSpecial.lean DIR"; return 2
  emit dir

/-! What it prints rests on Lean's three axioms and `Mathri.TMD.*` alone, as `MathriEmit` checks. -/

open Lean Elab Command in
run_cmd do
  let ok (a : Name) : Bool :=
    a == ``propext || a == ``Classical.choice || a == ``Quot.sound || (`Mathri.TMD).isPrefixOf a
  let bad := (← collectAxioms ``main).filter (!ok ·)
  unless bad.isEmpty do throwError m!"axioms: {bad}"
