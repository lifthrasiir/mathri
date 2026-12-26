/-
Print every certified program and every public name as C into `DIR` (`c/` in the repository, where
it is committed), and list the programs for the tests. The C is split by what links together:

* `mathri.h`: the public names (and, with `MATHRI_IMPLS`, the programs and their enumeration);
* `internal.h`: what every file but the tables includes: `mathri.h`, `tables.h`, `prelude.h`, the
  vector layer, the declarations of the files below, and the macros that define the public names;
* not printed here but written by hand in `DIR`: `prelude.h` (what the printed C stands on: the
  build contract, the rounding-mode guard, the flags, the bit casts, the square root),
  `tables.h` (`MATHRI_HIDDEN`, all a table's file includes) and `shared/fail.c` (`mathri_fail`);
* `impl/<p>.c`: the program `mathri_<p>` (its FMA-free variant, its SPMD versions), the functions
  only it calls (`static`), and the public names that run it, each under the condition it runs it
  (`#if MATHRI_FMA`, `#if !MATHRI_FMA`), so that a public name brings in only its program;
* `shared/<f>.c`, `inline/<f>.h`, `table/<h>.c`: a function that several files call (a header when it
  is to be inlined), and each table, in a file of its own (`place`), external but hidden;
* `impls.c`: `mathri_impls` and `mathri_exports`, with `MATHRI_IMPLS`.

The binary32 programs go in `DIR/manifest.txt` (`name M p T` per line, `M` = `full` for every input,
`p` = `cr` for correct rounding), the binary64 ones in `DIR/manifest64.txt` (`name p T`), and those
of two arguments (`hypotf`, `hypot`, `atan2f`) in `DIR/manifest2.txt` (`name bits p T`), and those of
a float or double and an `int64_t` (`pownf`, `pown`) in `DIR/manifestn.txt` (same columns); `T` is `fma`
for a program that exists only with hardware FMA, `nofma` for one only without, `any` else. The public names are checked against
`abi/exports.txt` when it exists: a name it lists must stay, and stay on targets without FMA (`any`)
if it was there; new names are written to `DIR/exports.txt`, to be recorded there.

Usage: lake build mathri-emit && .lake/build/bin/mathri-emit DIR
`mathri-emit --check` reports every error of the registry and the names, and prints nothing; printing
checks the same first.

Programs and names (`Mathri.Registry`, `Mathri.Promise`):

* every program is printed under `mathri_impl_<name>` (`Mathri.Emit.implName`), static unless the
  tests ask for it (`MATHRI_IMPLS`): its own name says what it is, not what it is for;
* every family exports `mathri_<func>_cr` and `mathri_<func>_pN` for each `N` of `Mathri.grid`,
  whatever programs it has (no `_cr` for a family with `Family.noCR`, no `_pN`
  below its `Registry.Fam.minP`), with their
  SPMD versions `_xL`. Each is a call of the program of the
  first rung of the family's ladder for the target (with FMA or without) whose accuracy implies
  the name's (as `Mathri.pick`), one jump once compiled. A rung may run one program in scalar code
  and another in the SPMD versions (`Registry.rungAt`), each proved at an accuracy that implies the
  rung's; each program is printed once, however many rungs run it. Every program of a ladder must be
  chosen by some name. A family whose ladder is still empty has no public names, only its work
  versions;
* the work versions (`Fam.work`, `Fam.workNoFma`, `sinfDomain`, `cosfDomain`) are printed only with `MATHRI_IMPLS`,
  for tests and measurements, except one that another program runs outside round-to-nearest
  (`Registry.altModes32`): every build compiles that one, hidden.

Only values of `Mathri.Impl` (and `CertifiedSin`, `CertifiedCos` for the work versions on a domain)
are printed, and building one needs its proof, so this program does not build unless every proof
below it does, nor if a proof rests on an axiom beyond Lean's three and `Mathri.TMD.*` (`The axioms`,
at the end).

FMA: a family has two ladders (`Registry.Fam`): `ladder` for targets with hardware FMA
(`MATHRI_FMA`) and `ladderNoFma`, whose programs have no FMA, for targets without; each public name
runs what its ladder picks. A program of the FMA ladder alone is printed under `#if MATHRI_FMA`, one
of the FMA-free ladder alone under `#if !MATHRI_FMA`, one in both once. When both ladders hold
different programs under one name, which must promise the same (`progOf`), the first is printed
under `#if MATHRI_FMA` and the second under `#else`. A family whose FMA-free ladder is empty exists
only with FMA, and `mathri.h` declares it under the same condition. The manifests' `T` is then
`fma`, `nofma` for a program only without FMA, `any` else.

`MATHRI_IMPLS` also compiles `mathri_impls` (every program and SPMD version compiled, once) and
`mathri_exports` (every public name and the program it runs).

x86: `ladderX86` and `ladderNoFmaX86` take the place of the two ladders where `MATHRI_X86` holds. Only
the choice behind the public names differs: a program that only one side runs is compiled on the
other with `MATHRI_IMPLS` alone, for the tests.

The printer itself, with its checks, is `Mathri/Emit/Library.lean`. The special functions
(`Mathri.Registry.Special`) are not printed here: `MathriEmitSpecial.lean` adds them, after a run of
this program.
-/
import Mathri.Emit.Library
import Mathri.Registry
import Mathri.Registry.Tables

open Mathri Mathri.Emit Mathri.Emit.Library

/-- The names of the tables. -/
instance : Tables := ⟨Registry.tables⟩

/-- A work version of `sinf` on a domain. -/
def progSinM (c : Mathri.Sin.CertifiedSin) : Prog :=
  { name := c.fn.name, func := "sinf", is64 := false, acc := .p c.p, M := some c.M, work := true,
    theorem_ := c.theorem_, axiom_ := none, fma := c.fn.body.hasFma, code := printFn .f32 c.fn,
    vcode := printVec .f32 c.fn,
    nf := (NoFma.forSin c).map fun v => (printFn .f32 v.fn, printVec .f32 v.fn, v.theorem_),
    when := if c.fn.body.hasFma && (NoFma.forSin c).isNone then .fma else .any,
    bodies :=
      let bs := (c.fn :: (NoFma.forSin c).toList.map (·.fn)).map (⟨·.body⟩)
      ⟨bs, bs⟩ }

/-- A work version of `cosf` on a domain. -/
def progCosM (c : Mathri.Cos.CertifiedCos) : Prog :=
  { name := c.fn.name, func := "cosf", is64 := false, acc := .p c.p, M := some c.M, work := true,
    theorem_ := c.theorem_, axiom_ := none, fma := c.fn.body.hasFma, code := printFn .f32 c.fn,
    vcode := printVec .f32 c.fn,
    nf := (NoFma.forCos c).map fun v => (printFn .f32 v.fn, printVec .f32 v.fn, v.theorem_),
    when := if c.fn.body.hasFma && (NoFma.forCos c).isNone then .fma else .any,
    bodies :=
      let bs := (c.fn :: (NoFma.forCos c).toList.map (·.fn)).map (⟨·.body⟩)
      ⟨bs, bs⟩ }

/-- The library of `Mathri.Registry`. -/
instance : Lib where
  reg := Registry.library
  extra := Registry.sinfDomain.map progSinM ++ Registry.cosfDomain.map progCosM
  «over» := fun f => if f == "compoundn" then
      some Compoundn.F64.CR.Inst.compoundn_over.fn
    else none
  by_ := "mathri-emit"

def main (args : List String) : IO UInt32 := do
  run "mathri-emit" args

/-! ## The axioms

What this program prints rests on Lean's three axioms (`propext`, `Classical.choice`,
`Quot.sound`) and the table-maker's-dilemma axioms `Mathri.TMD.*`, nothing else (`README.md`).
Checked here, on `main` and so on every program it prints and its proof: this file does not compile
otherwise. `bv_decide`, for one, adds an axiom `….bv_decide.ax_…` for its native evaluation. -/

open Lean Elab Command in
run_cmd do
  let ok (a : Name) : Bool :=
    a == ``propext || a == ``Classical.choice || a == ``Quot.sound || (`Mathri.TMD).isPrefixOf a
  let bad := (← collectAxioms ``main).filter (!ok ·)
  unless bad.isEmpty do
    -- the certified functions (modules `Gen…`, `Inst`) and the registry entries that rest on them
    let env ← getEnv
    let mods := env.header.moduleNames
    let culprit (n : Name) : Bool := match env.getModuleIdxFor? n with
      | some i => match mods[i.toNat]? with
        | some m@(.str _ s) => m.getRoot == `Mathri && !n.isInternal &&
            (s.startsWith "Gen" || s == "Inst" || (`Mathri.Registry).isPrefixOf m)
        | _ => false
      | none => false
    let cs := env.constants.fold (init := #[]) fun acc n _ => if culprit n then acc.push n else acc
    let mut msg := m!"mathri-emit would print programs resting on axioms other than propext, \
      Classical.choice, Quot.sound and Mathri.TMD.*: {bad}\nThey rest on them:"
    for n in cs.qsort Name.lt do
      if (← collectAxioms n).any (!ok ·) then msg := msg ++ m!"\n  {n}"
    throwError msg
