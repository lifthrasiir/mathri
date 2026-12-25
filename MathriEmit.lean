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
-/
import Mathri.Emit.C
import Mathri.Emit.CVec
import Mathri.Registry
import Mathri.Registry.Tables

open Mathri Mathri.Emit

abbrev Code := Funs → Except String (Printed × Funs)

/-- When a line holds: on every target (`any`), only with hardware FMA, or only without. -/
inductive When | any | fma | nofma
  deriving BEq

/-- The processors a line holds on: all, x86 alone (`MATHRI_X86`), or all but x86. -/
inductive Arch | any | x86 | other
  deriving BEq

/-- A program as printed. -/
structure Prog where
  /-- Its own name, `mathri_<func>_<acc>[_<suffix>]`; printed as `implName name`. -/
  name : String
  func : String
  is64 : Bool
  acc : Acc
  /-- The domain `|x| ≤ M`, `none` for every input. -/
  M : Option ℚ := none
  /-- A work version: printed only with `MATHRI_IMPLS`. For a program both kinds of targets have
  (`when`), with hardware FMA; `nwork` says it without. -/
  work : Bool
  nwork : Bool := work
  /-- The processors whose public names run it; on the others it is printed only with
  `MATHRI_IMPLS`, as a work version. With hardware FMA, and `narch` without, as for `work`. -/
  arch : Arch := .any
  narch : Arch := arch
  /-- Its C signature: one argument, two, or one and an `int64_t`. -/
  sig : Sig := .one
  theorem_ : String
  axiom_ : Option String
  /-- Whether the program (`code`) has an FMA. -/
  fma : Bool
  /-- The targets that have it: both kinds (`code`, or `code` with FMA and `nf` without), only
  those with hardware FMA (`code`), or only those without (`code`, a program of an FMA-free ladder
  alone). -/
  when : When := .any
  /-- Whether it can fail (a `fail` node): then it is printed as `__n`, given the public name. -/
  fails : Bool := false
  code : Code
  vcode : Nat → Code
  /-- The theorem of the SPMD versions' program, when it is not the scalar one (`Registry.Rung.spmd`). -/
  vtheorem : Option String := none
  /-- The same for the FMA-free program (`nf`). -/
  nvtheorem : Option String := none
  /-- The axiom of the SPMD versions' program, when it is not the scalar one (`vtheorem`). -/
  vaxiom : Option String := none
  /-- The axiom of the FMA-free program (`nf`), and that of its SPMD versions' program when it is
  not the scalar one (`nvtheorem`). -/
  naxiom : Option String := none
  nvaxiom : Option String := none
  /-- The program of the FMA-free ladder under the same name, when it is another program: its
  definitions and its theorem, printed under `#else`. -/
  nf : Option (Code × (Nat → Code) × String)
  /-- An interval version (`mathri_<func>_in`, `Mathri.InFamily`): `acc` is not its promise. -/
  ival : Bool := false
  /-- The strict interval version whose ends the directed modes return (`Mathri.Dir32`,
  `Mathri.Dir32Of2`, `Mathri.Dir64`, `Mathri.Dir64Of2`): its public name and the theorem. -/
  dir : Option (String × String) := none
  /-- The theorem that the program keeps its promise in every rounding mode
  (`Mathri.Registry.anyModes32`, `anyModes32Of2`): it is printed without the rounding-mode
  guard. -/
  anyMode : Option String := none
  /-- The same for the FMA-free variant (`Mathri.Registry.anyModes32NoFma`): printed without the
  guard as well. -/
  nfAnyMode : Option String := none
  /-- The program run outside round-to-nearest in place of the guard and the theorem
  (`Mathri.Registry.altModes32`). -/
  alt : Option (String × String) := none
  /-- The same for the FMA-free program `nf` (`Mathri.Registry.altModes32NoFma`). -/
  nfAlt : Option (String × String) := none
  /-- The binary64 program run outside round-to-nearest on part of the domain in place of the
  guard, and the theorem (`Mathri.Registry.altModes64`). -/
  alt64 : Option (String × String) := none
  /-- The same for the FMA-free program `nf` (`Mathri.Registry.altModes64NoFma`). -/
  nfAlt64 : Option (String × String) := none
  /-- The fast path run in the caller's mode before the interval version of `dir` (with hardware
  FMA), and the theorem (`Mathri.Registry.altDirs64`). -/
  altDir64 : Option (String × String) := none
  /-- The theorem that the correctly rounded program rounds in every mode itself
  (`Mathri.Registry.crModes32`): it is printed without the guard and without a cold path. -/
  crMode : Option String := none
  /-- The same for the SPMD versions' program when it is not the scalar one
  (`Mathri.Registry.crModes32Spmd`): they are printed without the guard as well. -/
  vcrMode : Option String := none
  /-- The same for the FMA-free program `nf` (`Mathri.Registry.crModes32NoFma`): it is printed
  without the guard as well, its SPMD versions with it. -/
  nfCrMode : Option String := none
  /-- The same for the SPMD versions' program of `nf` when it is not the scalar one
  (`Mathri.Registry.crModes32SpmdNoFma`). -/
  nvcrMode : Option String := none

def lanesOf (is64 : Bool) : List Nat := if is64 then Vec.lanes64 else Vec.lanes32

def rtyOf (is64 : Bool) : String := if is64 then "double" else "float"

def vtyOf (is64 : Bool) (L : Nat) : String := if is64 then s!"mathri_f64x{L}" else s!"mathri_f32x{L}"

/-- The names of the tables (`Registry.tables`), or why they are none. -/
def tabNamesE : Except String TabNames := TabNames.ofList Registry.tables

/-- The names of the tables; `main` reports the error, if any. -/
def tabNames : TabNames := match tabNamesE with | .ok T => T | .error _ => {}

/-- The result type of a program, scalar or on `L` lanes: that of its arguments, or for an interval
version the pair (`Mathri.Emit.Vec.inTypes`). -/
def resOf (p : Prog) : Option Nat → String
  | none => if p.ival then s!"mathri_f{bitsOf' p.is64}_in" else rtyOf p.is64
  | some L => if p.ival then vtyOf p.is64 L ++ "_in" else vtyOf p.is64 L
where bitsOf' (is64 : Bool) : Nat := if is64 then 64 else 32

def printFn : {Fn : Type} → Kind Fn → Fn → Code
  | _, .f32, f => fun fs => fn1 { f with name := implName f.name } fs tabNames
  | _, .f64, f => fun fs => fn1d { f with name := implName f.name } fs tabNames
  | _, .f32x2, f => fun fs => fn2 { f with name := implName f.name } fs tabNames
  | _, .f64x2, f => fun fs => fn2d { f with name := implName f.name } fs tabNames
  | _, .f32n, f => fun fs => fn2n { f with name := implName f.name } fs tabNames
  | _, .f64n, f => fun fs => fn2nd { f with name := implName f.name } fs tabNames

def printVec : {Fn : Type} → Kind Fn → Fn → Nat → Code
  | _, .f32, f, L => fun fs => Vec.fn1 L { f with name := implName f.name } fs tabNames
  | _, .f64, f, L => fun fs => Vec.fn1d L { f with name := implName f.name } fs tabNames
  | _, .f32x2, f, L => fun fs => Vec.fn2 L { f with name := implName f.name } fs tabNames
  | _, .f64x2, f, L => fun fs => Vec.fn2d L { f with name := implName f.name } fs tabNames
  | _, .f32n, f, L => fun fs => Vec.fn2n L { f with name := implName f.name } fs tabNames
  | _, .f64n, f, L => fun fs => Vec.fn2nd L { f with name := implName f.name } fs tabNames

/-- The SPMD versions of a ladder entry named `name`: their code, and their program's theorem and
axiom when it is not the scalar one, checked to have the name and the promise of the scalar one, and
FMA only if that has it: the targets it is printed for are the scalar one's. -/
def spmdOf {Fn : Type} (F : Family Fn) (name : String) (m : Registry.Rung F) :
    Except String ((Nat → Code) × Option String × Option String) := do
  let k := F.progs
  match m.spmd with
  | none => pure (printVec k m.impl.fn, none, none)
  | some v =>
    if k.name v.fn != name then throw s!"{name}: its SPMD program is named {k.name v.fn}"
    if v.acc != m.impl.acc then throw s!"{name}: its SPMD program promises something else"
    if k.hasFma v.fn && !k.hasFma m.impl.fn then
      throw s!"{name}: its SPMD program has FMA, the scalar one has not"
    pure (printVec k v.fn, some v.theorem_, v.axiom_)

/-- Whether two codes print the same C, each from no functions printed yet. -/
def samePrint (a b : Code) : Bool :=
  match a #[], b #[] with
  | .ok (p, fs), .ok (q, gs) =>
    p.defn == q.defn && p.helpers == q.helpers &&
      fs.map (fun f => (f.name, f.proto, f.body)) == gs.map (fun f => (f.name, f.proto, f.body))
  | _, _ => false

/-- The program of a family under one name: the entry `m?` of the FMA ladder (or work versions) and
the entry `n?` of the FMA-free ones, either or both. Checked: the name is the family's; `n?` and its
SPMD program have no FMA; under one name, one promise (the name says the family and the accuracy);
every program that can fail carries the proof that no run fails. Printed once when both are the
same program, else `m?` under `#if MATHRI_FMA` and `n?` under `#else`; one alone only for its
targets. -/
def progOf {Fn : Type} (F : Family Fn) (work nwork : Bool) (m? n? : Option (Registry.Rung F)) :
    Except String Prog := do
  let k := F.progs
  let some e := m?.orElse fun _ => n? | throw s!"{F.name}: a program in neither ladder"
  let name := k.name e.impl.fn
  if !name.startsWith s!"mathri_{F.name}_" then throw s!"{name}: not a program of {F.name}"
  if let some n := n? then
    if k.name n.impl.fn != name then throw s!"{name}: paired with {k.name n.impl.fn}"
    for i in [some n.impl, n.spmd].filterMap id do
      if k.hasFma i.fn then throw s!"{name}: in the FMA-free ladder of {F.name}, with an FMA"
    if let some m := m? then
      if n.impl.acc != m.impl.acc then
        throw s!"{name}: promises something else with FMA and without (one name, one promise)"
  -- a program that can fail carries the proof that no run fails (or its family's promise says
  -- where a run may fail, `Family.mayFail`), and so do all its variants, which fail alike (the public
  -- names call them the same way)
  let fails := k.hasFail e.impl.fn
  for i in (m?.toList ++ n?.toList).flatMap fun x => [some x.impl, x.spmd].filterMap id do
    if k.hasFail i.fn != fails then throw s!"{name}: its variants differ in whether they can fail"
    if fails && i.noFail.isNone && F.mayFail.isNone then
      throw s!"{name}: can fail, without the proof that no run fails"
  let (vcode, vtheorem, vaxiom) ← spmdOf F name e
  let base : Prog :=
    { name, func := F.name, is64 := k.is64, acc := e.impl.acc, work, nwork,
      sig := Sig.of k.arity k.intArg, theorem_ := e.impl.theorem_, axiom_ := e.impl.axiom_,
      fma := k.hasFma e.impl.fn, fails, code := printFn k e.impl.fn, vcode, vtheorem, vaxiom,
      nf := none }
  match m?, n? with
  | some _, none => return { base with when := .fma }
  | none, _ => return { base with when := .nofma }
  | some m, some n =>
    let (nvcode, nvtheorem, nvaxiom) ← spmdOf F name n
    let ncode := printFn k n.impl.fn
    if !base.fma && samePrint base.code ncode then
      -- the same program in both ladders: printed once, for every target
      if n.impl.theorem_ != m.impl.theorem_ || nvtheorem != vtheorem ||
          n.impl.axiom_ != m.impl.axiom_ || nvaxiom != vaxiom then
        throw s!"{name}: the same program in both ladders, under other theorems or axioms"
      if !(lanesOf k.is64).all fun L => samePrint (vcode L) (nvcode L) then
        throw s!"{name}: the same program in both ladders, with other SPMD programs"
      return base
    return { base with
      nf := some (ncode, nvcode, n.impl.theorem_), nvtheorem := nvtheorem,
      naxiom := n.impl.axiom_, nvaxiom := nvaxiom }

def printInFn : {Fn : Type} → InKind Fn → Fn → Code
  | _, .f32, f => fun fs => fn1i { f with name := implName f.name } fs tabNames
  | _, .f32x2, f => fun fs => fn2i { f with name := implName f.name } fs tabNames
  | _, .f64x2, f => fun fs => fn2di { f with name := implName f.name } fs tabNames
  | _, .f64, f => fun fs => fn1di { f with name := implName f.name } fs tabNames
  | _, .f32n, f => fun fs => fn2ni { f with name := implName f.name } fs tabNames
  | _, .f64n, f => fun fs => fn2ndi { f with name := implName f.name } fs tabNames

def printInVec : {Fn : Type} → InKind Fn → Fn → Nat → Code
  | _, .f32, f, L => fun fs => Vec.fn1i L { f with name := implName f.name } fs tabNames
  | _, .f32x2, f, L => fun fs => Vec.fn2i L { f with name := implName f.name } fs tabNames
  | _, .f64x2, f, L => fun fs => Vec.fn2di L { f with name := implName f.name } fs tabNames
  | _, .f64, f, L => fun fs => Vec.fn1di L { f with name := implName f.name } fs tabNames
  | _, .f32n, f, L => fun fs => Vec.fn2ni L { f with name := implName f.name } fs tabNames
  | _, .f64n, f, L => fun fs => Vec.fn2ndi L { f with name := implName f.name } fs tabNames

/-- `c` with the cold path of the directed modes (`MATHRI_RM_DIR`, `MATHRI_RM_DIRV` on `L` lanes;
`MATHRI_RM_DIR2`, `MATHRI_RM_DIRV2` for two arguments) in place of the rounding-mode guard's
(`MATHRI_RM_RETRY`, `MATHRI_RM_RETRY2`): it returns the end of `g`, the public name of a strict
interval version, that the mode selects. A program that can fail (`MATHRI_RM_RETRYN2`) gets
`MATHRI_RM_DIRN2`, `MATHRI_RM_DIRVN2`, which take its name and ignore it: the directed modes run
only `g`, never the program. With `any` (`g` proved in every mode and printed without its guard,
`Mathri.Registry.anyModesIn`) it takes the variants `MATHRI_RM_DIRA…`, `MATHRI_RM_DIRVA…`, which run
`g` in the caller's mode with no write of the mode. -/
def dirCode (g o : String) (is64 two : Bool) (L : Option Nat) (c : Code) (int : Bool := false)
    (any : Bool := false) : Code := fun fs => do
  let (p, fs') ← c fs
  let n := if int then "I2" else if two then "2" else ""
  let (first, rest) := match p.defn.splitOn "\n" with
    | f :: r => (f, r)
    | [] => ("", [])
  -- a program that can fail (`MATHRI_RM_RETRYN2`): its directed modes ignore the name it takes
  let fl := if first.startsWith s!"MATHRI_RM_RETRYN{n}(" then "N" else ""
  let pre := s!"MATHRI_RM_RETRY{fl}{n}("
  if !first.startsWith pre || !first.endsWith ")" then
    throw s!"{g}: the directed modes of a program without the plain guard: {first}"
  -- the storage class could hold ", " itself (an attribute list): the other fields are read from
  -- the end
  let parts := ((first.drop pre.length).dropEnd 1).toString.splitOn ", "
  let k := if int then 3 else 2
  if parts.length < k + 1 then throw s!"{g}: an unexpected guard: {first}"
  let st := ", ".intercalate (parts.take (parts.length - k))
  let (ty, ni, f) ← match parts.drop (parts.length - k) with
    | [ty, f] => pure (ty, "", f)
    | [ty, ni, f] => pure (ty, ni ++ ", ", f)
    | _ => throw s!"{g}: an unexpected guard: {first}"
  let a := if any then "A" else ""
  let line := match L with
    | none => s!"MATHRI_RM_DIR{a}{fl}{n}({st}, {ty}, {ni}{f}, {g}, mathri_f{if is64 then 64 else 32}_in, {o})"
    | some L =>
      let I := if is64 then s!"mathri_i64x{L}" else s!"mathri_m32x{L}"
      s!"MATHRI_RM_DIRV{a}{fl}{n}({st}, {ty}, {ni}{I}, {f}, {g}_x{L}, {ty}_in)"
  return ({ p with defn := "\n".intercalate (line :: rest) }, fs')

/-- The overflow test of a family's directed modes, `O` of `MATHRI_RM_DIR` (c/internal.h): a C
expression of the arguments (`x`; `y` or `n`) that tells whether the exact result reaches `2^128`
(binary64: `2^1024`) in magnitude, where the end of the largest finite magnitude overflows too. The
C runs it in round-to-nearest (in the caller's mode with `MATHRI_RM_DIRA…`: every test below holds
in any mode, its only rounded operations being the halvings, whose rounding the reasons below
cover), only when one end of the interval version is infinite and the other finite (the exact
result is past the largest finite value). The exception flags are not stated in
Lean: the tests check them (tests/flags32.c, tests/flags_sample.c).
- `0`: the results of finite arguments stay below the largest finite value.
- `exp`, `exp2`, `sinh`, `cosh`: a threshold on `x`: the greatest binary64 below `ln 2^1024`, `1024`,
  and the greatest binary64 below `arsinh 2^1024` and `arcosh 2^1024` (the same one).
- `exp10`: `x ≥ 0x1.34413509f79ffp+8`, the least binary64 above `1024 log10 2`.
- `exp2m1`: `x > 1024`: `2^x - 1 ≥ 2^1024` from `log2 (2^1024 + 1)` up, and the least binary64 above
  `1024` is past it.
- `expm1`: the threshold of `exp`: `e^x - 1` stays below `2^1024` up to the greatest binary64 below
  `ln 2^1024` (by a relative `2^-45`), and the next binary64 is past `ln (2^1024 + 1)`.
- `exp10m1`: the threshold of `exp10`: `10^x - 1` is past `2^1024` already at the least binary64
  above `1024 log10 2`, and below `2^1024` (by a relative `2^-42`) at the binary64 before it.
- `log10`, `log1p`, `log2p1`, `log10p1`: `0`, as `log`.
- `acotf`, `logisticf`, `logitf`, `sindf`, `cosdf`, `tandf`, `secf`, `sechf`, `erfinvf`, `erfcinvf`,
  `ndtrif`, `log1mexpf`, `sincpif`, `asecf`: `0`, bounded far below `2^128` where finite. `log1pexpf`: `0`, since `log(1 + e^x)` is above the largest finite value only at that value, by less than its ulp: rounding
  up gives `+∞`, the upper end of the interval version, and the other modes do not overflow.
- `hypot`, `hypotf`: homogeneous, so the interval version on the halved arguments against `2^1023`
  (`2^127`); halving is exact but for a subnormal argument, which moves the result by far less than
  its distance to `2^1023`.
- `powf`, `powrf`: `|x|^y ≥ 2^128` exactly when `|x|^(y/2) ≥ 2^64`, from the interval version
  (`y/2` is exact: a subnormal `y` gives a result near 1). `pownf`: for `n` below `2^53` in
  magnitude from the binary64 `pown_in`, which never fails there: `|x|` is exact in binary64 and
  `2^128` a binary64 value, so the strict interval (`[v, v]`, or `x^n` strictly inside one ulp)
  cannot straddle it. A larger `n` overflows everywhere past the largest finite value: an
  `|x|^n > 1` with `|n| ≥ 2^31` is at least `(1 + 2^-23)^(2^31)` or `(1 - 2^-24)^(-2^31)`, past
  `e^128 > 2^128`. `pown`: the same as `powf` for an even `n` (`pown_in` on `n/2`), with `pow` for
  an odd `n` below `2^53` in magnitude (`n/2` exact). A larger odd `n` overflows past the largest
  finite value but at two magnitudes of `x`, listed: `|x^n|` in `(2^1024 (1 - 2^-53), 2^1024)` with
  `|n| > 2^53` needs `|log2 |x|| < 1024 / 2^53 = 2^-43`, i.e. `|x| = 1 + k 2^-52` with `k < 355` or
  `1 - k 2^-53` with `k < 710`, and for each such `x` only the `n` next to `1024 / log2 |x|` can
  land there. tests/pown_window.c enumerates all of them against MPFR: the odd `n` that do are
  `(0x1.fffffffffffffp-1, -6393154322601327475)` and `(0x1.ffffffffffffbp-1,
  -1278630864520265211)`, each for both signs of `x`.
- `rootnf`: only `n = -1` takes a finite `x` past the largest finite value (`|n| ≥ 2` keeps
  `|x|^(1/n)` within `2^75`, `n = 1` gives `x`), and `1/|x| ≥ 2^128` exactly when `|x| ≤ 2^-128`: the
  binary32 after `2^-128` gives `2^128/(1 + 2^-21)`, below the largest finite value.
- `i0f`, `i1f`, `sinhcf`: the first binary32 where `I₀` (`I₁`, `sinh(x)/x`) reaches `2^128`; the one before is below the largest
  finite value.
- `cscf`, `cothf`, `cotf`, `cschf`: `1/x + O(x)` near 0, below `2^30` elsewhere, so the test of `rootnf`
  but at `|x| = 2^-128` itself: `csc x` and `coth x` are past `1/x` there, `cot x` and `csch x` below it.
- `rootn`: as `rootnf`, with `1/|x| ≥ 2^1024` exactly when `|x| ≤ 2^-1024`.
- `tgamma`: `Γ(x) ≥ 2^1024` above `0x1.573fae561f647p+7`, and near the pole at 0, where
  `Γ(x) = 1/x - γ + O(x)`: for `0 < x < 2^-1024` (at `2^-1024` it is below `2^1024` by `γ`) and for
  `-2^-1024 ≤ x < 0`. Next to the other poles `|Γ(x)| < 2^54`.
- `lgamma`: `log |Γ(x)| ≥ 2^1024` above `0x1.754d9278b51a7p+1014`; a finite `x` below that stays
  below (every negative `x` of large magnitude is a pole).
- `compoundn`: `(1 + x)^n` is no power of a binary64, so the test is a certified program of its
  own, `compoundn_over` (`Mathri.Compoundn.certifiedOver`, proved in Lean unlike the tests above):
  whether `(1 + x)^n ≥ 2^1024`, or a failure where its estimate cannot tell. It fails nowhere
  `compoundn_cr` does not (`CompoundnNF64`): where `1 + x` is a binary64, by `pow_in_tmd`, and by
  `compoundn_over_tmd` for an odd `n` above `2046`.
- `compoundnf`: `(1 + x)^n` for `x ≥ 2^53` passes the largest finite value only for `n ≥ 2`, and then
  `n = 2` needs `x ≥ 2^64`, which gives `2^128` (`n = 1` gives at most `1 + max`). An even `n`:
  `(1 + x)^(n/2) ≥ 2^64` from the interval version, as `powf`. An odd `n` with `|x| ≥ 2^-29`: below
  `2^53` in magnitude, `1 + x` is exact in binary64, so the binary64 `pown_in`, as `pownf`; from
  `2^53` up, `|n·log2 (1 + x)| > 2^24`, so a result past the largest finite value is past `2^128`.
  An odd `n` with `|x| < 2^-29`: no `n` reaches `2^128` below `|x| = 2^-60`; above, with
  `|x| = m 2^-k` (`m < 2^24`) and `n x > 0` (the result is past the largest finite value), the
  result reaches `2^128` exactly when `|n|·m ≥ Θ = 128 ln 2 · 2^k · x/ln (1 + x)`
  `= 128 ln 2 (2^k + m x 2^k/2 ...)`, i.e. `|n|·m - ⌊128 ln 2 · 2^k⌋ > ⌊Θ - ⌊128 ln 2 · 2^k⌋⌋`: a
  binary64 estimate of `n x` decides outside `|n x - 128 ln 2| < 2^-21`; inside, the left side is
  below `2^62` in magnitude (64-bit words, mod `2^64`), and the right side, from 192 bits of
  `128 ln 2` and the series of `x/ln (1 + x)` to `x^3` in 64-bit fixed point and binary64, is
  within `2^-48` of the exact value. That is exact: `Θ` is at least `2^-30` from every integer for
  every such binary32 `x` (tests/compoundn_window.c enumerates them all, against MPFR). -/
def dirOverflow : String → Except String String
  | "sinf" | "cosf" | "tanf" | "atan2f" | "atan2pif" | "acotf" | "sin" | "cos" | "tan" | "sinpi" | "cospi"
  | "tanpi" | "log2" | "log" | "atan" | "asin" | "acos" | "atanpi" | "asinpi" | "acospi" | "tanh" | "asinh" | "acosh" | "atanh"
  | "atan2" | "atan2pi" | "logisticf" | "log1pexpf" | "logitf"
  | "sindf" | "cosdf" | "tandf" | "secf" | "sechf" | "erfinvf" | "erfcinvf" | "ndtrif"
  | "log1mexpf" | "sincpif" | "asecf" =>
      pure "0"
  | "sinhcf" => pure "mathri_fabsf(x) >= 0x1.77d5dcp6f"
  | "i0f" => pure "mathri_fabsf(x) >= 0x1.6f9a64p6f"
  | "i1f" => pure "mathri_fabsf(x) >= 0x1.6fa004p6f"
  | "cscf" | "cothf" => pure "mathri_fabsf(x) <= 0x1p-128f"
  | "cotf" | "cschf" => pure "mathri_fabsf(x) < 0x1p-128f"
  | "exp" => pure "x > 0x1.62e42fefa39efp+9"
  | "exp2" => pure "x >= 0x1p10"
  | "exp10" => pure "x >= 0x1.34413509f79ffp+8"
  | "exp2m1" => pure "x > 0x1p10"
  | "expm1" => pure "x > 0x1.62e42fefa39efp+9"
  | "exp10m1" => pure "x >= 0x1.34413509f79ffp+8"
  | "log10" => pure "0"
  | "log1p" => pure "0"
  | "log2p1" => pure "0"
  | "log10p1" => pure "0"
  | "tgamma" => pure "x > 0x1.573fae561f647p+7 || (x < 0x1p-1024 && x >= -0x1p-1024)"
  | "lgamma" => pure "x > 0x1.754d9278b51a7p+1014"
  | "sinh" | "cosh" => pure "mathri_fabs(x) > 0x1.633ce8fb9f87dp+9"
  | "hypot" => pure "mathri_hypot_in(x * 0.5, y * 0.5).lo >= 0x1p1023"
  | "hypotf" => pure "mathri_hypotf_in(x * 0.5f, y * 0.5f).lo >= 0x1p127f"
  | "powf" => pure "mathri_powf_in(mathri_fabsf(x), y * 0.5f).lo >= 0x1p64f"
  | "powrf" => pure "mathri_powrf_in(x, y * 0.5f).lo >= 0x1p64f"
  | "pow" => pure "mathri_pow_in(mathri_fabs(x), y * 0.5).lo >= 0x1p512"
  | "powr" => pure "mathri_powr_in(x, y * 0.5).lo >= 0x1p512"
  | "pownf" => pure ("n > -0x20000000000000 && n < 0x20000000000000 ? " ++
      "mathri_pown_in(mathri_fabs((double)x), n).lo >= 0x1p128 : 1")
  | "pown" => pure ("(n & 1) == 0 ? mathri_pown_in(mathri_fabs(x), n / 2).lo >= 0x1p512 : " ++
      "n > -0x20000000000000 && n < 0x20000000000000 ? " ++
      "mathri_pow_in(mathri_fabs(x), (double)n * 0.5).lo >= 0x1p512 : " ++
      "/* an odd |n| > 2^53: overflow but at the only two x^n in (DBL_MAX, 2^1024) " ++
      "(MathriEmit.dirOverflow, tests/pown_window.c) */ " ++
      "!((mathri_fabs(x) == 0x1.fffffffffffffp-1 && n == -6393154322601327475LL) || " ++
      "(mathri_fabs(x) == 0x1.ffffffffffffbp-1 && n == -1278630864520265211LL))")
  | "rootnf" => pure "n == -1 && mathri_fabsf(x) <= 0x1p-128f"
  | "rootn" => pure "n == -1 && mathri_fabs(x) <= 0x1p-1024"
  | "compoundn" => pure "mathri_compoundn_over(\"mathri_compoundn_cr\", x, (uint64_t)n) != 0"
  | "compoundnf" => pure ("x >= 0x1p53f ? n >= 2 : " ++
      "(n & 1) == 0 ? mathri_compoundnf_in(x, n / 2).lo >= 0x1p64f : " ++
      "mathri_fabsf(x) >= 0x1p-29f ? (n > -0x20000000000000 && n < 0x20000000000000 ? " ++
      "mathri_pown_in(1.0 + (double)x, n).lo >= 0x1p128 : 1) : " ++
      "/* |n|·m against 128 ln 2 · 2^k · x/ln(1 + x) (MathriEmit.dirOverflow) */ __extension__ ({ " ++
      "const uint64_t ov_n = n < 0 ? 0 - (uint64_t)n : (uint64_t)n; " ++
      "const float ov_x = mathri_fabsf(x); int ov_r; " ++
      "if (ov_x < 0x1p-60f || (x < 0) != (n < 0)) ov_r = 0; else { " ++
      "const double ov_d = (double)ov_n * (double)ov_x - 0x1.62e42fefa39efp+6; " ++
      "if (ov_d >= 0x1p-21) ov_r = 1; else if (ov_d <= -0x1p-21) ov_r = 0; else { " ++
      "const uint32_t ov_w = mathri_bits(ov_x); " ++
      "const uint64_t ov_m = (ov_w & 0x7fffff) | 0x800000; " ++
      "const int ov_j = (int)(ov_w >> 23) - 67; " ++
      "const uint64_t ov_i = 0xdf473de6af278eceu >> ov_j | (uint64_t)0x2c5c85f << 1 << (63 - ov_j); " ++
      "const uint64_t ov_f = 0x600fcbdabd03cd0cu >> ov_j | 0xdf473de6af278eceu << 1 << (63 - ov_j); " ++
      "const uint64_t ov_l = 0xb90bfbe8e7bcd5e4u * ov_m; " ++
      "const uint64_t ov_a0 = ov_l + mathri_umulhi64(0xf1d9cc01f97b57a0u, ov_m); " ++
      "const uint64_t ov_a = 88 * ov_m + mathri_umulhi64(0xb90bfbe8e7bcd5e4u, ov_m) + (ov_a0 < ov_l); " ++
      "uint64_t ov_ui = ov_a >> 1, ov_uf = ov_a0 >> 1 | ov_a << 63; " ++
      "if (x < 0) { ov_ui = ov_uf ? ~ov_ui : 0 - ov_ui; ov_uf = 0 - ov_uf; } " ++
      "uint64_t ov_t = ov_uf + ov_f; ov_ui += ov_t < ov_uf; ov_uf = ov_t; " ++
      "const double ov_e = 0x1.62e42fefa39efp+6 * (double)ov_m * (double)ov_x; " ++
      "const double ov_v = (x < 0 ? -ov_e : ov_e) * (double)ov_x / 24 - ov_e / 12 + 4; " ++
      "const uint64_t ov_vi = (uint64_t)ov_v; " ++
      "ov_t = ov_uf + (uint64_t)((ov_v - (double)ov_vi) * 0x1p64); " ++
      "ov_ui += ov_vi - 4 + (ov_t < ov_uf); " ++
      "ov_r = (int64_t)(ov_n * ov_m - ov_i) > (int64_t)ov_ui; } } ov_r; })")
  | f => throw s!"{f}: no overflow test for the directed modes (MathriEmit.dirOverflow)"

/-- A family's entry in `Mathri.Registry.dirs32`, `Mathri.Registry.dirs32Of2`,
`Mathri.Registry.dirs64` or `Mathri.Registry.dirs64Of2`: its name, the name of its interval family,
the public name of the interval version, its arguments, its format, the theorem and the list. -/
structure DirRef where
  func : String
  inName : String
  g : String
  two : Bool
  is64 : Bool
  theorem_ : String
  reg : String
  /-- The second argument is an integer (`Mathri.Dir32N`). -/
  int : Bool := false

def DirRef.of1 (d : Dir32) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, false, false,
   s!"Mathri.Dir32.isRound ({d.func} in Mathri.Registry.dirs32)", "dirs32", false⟩

def DirRef.of2 (d : Dir32Of2) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, false,
   s!"Mathri.Dir32Of2.isRound ({d.func} in Mathri.Registry.dirs32Of2)", "dirs32Of2", false⟩

def DirRef.of64 (d : Dir64) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, false, true,
   s!"Mathri.Dir64.isRound ({d.func} in Mathri.Registry.dirs64)", "dirs64", false⟩

def DirRef.of64Of2 (d : Dir64Of2) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64Of2.isRound ({d.func} in Mathri.Registry.dirs64Of2)", "dirs64Of2", false⟩

def DirRef.of64Of2F (d : Dir64Of2F) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64Of2F.isRound ({d.func} in Mathri.Registry.dirs64Of2F)", "dirs64Of2F", false⟩

def DirRef.ofN (d : Dir32N) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, false,
   s!"Mathri.Dir32N.isRound ({d.func} in Mathri.Registry.dirs32N)", "dirs32N", true⟩

def DirRef.ofN64 (d : Dir64N) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64N.isRound ({d.func} in Mathri.Registry.dirs64N)", "dirs64N", true⟩

/-- Every directed-mode entry: binary32 and binary64, of one argument, of two, and of a float and
an integer. -/
def dirRefs : List DirRef :=
  Registry.dirs32.map .of1 ++ Registry.dirs32Of2.map .of2 ++ Registry.dirs64.map .of64 ++
    Registry.dirs64Of2.map .of64Of2 ++ Registry.dirs64Of2F.map .of64Of2F ++
    Registry.dirs32N.map .ofN ++ Registry.dirs64N.map .ofN64

/-- Whether the interval version `g` runs in every mode without its guard
(`Mathri.Registry.anyModesIn`, `withAnyIn`): with hardware FMA, and without (no FMA-free variant
of its own, or one that an entry of `anyModesIn` proves too). -/
def inAnyDir (g : String) : Bool × Bool :=
  let fma := Registry.anyModesIn.any fun a => a.F.progs.name a.fn == g
  let nf := fma && Registry.inFams.any fun φ => φ.F.progs.name φ.impl.fn == g &&
    match φ.impl.nf with
    | none => true
    | some v => Registry.anyModesIn.any fun a => a.F.progs.name a.fn == g && a.implThm == v.theorem_
  (fma, nf)

/-- `p` with the directed modes of `d`, when it is the correctly rounded program of `d`'s family.
A program that can fail (`mathri_atan2_cr`) takes them too when it has two arguments: they run only
the interval version, which for `atan2` cannot fail (its family has no `InFamily.mayFail`), so
`Mathri.Dir64Of2.isRound` covers them; round-to-nearest still runs the program. `mathri_pow_cr`,
`mathri_powr_cr` and `mathri_pown_cr` take them from `pow_in`, `powr_in` and `pown_in`, which can
fail too (`Mathri.Dir64Of2F`, `Mathri.Dir64N`): a run that returns is the directed rounding, and
one that cannot decide stops in `mathri_fail`, where the round-to-nearest program can as well
(outside the exponents the searches cover). -/
def withDir (p : Prog) (d : Option DirRef) : Except String Prog := do
  let some d := d | return p
  if p.acc != .cr || p.work || p.ival then return p
  if p.is64 != d.is64 || p.sig != (if d.int then .int else if d.two then .two else .one) then
    throw s!"{p.name}: directed modes for a program that is not binary{if d.is64 then 64 else 32} of {if d.two then 2 else 1} argument(s)"
  if p.fails && p.sig != .two && p.sig != .int then
    throw s!"{p.name}: directed modes for a program that can fail, not of two arguments"
  let g := d.g
  if g != s!"mathri_{d.inName}_in" then throw s!"{g}: not the interval version of {d.inName}"
  let o ← dirOverflow d.func
  let (aF, aN) := inAnyDir g
  let wrap (any : Bool) (c : Code) (L : Option Nat) : Code := dirCode g o d.is64 d.two L c d.int any
  -- without an FMA-free variant of `p`, its program runs in both builds: with the FMA-free `g` too
  let aP := aF && (p.nf.isSome || aN)
  -- the overflow test that is a program of its own
  let withOver (c : Code) : Code := if d.func != "compoundn" then c else fun fs => do
    let (h, fs1) ← Mathri.Emit.fn2nd Mathri.Compoundn.F64.CR.Inst.compoundn_over.fn fs tabNames
    let (q, fs2) ← c fs1
    return ({ q with helpers := h.helpers ++ q.helpers, refs := q.refs ++ h.refs }, fs2)
  return { p with code := withOver (wrap aP p.code none),
                  vcode := fun L => wrap aP (p.vcode L) (some L),
                  nf := p.nf.map fun (c, v, t) =>
                    (withOver (wrap aN c none), fun L => wrap aN (v L) (some L), t),
                  dir := some (g, d.theorem_) }

/-- `c` without the rounding-mode guard (`MATHRI_RM_RETRY…`, `MATHRI_RM_ENTRY`): for a program proved
in every rounding mode. -/
def anyCode (n : String) (c : Code) : Code := fun fs => do
  let (p, fs') ← c fs
  let ls := p.defn.splitOn "\n"
  let keep := ls.filter fun l => !l.startsWith "MATHRI_RM_RETRY" && !l.startsWith "  MATHRI_RM_ENTRY("
  if ls.length != keep.length + 2 then throw s!"{n}: no plain rounding-mode guard to drop"
  return ({ p with defn := "\n".intercalate keep }, fs')

/-- The entries of `Mathri.Registry.crModes32` and `crModes64`: the program's name, its own theorem
and the theorem for the directed modes. -/
def crRefs : List (String × String × String) :=
  Registry.crModes32.map (fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)) ++
    Registry.crModes64.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The names of the binary64 programs of `crRefs` (from `Mathri.Registry.crModes64` or
`crModes64NoFma`). -/
def cr64Names : List String :=
  (Registry.crModes64 ++ Registry.crModes64NoFma).map fun c => c.F.progs.name c.impl.fn

/-- The entries of `Mathri.Registry.crModes32Spmd`: the program's name, the theorem of its SPMD
versions' program and the theorem for the directed modes. -/
def crSpmdRefs : List (String × String × String) :=
  Registry.crModes32Spmd.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The entries of `Mathri.Registry.crModes32NoFma`: the FMA-free program's name, its own theorem
and the theorem for the directed modes. -/
def crNfRefs : List (String × String × String) :=
  Registry.crModes32NoFma.map (fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)) ++
    Registry.crModes64NoFma.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The entries of `Mathri.Registry.crModes32SpmdNoFma`: the program's name, the theorem of the
FMA-free variant's SPMD program and the theorem for the directed modes. -/
def crNfSpmdRefs : List (String × String × String) :=
  Registry.crModes32SpmdNoFma.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- `p` without the rounding-mode guard when an entry of `Mathri.Registry.crModes32` proves that the
correctly rounded program rounds in every mode itself: the scalar program, and the SPMD versions
when they run the same program or one that an entry of `crModes32Spmd` proves the same of. An
FMA-free variant needs an entry of `crModes32NoFma` as well, and is then printed without the guard
too (scalar and SPMD; an SPMD program of its own needs an entry of `crModes32SpmdNoFma`). The
same for binary64 with `crModes64` and `crModes64NoFma`, which have no SPMD lists: SPMD versions
that run a program of their own keep the guard. -/
def withCR (p : Prog) : Except String Prog := do
  let some (_, implThm, t) := crRefs.find? (·.1 == p.name) | return p
  if p.is64 != cr64Names.contains p.name || p.sig != .one || p.ival || p.acc != .cr || p.work then
    throw s!"{p.name}: rounding in every mode for a program that is not a correctly rounded \
      program of one argument of the format of its list (crModes32 or crModes64)"
  if p.dir.isSome then throw s!"{p.name}: in Registry.crModes32 and with directed modes from an \
      interval version"
  let (nf, nfCrMode, nvcrMode) ← match p.nf, crNfRefs.find? (·.1 == p.name) with
    | none, none => pure (none, none, none)
    | some (c, v, nt), some (_, nThm, t') =>
      if nThm != nt then
        throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
      let nvcrMode ← match p.nvtheorem, crNfSpmdRefs.find? (·.1 == p.name) with
        | none, none => pure none
        | some vt, some (_, vThm, t'') =>
          if vThm != vt then
            throw s!"{p.name}: the FMA-free SPMD program proved in every mode is not the one printed"
          pure (some t'')
        | some _, none => throw s!"{p.name}: in Registry.crModes32NoFma with an SPMD program of \
            its own not in Registry.crModes32SpmdNoFma"
        | none, some _ => throw s!"{p.name}: in Registry.crModes32SpmdNoFma without an FMA-free \
            SPMD program of its own"
      pure (some (anyCode p.name c, fun L => anyCode p.name (v L), nt), some t', nvcrMode)
    | some _, none => throw s!"{p.name}: rounding in every mode with an FMA-free variant not in \
      Registry.crModes32NoFma"
    | none, some _ => throw s!"{p.name}: in Registry.crModes32NoFma without an FMA-free variant"
  if implThm != p.theorem_ then
    throw s!"{p.name}: the program proved in every mode is not the one printed"
  let (vcode, vcrMode) ← match p.vtheorem, crSpmdRefs.find? (·.1 == p.name) with
    | none, none => pure (fun L => anyCode p.name (p.vcode L), none)
    | none, some _ => throw s!"{p.name}: in Registry.crModes32Spmd without an SPMD program of its own"
    | some _, none => pure (p.vcode, none)
    | some vt, some (_, vThm, t') =>
      if vThm != vt then
        throw s!"{p.name}: the SPMD program proved in every mode is not the one printed"
      pure (fun L => anyCode p.name (p.vcode L), some t')
  return { p with
    code := anyCode p.name p.code, vcode, crMode := some t, vcrMode, nf, nfCrMode, nvcrMode }

/-- An entry of `Mathri.Registry.anyModes32` or `anyModes32Of2` (`two`): the program's name, its
own theorem and the theorem for every mode. -/
structure AnyRef where
  name : String
  implThm : String
  acc : Acc
  theorem_ : String
  two : Bool := false

def AnyRef.of (a : AnyMode32) : AnyRef :=
  ⟨a.F.progs.name a.impl.fn, a.impl.theorem_, a.impl.acc, a.theorem_, false⟩

def AnyRef.of2 (a : AnyMode32Of2) : AnyRef :=
  ⟨a.F.progs.name a.impl.fn, a.impl.theorem_, a.impl.acc, a.theorem_, true⟩

def anyRefs : List AnyRef := Registry.anyModes32.map .of ++ Registry.anyModes32Of2.map .of2

/-- The entries of `Mathri.Registry.anyModes32NoFma` and `anyModes32Of2NoFma`: FMA-free
variants. -/
def anyNfRefs : List AnyRef :=
  Registry.anyModes32NoFma.map .of ++ Registry.anyModes32Of2NoFma.map .of2

/-- `p` without the rounding-mode guard when an entry of `Mathri.Registry.anyModes32` (or
`anyModes32Of2`) proves it in every mode: the scalar program, and the SPMD versions when they run
the same program. Its FMA-free variant keeps the guard, unless an entry of
`Mathri.Registry.anyModes32NoFma` proves the variant in every mode too. A program of an FMA-free
ladder alone (`When.nofma`) is the program an entry of `anyModes32NoFma` proves. -/
def withAny (p : Prog) : Except String Prog := do
  let (a?, n?) := if p.when == .nofma then (anyNfRefs.find? (·.name == p.name), none)
    else (anyRefs.find? (·.name == p.name), anyNfRefs.find? (·.name == p.name))
  if a?.isNone && n?.isNone then return p
  let two := (a?.orElse fun _ => n?).any (·.two)
  if p.is64 || p.sig != (if two then .two else .one) || p.ival || p.dir.isSome || p.crMode.isSome then
    throw s!"{p.name}: every mode for a program that is not binary32 of \
      {if two then "two arguments" else "one argument"}"
  let mut q := p
  if let some a := a? then
    if a.implThm != p.theorem_ || a.acc != p.acc then
      throw s!"{p.name}: the program proved in every mode is not the one printed"
    let vcode := if p.vtheorem.isNone then fun L => anyCode p.name (p.vcode L) else p.vcode
    q := { q with code := anyCode p.name p.code, vcode, anyMode := some a.theorem_ }
  if let some n := n? then
    let some (c, v, t) := p.nf
      | throw s!"{p.name}: an FMA-free variant proved in every mode, but none printed"
    if n.implThm != t || n.acc != p.acc then
      throw s!"{p.name}: the FMA-free variant proved in every mode is not the one printed"
    let v' := if p.nvtheorem.isNone then fun L => anyCode p.name (v L) else v
    q := { q with nf := some (anyCode p.name c, v', t), nfAnyMode := some n.theorem_ }
  return q

/-- The entries of `Mathri.Registry.anyModesIn`: interval versions proved in every mode. -/
def inAnyRefs : List AnyRef :=
  Registry.anyModesIn.map fun a => ⟨a.F.progs.name a.fn, a.implThm, .cr, a.theorem_, false⟩

/-- The interval version `p` without the rounding-mode guard when an entry of
`Mathri.Registry.anyModesIn` proves it in every mode: the scalar program and its SPMD versions
(which run the same program). Its FMA-free variant keeps the guard, unless another entry (its
`implThm` the variant's theorem) proves the variant in every mode too. -/
def withAnyIn (p : Prog) : Except String Prog := do
  let rs := inAnyRefs.filter (·.name == p.name)
  if rs.isEmpty then return p
  if !p.ival then throw s!"{p.name}: in Registry.anyModesIn, but no interval version"
  let some a := rs.find? (·.implThm == p.theorem_)
    | throw s!"{p.name}: the interval version proved in every mode is not the one printed"
  let mut q := { p with code := anyCode p.name p.code, vcode := fun L => anyCode p.name (p.vcode L),
                        anyMode := some a.theorem_ }
  if let some (c, v, t) := p.nf then
    if let some n := rs.find? (·.implThm == t) then
      q := { q with nf := some (anyCode p.name c, fun L => anyCode p.name (v L), t),
                    nfAnyMode := some n.theorem_ }
  for r in rs do
    if r.implThm != p.theorem_ && p.nf.map (·.2.2) != some r.implThm then
      throw s!"{p.name}: an interval version proved in every mode is not one printed"
  return q

/-- `c` with `MATHRI_RM_ALT(g, x)` (`MATHRI_RM_ALT(g, x, y)` for a program of two arguments,
`two`) in place of the rounding-mode guard, `g` declared before it: for a program run as `g`
outside round-to-nearest. -/
def altCode (n g : String) (c : Code) (two : Bool := false) : Code := fun fs => do
  let (p, fs') ← c fs
  let pre := if two then "MATHRI_RM_RETRY2(MATHRI_IMPL, " else "MATHRI_RM_RETRY(MATHRI_IMPL, "
  let args := if two then "x, y" else "x"
  let mut out : Array String := #[]
  let mut k := 0
  for l in p.defn.splitOn "\n" do
    if l.startsWith pre then
      let ty := ((l.drop pre.length).toString.splitOn ", ").head!
      let ps := if two then s!"{ty} x, {ty} y" else s!"{ty} x"
      out := out.push s!"MATHRI_IMPL_ALT {ty} {g}({ps});"
      k := k + 1
    else if l.startsWith "  MATHRI_RM_ENTRY(" then
      if !l.endsWith s!", {args});" then
        throw s!"{n}: a guard of a program of {if two then "two arguments" else "one argument"} expected"
      out := out.push s!"  MATHRI_RM_ALT({g}, {args});"
      k := k + 1
    else out := out.push l
  if k != 2 then throw s!"{n}: no plain rounding-mode guard to replace"
  return ({ p with defn := "\n".intercalate out.toList }, fs')

/-- `c` defined with `MATHRI_IMPL_ALT`, hidden rather than static: for a program that others run
outside round-to-nearest. -/
def altTargetCode (n : String) (c : Code) : Code := fun fs => do
  let (p, fs') ← c fs
  let ls := p.defn.splitOn "\n"
  let out := ls.map fun l => if l.startsWith "MATHRI_IMPL " then
    "MATHRI_IMPL_ALT " ++ (l.drop "MATHRI_IMPL ".length).toString else l
  if out == ls then throw s!"{n}: no MATHRI_IMPL definition"
  return ({ p with defn := "\n".intercalate out }, fs')

/-- An entry of `Mathri.Registry.altModes32` or `altModes32Of2` (`two`). -/
structure AltRef where
  name : String
  implThm : String
  acc : Acc
  alt : AnyRef
  theorem_ : String
  two : Bool := false

def AltRef.of (a : AltMode32) : AltRef :=
  ⟨a.F.progs.name a.impl.fn, a.impl.theorem_, a.impl.acc, .of a.alt, a.theorem_, false⟩

def AltRef.of2 (a : AltMode32Of2) : AltRef :=
  ⟨a.F.progs.name a.impl.fn, a.impl.theorem_, a.impl.acc, .of2 a.alt, a.theorem_, true⟩

def altRefs : List AltRef := Registry.altModes32.map .of ++ Registry.altModes32Of2.map .of2

/-- The entries of `Mathri.Registry.altModes32NoFma` and `altModes32Of2NoFma`: programs of
FMA-free ladders. -/
def altNfRefs : List AltRef :=
  Registry.altModes32NoFma.map .of ++ Registry.altModes32Of2NoFma.map .of2

/-- `p` running, outside round-to-nearest, the program of `Mathri.Registry.altModes32` in place of
the guard: the scalar program, and the SPMD versions when they run the same program. The FMA-free
program under its name (`nf`, or `p` itself when only FMA-free ladders have it) does the same with
an entry of `Mathri.Registry.altModes32NoFma`, whose fallback is an FMA-free program proved in
every mode (`anyModes32NoFma`, or a program of both ladders in `anyModes32`: `main` checks that it
is guard-free without FMA); without one it keeps the guard. The fallback may also be a correctly
rounded program that rounds in every mode itself (`crModes32`, `crModes32NoFma`, matched by its own
theorem): correct rounding in every mode is the weaker promise in every mode too. A program of both
ladders alike takes the entry of `altModes32` in both. A program whose SPMD versions run a program
of their own (`Registry.progV`) takes no entry: those would keep the guard and, outside
round-to-nearest, return other results than the scalar function. -/
def withAlt (p : Prog) : Except String Prog := do
  let a? := if p.when == .nofma then none else altRefs.find? (·.name == p.name)
  let n? := altNfRefs.find? (·.name == p.name)
  if a?.isNone && n?.isNone then return p
  let two := (a?.map (·.two)).getD false || (n?.map (·.two)).getD false
  if p.is64 || p.sig != (if two then .two else .one) || p.ival || p.dir.isSome || p.crMode.isSome then
    throw s!"{p.name}: a fallback for a program that is not binary32 of one argument (two: \
      altModes32Of2)"
  let mut q := p
  if let some a := a? then
    if a.implThm != p.theorem_ || a.acc != p.acc then
      throw s!"{p.name}: the program proved in every mode is not the one printed"
    if p.anyMode.isSome then throw s!"{p.name}: a fallback for a program proved in every mode"
    if !anyRefs.any (fun r => r.name == a.alt.name && r.theorem_ == a.alt.theorem_) &&
        !crRefs.any (fun r => r.1 == a.alt.name && r.2.1 == a.alt.implThm) then
      throw s!"{p.name}: its fallback {a.alt.name} is in neither Registry.anyModes32 nor \
        Registry.crModes32"
    if p.vtheorem.isSome then
      throw s!"{p.name}: a fallback, but its SPMD versions run a program of their own"
    let g := implName a.alt.name
    q := { q with code := altCode p.name g p.code two,
                  vcode := fun L => altCode p.name s!"{g}_x{L}" (p.vcode L) two,
                  alt := some (a.alt.name, a.theorem_) }
  if let some n := n? then
    if n.acc != p.acc then
      throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
    if !(anyNfRefs ++ anyRefs).any (fun r => r.name == n.alt.name && r.theorem_ == n.alt.theorem_) &&
        !(crNfRefs ++ crRefs).any (fun r => r.1 == n.alt.name && r.2.1 == n.alt.implThm) then
      throw s!"{p.name}: its FMA-free fallback {n.alt.name} is in none of Registry.anyModes32NoFma, \
        Registry.anyModes32, Registry.crModes32NoFma and Registry.crModes32"
    let g := implName n.alt.name
    match p.when, p.nf with
    | .nofma, _ =>
      if n.implThm != p.theorem_ then
        throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
      if p.anyMode.isSome then throw s!"{p.name}: a fallback for a program proved in every mode"
      if p.vtheorem.isSome then
        throw s!"{p.name}: an FMA-free fallback, but its SPMD versions run a program of their own"
      q := { q with code := altCode p.name g p.code two,
                    vcode := fun L => altCode p.name s!"{g}_x{L}" (p.vcode L) two,
                    alt := some (n.alt.name, n.theorem_) }
    | _, some (c, v, t) =>
      if n.implThm != t then
        throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
      if p.nfAnyMode.isSome then
        throw s!"{p.name}: a fallback for an FMA-free program proved in every mode"
      if p.nvtheorem.isSome then
        throw s!"{p.name}: an FMA-free fallback, but its SPMD versions run a program of their own"
      q := { q with nf := some (altCode p.name g c two, fun L => altCode p.name s!"{g}_x{L}" (v L) two, t),
                    nfAlt := some (n.alt.name, n.theorem_) }
    | _, none =>
      throw s!"{p.name}: in Registry.altModes32NoFma, but the same program in both ladders: \
        list it in Registry.altModes32"
  return q

/-- An entry of `Mathri.Registry.altModes64` or `altModes64NoFma`. -/
structure Alt64Ref where
  name : String
  implThm : String
  acc : Acc
  alt : IR.Fn1D
  bound : BitVec 64
  theorem_ : String

def Alt64Ref.of (a : AltMode64) : Alt64Ref :=
  ⟨a.F.progs.name a.impl.fn, a.impl.theorem_, a.impl.acc, a.alt, a.bound, a.theorem_⟩

def alt64Refs : List Alt64Ref := Registry.altModes64.map .of

def alt64NfRefs : List Alt64Ref := Registry.altModes64NoFma.map .of

/-- `c` (the program `n`, or its SPMD version on `L` lanes) with `MATHRI_RM_ALT64` in place of the
rounding-mode guard: outside round-to-nearest, `a.alt` (printed by `gc` after it, guard-free) when
`|x|`'s word is below `a.bound` (on every lane), and otherwise `n`'s `__rn` (scalar) or the scalar
program lane by lane, which gives the scalar function's results. -/
def alt64Code (n : String) (a : Alt64Ref) (L : Option Nat) (c gc : Code)
    (lo : Option (BitVec 64) := none) : Code := fun fs => do
  let (p, fs1) ← c fs
  let (g, fs2) ← anyCode a.alt.name gc fs1
  let gname := implName a.alt.name ++ (L.map (s!"_x{·}")).getD ""
  let b := s!"UINT64_C(0x{String.ofList (Nat.toDigits 16 a.bound.toNat)})"
  let hex (w : BitVec 64) := s!"UINT64_C(0x{String.ofList (Nat.toDigits 16 w.toNat)})"
  let entry := match L, lo with
    | none, some lo => s!"  MATHRI_RM_ALTDIR64({implName n}, {gname}, {hex lo}, {b}, x);"
    | none, none => s!"  MATHRI_RM_ALT64({implName n}, {gname}, {b}, x);"
    | some L, _ => s!"  MATHRI_RM_ALT64V({implName n}, {gname}, {b}, {L}, x);"
  let some gdecl := (g.defn.splitOn "\n").find? (·.startsWith "MATHRI_IMPL ")
    | throw s!"{n}: no definition of {gname}"
  let mut out : Array String := #[]
  let mut k := 0
  for l in p.defn.splitOn "\n" do
    if l.startsWith "  MATHRI_RM_ENTRY(" then
      if !l.endsWith ", x);" then throw s!"{n}: a guard of a program of one argument expected"
      out := out.push entry
      k := k + 1
    else if l.startsWith "MATHRI_IMPL " then
      out := out.push ((gdecl.dropEnd 2).toString ++ ";")
      out := out.push l
    else out := out.push l
  if k != 1 then throw s!"{n}: no plain rounding-mode guard to replace"
  return ({ p with helpers := p.helpers ++ g.helpers, defn := "\n".intercalate out.toList ++ g.defn,
                   refs := p.refs ++ g.refs }, fs2)

/-- `p` running, outside round-to-nearest, the program of `Mathri.Registry.altModes64` on part of
the domain in place of the guard (`alt64Code`): the scalar program and the SPMD versions, which
then run the program's SPMD versions. The FMA-free program does the same with an entry of
`Mathri.Registry.altModes64NoFma`. -/
def withAlt64 (p : Prog) : Except String Prog := do
  let a? := if p.when == .nofma then none else alt64Refs.find? (·.name == p.name)
  let n? := alt64NfRefs.find? (·.name == p.name)
  if a?.isNone && n?.isNone then return p
  if !p.is64 || p.sig != .one || p.ival || p.dir.isSome || p.alt.isSome then
    throw s!"{p.name}: a binary64 fallback for a program that is not binary64 of one argument"
  let gc (a : Alt64Ref) : Code := printFn .f64 a.alt
  let gv (a : Alt64Ref) (L : Nat) : Code := printVec .f64 a.alt L
  let mut q := p
  if let some a := a? then
    if a.implThm != p.theorem_ || a.acc != p.acc then
      throw s!"{p.name}: the program run outside round-to-nearest is not the one printed"
    if p.vtheorem.isSome then
      throw s!"{p.name}: a binary64 fallback, but its SPMD versions run a program of their own"
    q := { q with code := alt64Code p.name a none p.code (gc a),
                  vcode := fun L => alt64Code p.name a (some L) (p.vcode L) (gv a L),
                  alt64 := some (implName a.alt.name, a.theorem_) }
  if let some n := n? then
    if n.acc != p.acc then
      throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
    match p.when, p.nf with
    | .nofma, _ =>
      if n.implThm != p.theorem_ then
        throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
      q := { q with code := alt64Code p.name n none p.code (gc n),
                    vcode := fun L => alt64Code p.name n (some L) (p.vcode L) (gv n L),
                    alt64 := some (implName n.alt.name, n.theorem_) }
    | _, some (c, v, t) =>
      if n.implThm != t then
        throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
      if p.nvtheorem.isSome then
        throw s!"{p.name}: a binary64 fallback, but its SPMD versions run a program of their own"
      q := { q with nf := some (alt64Code p.name n none c (gc n),
                                fun L => alt64Code p.name n (some L) (v L) (gv n L), t),
                    nfAlt64 := some (implName n.alt.name, n.theorem_) }
    | _, none =>
      throw s!"{p.name}: in Registry.altModes64NoFma, but the same program in both ladders"
  return q

/-- `p` with the fast path of `Mathri.Registry.altDirs64` for its directed modes (`withDir`): the
scalar program with hardware FMA runs it first outside round-to-nearest, on `|x|`'s word in
`[lo, bound)`, and takes the interval version when it returns NaN (`MATHRI_RM_ALTDIR64`, through
`alt64Code`). The SPMD versions and the FMA-free program keep the interval version alone. -/
def withAltDir64 (p : Prog) : Except String Prog := do
  let some (g, _) := p.dir | return p
  let some a := Registry.altDirs64.find? (fun a => s!"mathri_{a.func}_in" == g) | return p
  if !p.is64 || p.sig != .one || p.acc != .cr || p.when == .nofma || (p.when == .any && p.nf.isNone) then
    throw s!"{p.name}: a fast path for the directed modes of a program that is not binary64 of one \
      argument, correctly rounded, with an FMA-free program of its own"
  let r : Alt64Ref := ⟨p.name, p.theorem_, p.acc, a.alt, a.bound, a.theorem_⟩
  return { p with code := alt64Code p.name r none p.code (printFn .f64 a.alt) (some a.lo),
                  altDir64 := some (implName a.alt.name, a.theorem_) }

/-- The program of an interval version, checked to have its name and no `fail` node. -/
def progOfIn {Fn : Type} (F : InFamily Fn) (i : InImpl F) : Except String Prog := do
  let k := F.progs
  let name := k.name i.fn
  if name != s!"mathri_{F.name}_in" then throw s!"{name}: not the interval version of {F.name}"
  -- only a family whose promise says where a run may fail (`InFamily.mayFail`) can fail
  let fails := k.hasFail i.fn
  if fails && F.mayFail.isNone then throw s!"{name}: an interval version that can fail"
  if let some v := i.nf then
    if k.name v.fn != name then throw s!"{name}: its FMA-free variant is named {k.name v.fn}"
    if k.hasFma v.fn then throw s!"{name}: its FMA-free variant uses FMA"
    if k.hasFail v.fn != fails then throw s!"{name}: its variants differ in whether they can fail"
    if !k.hasFma i.fn then throw s!"{name}: an FMA-free variant of a program without FMA"
  return { name, func := F.name, is64 := k.is64, acc := .cr, work := false,
           sig := Sig.of k.arity k.intArg,
           theorem_ := i.theorem_, axiom_ := i.axiom_, fma := k.hasFma i.fn,
           when := if k.hasFma i.fn && i.nf.isNone then .fma else .any,
           code := printInFn k i.fn, vcode := printInVec k i.fn,
           nf := i.nf.map fun v => (printInFn k v.fn, printInVec k v.fn, v.theorem_),
           naxiom := i.axiom_, ival := true,
           fails }

/-- A work version of `sinf` on a domain. -/
def progSinM (c : Mathri.Sin.CertifiedSin) : Prog :=
  { name := c.fn.name, func := "sinf", is64 := false, acc := .p c.p, M := some c.M, work := true,
    theorem_ := c.theorem_, axiom_ := none, fma := c.fn.body.hasFma, code := printFn .f32 c.fn,
    vcode := printVec .f32 c.fn,
    nf := (NoFma.forSin c).map fun v => (printFn .f32 v.fn, printVec .f32 v.fn, v.theorem_),
    when := if c.fn.body.hasFma && (NoFma.forSin c).isNone then .fma else .any }

/-- A work version of `cosf` on a domain. -/
def progCosM (c : Mathri.Cos.CertifiedCos) : Prog :=
  { name := c.fn.name, func := "cosf", is64 := false, acc := .p c.p, M := some c.M, work := true,
    theorem_ := c.theorem_, axiom_ := none, fma := c.fn.body.hasFma, code := printFn .f32 c.fn,
    vcode := printVec .f32 c.fn,
    nf := (NoFma.forCos c).map fun v => (printFn .f32 v.fn, printVec .f32 v.fn, v.theorem_),
    when := if c.fn.body.hasFma && (NoFma.forCos c).isNone then .fma else .any }

def ratStr (q : ℚ) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def accStr : Acc → String
  | .cr => "correctly rounded"
  | .p n => s!"within 2^{n} ulp"

/-- What a program promises, in words. -/
def promStr (p : Prog) : String := if p.ival then "an enclosure" else accStr p.acc

/-- The theorem and its axiom, for the C. -/
def lean (thm : String) (ax : Option String) : String :=
  match ax with
  | some a => s!"Lean: {thm} (axiom: {a})"
  | none => s!"Lean: {thm}"

/-! ## The files -/

/-- A file of the output: the one of a program (`impl/<p>.c`), or the own file of a function or
table (`shared/<f>.c`, `inline/<f>.h`, `table/<f>.c`). -/
inductive Unit' | prog (p : String) | own (f : String)
  deriving BEq, Hashable, Inhabited

/-- The file of each function and table of `funs`, given the functions and tables each program
names (`progs`): a table has its own file; a function named from one file only goes in that file
(`static`), except a function that is not `hot` named from a header (it would be compiled into
every file including it); every other function has its own file, a header for a `hot` one (to be
inlined, it must be visible where it is called), else a source file. A function comes after the
functions it names in `funs`, so the files naming it are known when it is placed. -/
def place (funs : Funs) (progs : Array (String × Array String)) : Std.HashMap String Unit' := Id.run do
  let hotOf : Std.HashMap String Bool := funs.foldl (fun m f => m.insert f.name (f.hint == some .hot)) {}
  let mut by_ : Std.HashMap String (Array Unit') := {}
  let add (m : Std.HashMap String (Array Unit')) (n : String) (u : Unit') :=
    let us := m.getD n #[]
    if us.contains u then m else m.insert n (us.push u)
  for (p, rs) in progs do
    for r in rs do by_ := add by_ r (.prog p)
  let mut out : Std.HashMap String Unit' := {}
  for f in funs.reverse do
    let us := by_.getD f.name #[]
    let u : Unit' := match f.hint, us.toList with
      | none, _ => .own f.name
      | some _, [.prog p] => .prog p
      | some h, [.own g] => if h == .hot || !hotOf.getD g false then .own g else .own f.name
      | _, _ => .own f.name
    out := out.insert f.name u
    for r in f.refs do by_ := add by_ r u
  return out

/-- The path of the own file of `f`, from the output directory. -/
def ownPath (f : Fun) : String := match f.hint with
  | none => s!"table/{(f.name.drop 4).toString}.c"
  | some .hot => s!"inline/{f.name}.h"
  | some _ => s!"shared/{f.name}.c"

/-- The attributes of a function or table with its own source file: external, but hidden from a
shared library. -/
def Mathri.Emit.Fun.externAttr (f : Fun) : String := match f.hint with
  | some .cold => "MATHRI_HIDDEN MATHRI_NOINLINE MATHRI_COLD "
  | _ => "MATHRI_HIDDEN "

/-- Its definition, in its own file. -/
def Mathri.Emit.Fun.hidden (f : Fun) : String := f.externAttr ++ f.proto ++ f.body

/-- Its declaration, in `internal.h`. -/
def Mathri.Emit.Fun.decl (f : Fun) : String :=
  f.struct_ ++ f.externAttr ++ (if f.hint.isNone then "extern " else "") ++ f.proto ++ ";\n"

/-- `text` under `#if MATHRI_FMA` when `fma`. -/
def fmaIf (fma : Bool) (text : String) : String :=
  if fma then "#if MATHRI_FMA\n" ++ text ++ "#endif\n" else text

def genLine : String := "/* Generated by mathri-emit. Do not edit. */\n"

/-- The beginning of a file of `unit`: `internal.h`, then the headers of the functions its own
functions (`own`, in the order of `funs`) and its main text name (`refs`), then those functions,
`static`. -/
def unitHead (funs : Funs) (pl : Std.HashMap String Unit') (unit : Unit') (refs : Array String)
    (up : String) : String := Id.run do
  let own := funs.filter fun f => pl.get? f.name == some unit && unit != .own f.name
  let named := own.foldl (fun acc f => acc ++ f.refs) refs
  let mut incs := ""
  for f in funs do
    if f.hint == some .hot && pl.get? f.name == some (.own f.name) && named.contains f.name &&
        unit != .own f.name then
      incs := incs ++ s!"#include \"{up}{ownPath f}\"\n"
  let mut text := s!"#include \"{up}internal.h\"\n" ++ incs
  for f in own do
    text := text ++ "\n" ++ fmaIf f.fma f.text
  return text

/-- The definitions of one program or of one of its SPMD versions: the helpers it calls that the
file did not have yet (printed for every build, each `unused`), its definition, under the condition
of the targets that have it (`w`), or under `#if MATHRI_FMA` with the FMA-free program under
`#else`, and the functions and tables both name. -/
def emitOne (name : String) (w : When) (orig : Code) (nf : Option Code) (funs : Funs) :
    Except String (String × String × Array String × Funs) := do
  let (p, funs) ← orig funs
  match nf with
  | none =>
    let d := match w with
      | .any => p.defn
      | .fma => "#if MATHRI_FMA\n" ++ p.defn ++ "#endif\n"
      | .nofma => "#if !MATHRI_FMA\n" ++ p.defn ++ "#endif\n"
    return (p.helpers, d, p.refs, funs)
  | some v =>
    if w != .any then throw s!"{name}: an FMA-free program of a program for one kind of target"
    let (q, funs) ← v funs
    return (p.helpers ++ q.helpers, "#if MATHRI_FMA\n" ++ p.defn ++ "#else\n" ++ q.defn ++ "#endif\n",
      p.refs ++ q.refs, funs)

/-- The guard of the declarations in `mathri.h` of the functions on vectors of this many bytes:
`Vec.guard`, and `MATHRI_VEC128` where that has none. Without GNU vector extensions (`MATHRI_VEC128`
undefined) `mathri.h` declares the scalar functions alone. -/
def hdrGuard (bytes : Nat) : Option String := (Vec.guard bytes).getD "MATHRI_VEC128"

/-- `#ifdef` around the SPMD versions on `L` lanes, where the target needs one (`g`: `Vec.guard` in
the C files, `hdrGuard` in `mathri.h`). -/
def laneGuard (is64 : Bool) (L : Nat) (g : Nat → Option String := Vec.guard) : String × String :=
  match g ((if is64 then 8 else 4) * L) with
  | some g => (s!"#ifdef {g}\n", "#endif\n")
  | none => ("", "")

/-- `text` under `#if MATHRI_FMA` when `fmaOnly`. -/
def fmaOnly (only : Bool) (text : String) : String :=
  if only then "#if MATHRI_FMA\n" ++ text ++ "#endif\n" else text

/-- `a` with hardware FMA, `b` without, `a` alone when they agree. -/
def perFma (a b : String) : String :=
  if a == b then a else "#if MATHRI_FMA\n" ++ a ++ "#else\n" ++ b ++ "#endif\n"

/-! ## Dispatch -/

/-- The programs each public name of `F` runs on the targets of `ladder`, in scalar code and in its
SPMD versions: those of the first rung whose accuracy implies the name's (`Mathri.pick`, by
`Registry.Rung.accuracy`). The names start at `minP` (`Registry.Fam.minP`). -/
def targets {Fn : Type} (F : Family Fn) (minP : Nat) (ladder : List (Registry.Rung F)) :
    List (Acc × Option (String × String)) :=
  (F.accs.filter fun a => match a with | .cr => true | .p n => minP ≤ n).map fun a =>
    (a, (ladder.find? fun r => decide (r.accuracy.le a)).map fun r =>
      (F.progs.name r.impl.fn, F.progs.name (r.vimpl.getD r.impl).fn))

/-- `a` on x86, `b` elsewhere, `a` alone when they agree. -/
def perArch (a b : String) : String :=
  if a == b then a else "#if MATHRI_X86\n" ++ a ++ "#else\n" ++ b ++ "#endif\n"

/-- A family's public names and the programs behind them. -/
structure Disp where
  func : String
  is64 : Bool
  sig : Sig
  doc : String
  /-- The accuracy, the programs with hardware FMA and those without (`none`: the family exists
  only with FMA), each as the program of scalar code and that of the SPMD versions. -/
  rows : List (Acc × (String × String) × Option (String × String))
  /-- The same on x86 (`Registry.Fam.ladderX86`, `ladderNoFmaX86`). -/
  rowsX86 : List (Acc × (String × String) × Option (String × String))
  /-- No `mathri_<func>_cr`, and why (`Family.noCR`). -/
  noCR : Option String := none
  /-- The `N` of the first `mathri_<func>_pN` (`Registry.Fam.minP`). -/
  minP : Nat := 0

/-- The rows of `Disp` for the ladders `lad` (with hardware FMA) and `ladNf` (without) of `F`,
checked; `tgt` names their processors in the errors. -/
def dispRows {Fn : Type} (F : Family Fn) (minP : Nat) (lad ladNf : List (Registry.Rung F)) (tgt : String) :
    Except String (List (Acc × (String × String) × Option (String × String))) := do
  if minP != 0 then
    if F.noCR.isNone then throw s!"{F.name}: `minP` for a family with `cr`"
    if (lad ++ ladNf).any fun r => decide (r.accuracy.le (.p (minP - 1))) then
      throw s!"{F.name}: a program keeps the promise of p{minP - 1}, below `minP`{tgt}"
  let withF := targets F minP lad
  let noFma := targets F minP ladNf
  let rows ← withF.mapM fun (a, t) => match t with
    | some t => pure (a, t)
    | none => throw s!"{F.name}: no program keeps the promise of mathri_{F.name}_{a.suffix}{tgt}"
  let nf := noFma.filterMap (·.2)
  if !nf.isEmpty && nf.length != noFma.length then
    throw s!"{F.name}: without FMA some public names have no program and others do{tgt}"
  let runs (l : List (String × String)) (n : String) := l.any fun (s, v) => s == n || v == n
  for (l, nfl) in [(lad, false), (ladNf, true)] do
    for r in l do
      for q in r.progs do
        let n := F.progs.name q.impl.fn
        -- a program keeps the accuracy it is proved for; only the rung's may be weaker
        if !decide (q.impl.acc.le r.accuracy) then
          throw s!"{n}: at a rung {r.accuracy.suffix} of {F.name} its own accuracy does not imply"
        if nfl && !runs nf n then
          throw s!"{n}: in the FMA-free ladder of {F.name}, but no public name runs it without FMA{tgt}"
        if !nfl && !runs (rows.map (·.2)) n then
          throw s!"{n}: in the ladder of {F.name}, but no public name runs it{tgt}"
  return (withF.zip noFma).filterMap fun ((a, t), (_, u)) => t.map (a, ·, u)

def disp (φ : Registry.Fam) : Except String Disp := do
  let F := φ.F
  let rows ← dispRows F φ.minP φ.ladder φ.ladderNoFma ""
  let rowsX86 ← dispRows F φ.minP φ.ladderX86 φ.ladderNoFmaX86 " on x86"
  if rows.any (·.2.2.isNone) != rowsX86.any (·.2.2.isNone) then
    throw s!"{F.name}: public names without FMA on x86 or elsewhere, not on both"
  -- the FMA-free programs have no FMA (`progOf` checks the work versions too)
  for m in φ.ladderNoFma ++ φ.ladderNoFmaX86 ++ φ.workNoFma do
    for q in m.progs do
      for i in [some q.impl, q.spmd].filterMap id do
        if F.progs.hasFma i.fn then
          throw s!"{F.progs.name i.fn}: in the FMA-free ladder of {F.name}, with an FMA"
  return { func := F.name, is64 := F.progs.is64, sig := Sig.of F.progs.arity F.progs.intArg,
           doc := F.doc, noCR := F.noCR, minP := φ.minP,
           rows, rowsX86 }

/-- A family's programs by name, in the order of the C: those of its ladder and work versions with
FMA, each with the entry of the same name in the FMA-free ones, if any, then those of the FMA-free
ones alone; before them, whether the first and the second are work versions (alike when there is
one). A name is once in each list. -/
def pairs (φ : Registry.Fam) :
    Except String (List (Bool × Bool × Option (Registry.Rung φ.F) × Option (Registry.Rung φ.F))) := do
  let lad := φ.ladder ++ φ.ladderX86
  let ladNf := φ.ladderNoFma ++ φ.ladderNoFmaX86
  let k := φ.F.progs
  if φ.ladder.isEmpty && !φ.ladderNoFma.isEmpty then
    throw s!"{φ.F.name}: an FMA-free ladder without a ladder"
  -- a program several rungs run (`Registry.rungAt`) is one program, printed once
  for l in [lad, φ.work, ladNf, φ.workNoFma] do
    let ps := l.flatMap (·.progs)
    for q in ps do
      for q' in ps do
        if k.name q.impl.fn == k.name q'.impl.fn && (q.impl.theorem_ != q'.impl.theorem_ ||
            q.spmd.map (·.theorem_) != q'.spmd.map (·.theorem_)) then
          throw s!"{k.name q.impl.fn}: two programs under one name in {φ.F.name}"
  let fl := (φ.progsOf lad).map (false, ·) ++ (φ.progsOf φ.work).map (true, ·)
  let nl := (φ.progsOf ladNf).map (false, ·) ++ (φ.progsOf φ.workNoFma).map (true, ·)
  for (l, what) in [(fl, "the programs with FMA"), (nl, "the FMA-free programs")] do
    let names := l.map fun (_, m) => k.name m.impl.fn
    for n in names do
      if names.count n > 1 then throw s!"{n}: twice in {what} of {φ.F.name}"
  let named (l : List (Bool × Registry.Rung φ.F)) (n : String) :=
    l.find? fun (_, m) => k.name m.impl.fn == n
  let mut out := []
  for (w, m) in fl do
    let n := k.name m.impl.fn
    match named nl n with
    | some (w', v) => out := (w, w', some m, some v) :: out
    | none => out := (w, w, some m, none) :: out
  for (w, v) in nl do
    if (named fl (k.name v.impl.fn)).isNone then out := (w, w, none, some v) :: out
  return out.reverse

def exportName (func : String) (a : Acc) : String := s!"mathri_{func}_{a.suffix}"

/-- `mathri_f_p0..p2 run mathri_f_p0`, … : the names grouped by the programs they run, in scalar
code and in their SPMD versions. -/
def ranges (func : String) (rows : List (Acc × String × String)) (thm : String → String) : String :=
  let groups := rows.foldl (fun (acc : List (List Acc × (String × String))) (a, t) =>
    match acc with
    | (accs, t') :: rest => if t == t' then (accs ++ [a], t') :: rest else ([a], t) :: acc
    | [] => [([a], t)]) []
  ",\n   ".intercalate <| groups.reverse.map fun (accs, (s, v)) =>
    let names := match accs.head?, accs.getLast? with
      | some a, some b => if a == b then exportName func a else s!"{exportName func a}..{b.suffix}"
      | _, _ => ""
    let runs := if s == v then s!"{s} ({thm s})"
      else s!"{s} ({thm s}), in the SPMD versions {v} ({thm v})"
    s!"{names} run{if accs.length == 1 then "s" else ""} {runs}"

/-- `#define NAME(ARGS)` as the scalar text `s` followed by `v L` for each lane count; the lane
counts the target may lack (`g`, by default `Vec.guard`) go through `NAME_xL`, empty without the
guard's macro. -/
def laneMacro (name args : String) (is64 : Bool) (s : String) (v : Nat → String)
    (g : Nat → Option String := Vec.guard) : String := Id.run do
  let mut out := ""
  let mut parts : Array String := #[s]
  for L in lanesOf is64 do
    match g ((if is64 then 8 else 4) * L) with
    | none => parts := parts.push (v L)
    | some g =>
      let h := s!"{name}_x{L}"
      out := out ++ s!"#ifdef {g}\n#define {h}({args}) {v L}\n#else\n#define {h}({args})\n#endif\n"
      parts := parts.push s!"{h}({args})"
  return out ++ s!"#define {name}({args}) {" \\\n  ".intercalate parts.toList}\n"

def bitsOf (is64 : Bool) : Nat := if is64 then 64 else 32

/-- The parameters of a scalar program of signature `s` on `T`: `T x`, `T x, T y`, `T x, int64_t n`. -/
def declS (s : Sig) (T : String) : String := s.decl T "int64_t"

/-- The parameters of its version on `L` lanes (`mathri_i64xL` for the integer). -/
def declV (s : Sig) (is64 : Bool) (L : Nat) : String := s.decl (vtyOf is64 L) s!"mathri_i64x{L}"

/-- `MATHRI_GRIDb(D, f)`: `D(f, a)` for every accuracy `a` of `grid`, the public names of a family
being `mathri_<f>_<a>`; with `noCR`, `MATHRI_GRIDbP(D, f)`: the same without `cr`
(`Family.noCR`). -/
def gridMacro (is64 : Bool) (noCR : Bool := false) : String :=
  let items := ((grid is64).filter fun a => !noCR || a != .cr).map fun a => s!"D(f, {a.suffix})"
  let lines := (List.range ((items.length + 11) / 12)).map fun i =>
    " ".intercalate ((items.drop (12 * i)).take 12)
  s!"#define MATHRI_GRID{bitsOf is64}{if noCR then "P" else ""}(D, f) \\\n  " ++
    " \\\n  ".intercalate lines ++ "\n"

/-- For `mathri.h`: `MATHRI_GRIDb` and `MATHRI_DECLb(f, a)`, the declarations of `mathri_<f>_<a>`
and its SPMD versions (each width under `hdrGuard`). -/
def declMacros (noCR : Bool := false) : String := Id.run do
  let mut out := "/* MATHRI_GRID32(D, f) and MATHRI_GRID64(D, f) apply D(f, a) to every accuracy a of the
   public names mathri_<f>_<a>; MATHRI_DECL32 and MATHRI_DECL64 declare one name and its SPMD
   versions. */\n"
  for is64 in [false, true] do
    let b := bitsOf is64
    let t := rtyOf is64
    out := out ++ gridMacro is64
    -- only when a family has no `cr`, so that the header is unchanged otherwise
    if noCR then out := out ++ gridMacro is64 true
    for n in [Sig.one, .two, .int] do
      out := out ++ laneMacro s!"MATHRI_DECL{b}{n.sfx}" "f, a" is64
        s!"{t} mathri_##f##_##a({declS n t});"
        (fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L});") hdrGuard
  return out

/-- The names of the macros `declMacros` defines. -/
def declMacroNames (noCR : Bool := false) : List String :=
  (((declMacros noCR).splitOn "\n").filterMap fun l =>
    if l.startsWith "#define " then
      some ((((l.drop 8).toString.splitOn "(").head!).splitOn " ").head!
    else none).eraseDups

/-- For `internal.h`: `MATHRI_THUNKb(f, a, t)` defines `mathri_<f>_<a>` and its SPMD versions as calls
of the program `mathri_impl_<t>`; `MATHRI_EXPORTb(f, a, t)` their rows of `mathri_exports`. With
`split` (a rung that runs other programs in its SPMD versions, `Registry.rungAt`), also the scalar
name alone (`MATHRI_THUNKSb`, `MATHRI_EXPORTSb`) and the SPMD versions alone (`MATHRI_THUNKVb`,
`MATHRI_EXPORTVb`), each defined in the file of the program it calls. -/
def thunkMacros (split : Bool) : String := Id.run do
  let mut out := ""
  for is64 in [false, true] do
    let b := bitsOf is64
    let t := rtyOf is64
    for n in [Sig.one, .two, .int] do
      let s := s!"{t} mathri_##f##_##a({declS n t}) \{ return mathri_impl_##t({n.args}); }"
      let v := fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L}) \{ return mathri_impl_##t##_x{L}({n.args}); }"
      -- a program that can fail is given the public name, for its report
      let sN := s!"{t} mathri_##f##_##a({declS n t}) \{ return mathri_impl_##t##__n(\"mathri_\" #f \"_\" #a, {n.args}); }"
      let vN := fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L}) \{ return mathri_impl_##t##_x{L}__n(\"mathri_\" #f \"_\" #a \"_x{L}\", {n.args}); }"
      out := out ++ laneMacro s!"MATHRI_THUNK{b}{n.sfx}" "f, a, t" is64 s v
      out := out ++ laneMacro s!"MATHRI_THUNKN{b}{n.sfx}" "f, a, t" is64 sN vN
      if split then
        out := out ++ s!"#define MATHRI_THUNKS{b}{n.sfx}(f, a, t) {s}\n"
        out := out ++ s!"#define MATHRI_THUNKNS{b}{n.sfx}(f, a, t) {sN}\n"
        out := out ++ laneMacro s!"MATHRI_THUNKV{b}{n.sfx}" "f, a, t" is64 "" v
        out := out ++ laneMacro s!"MATHRI_THUNKNV{b}{n.sfx}" "f, a, t" is64 "" vN
    let s := "{\"mathri_\" #f \"_\" #a, \"mathri_\" #t, 1, (mathri_fnptr)mathri_##f##_##a},"
    let v := fun L => s!"\{\"mathri_\" #f \"_\" #a, \"mathri_\" #t, {L}, (mathri_fnptr)mathri_##f##_##a##_x{L}},"
    out := out ++ laneMacro s!"MATHRI_EXPORT{b}" "f, a, t" is64 s v
    if split then
      out := out ++ s!"#define MATHRI_EXPORTS{b}(f, a, t) {s}\n"
      out := out ++ laneMacro s!"MATHRI_EXPORTV{b}" "f, a, t" is64 "" v
  return out

/-- The lines `ls` under the condition of `w`. -/
def guardWhen (w : When) (ls : String) : String :=
  if ls.isEmpty then "" else match w with
  | .any => ls
  | .fma => "#if MATHRI_FMA\n" ++ ls ++ "#endif\n"
  | .nofma => "#if !MATHRI_FMA\n" ++ ls ++ "#endif\n"

/-- The lines `ls` on the processors of `a`. -/
def guardArch (a : Arch) (ls : String) : String :=
  if ls.isEmpty then "" else match a with
  | .any => ls
  | .x86 => "#if MATHRI_X86\n" ++ ls ++ "#endif\n"
  | .other => "#if !MATHRI_X86\n" ++ ls ++ "#endif\n"

/-- The other names of a family (`mathri_<alias>_<a>` beside `mathri_<func>_<a>`, and `_in`): the
same programs under the name C23 also gives the function. -/
def aliases : String → List String
  | "log1pf" => ["logp1f"]
  | "log1p" => ["logp1"]
  | _ => []

/-- The public names of a family: their definitions (by the program each runs, and when),
declarations, `exports.txt` lines and `mathri_exports` rows. -/
def emitDisp (d : Disp) (thm : Bool → String → String) (fails : String → Bool) :
    Array (String × When × Arch × String) × String × String × String := Id.run do
  let only := d.rows.any (·.2.2.isNone)
  let split := (d.rows ++ d.rowsX86).any fun (_, t, u) => t.1 != t.2 || u.any fun u => u.1 != u.2
  let b := bitsOf d.is64
  let tag := if only then "fma" else "any"
  let short (t : String) := (t.drop 7).toString
  let mut defs : Array (String × When × Arch × String) := #[]
  let mut lines := ""
  let mut rows := ""
  for ((a, t, u), (_, tx, ux)) in d.rows.zip d.rowsX86 do
    let call (m t : String) := s!"{m}{b}({d.func}, {a.suffix}, {short t})\n"
    let call' (m t : String) := s!"{m}({d.func}, {a.suffix}, {short t})\n"
    let thunk (t k : String) := s!"MATHRI_THUNK{if fails t then "N" else ""}{k}{b}{d.sig.sfx}"
    -- each name is defined in the file of the program it runs, under the condition it runs it; a
    -- rung that runs another program in its SPMD versions, in the files of both
    let place1 (w : When) (c : Arch) (st : String × String) : Array (String × When × Arch × String) :=
      if st.1 == st.2 then #[(st.1, w, c, call' (thunk st.1 "") st.1)]
      else #[(st.1, w, c, call' (thunk st.1 "S") st.1), (st.2, w, c, call' (thunk st.2 "V") st.2)]
    -- `st` on every processor but x86, `sx` there
    let place (w : When) (st sx : String × String) : Array (String × When × Arch × String) :=
      if st == sx then place1 w .any st else place1 w .x86 sx ++ place1 w .other st
    let exportOf (st : String × String) : String :=
      if st.1 == st.2 then call "MATHRI_EXPORT" st.1
      else call "MATHRI_EXPORTS" st.1 ++ call "MATHRI_EXPORTV" st.2
    defs := match u with
      | some u =>
        let ux := ux.getD u
        if u == t && ux == tx then defs ++ place .any t tx
        else defs ++ place .fma t tx ++ place .nofma u ux
      | none => defs ++ place .fma t tx
    rows := rows ++ perArch (perFma (exportOf tx) (exportOf (ux.getD tx)))
      (perFma (exportOf t) (exportOf (u.getD t)))
    let n := exportName d.func a
    lines := lines ++ s!"{n} {tag}\n"
    for L in lanesOf d.is64 do
      lines := lines ++ s!"{n}_x{L} {tag}\n"
  let fmaRows := d.rows.map fun (a, t, _) => (a, t)
  let nfRows := d.rows.map fun (a, t, u) => (a, u.getD t)
  let fmaX86 := d.rowsX86.map fun (a, t, _) => (a, t)
  let nfX86 := d.rowsX86.map fun (a, t, u) => (a, u.getD t)
  let doc := s!"/* {d.func}: {d.doc}
   {ranges d.func fmaRows (thm true)}." ++
    (if only then "\n   Only with hardware FMA (MATHRI_FMA)."
     -- the same names, but an FMA-free program under one of them: say so, with its theorem
     else if fmaRows == nfRows &&
         fmaRows.all fun (_, s, v) => thm true s == thm false s && thm true v == thm false v then ""
     else s!"\n   Without hardware FMA: {ranges d.func nfRows (thm false)}.") ++
    (if fmaX86 == fmaRows then "" else s!"\n   On x86: {ranges d.func fmaX86 (thm true)}.") ++
    (if only || nfX86 == nfRows then ""
     else s!"\n   On x86 without hardware FMA: {ranges d.func nfX86 (thm false)}.") ++
    (match d.noCR with | some w => s!"\n   No mathri_{d.func}_cr: {w}" | none => "") ++
    (if d.minP == 0 then "" else s!"\n   The names start at mathri_{d.func}_p{d.minP}: no program is proved more accurate.") ++
    s!"\n   The versions _x{"/_x".intercalate ((lanesOf d.is64).map toString)} run {if split then "their own programs, where named, else the same programs" else "the same programs"} lane by lane. */\n"
  return (defs,
    doc ++ fmaOnly only
      (if d.minP != 0 then "\n".intercalate (d.rows.map fun (a, _) =>
          s!"MATHRI_DECL{b}{d.sig.sfx}({d.func}, {a.suffix})") ++ "\n"
        else s!"MATHRI_GRID{b}{if d.noCR.isSome then "P" else ""}(MATHRI_DECL{b}{d.sig.sfx}, {d.func})\n"),
    lines, fmaOnly only rows)

/-! ## The interval versions' public names -/

/-- The public names of an interval version: `mathri_<func>_in` and its SPMD versions, each a call
of the program. Their definitions, declarations, `exports.txt` lines and `mathri_exports` rows. -/
def emitIn (p : Prog) (doc : String) : Array (String × When × Arch × String) × String × String × String := Id.run do
  let pub := s!"mathri_{p.func}_in"
  let impl := implName p.name
  let aty := rtyOf p.is64
  let only := p.when == .fma
  let mut defs := s!"{resOf p none} {pub}({declS p.sig aty}) \{ return {impl}({p.sig.args}); }\n"
  let mut decls := s!"{resOf p none} {pub}({declS p.sig aty});\n"
  let mut rows := s!"  \{\"{pub}\", \"{p.name}\", 1, (mathri_fnptr){pub}},\n"
  let tag := if only then "fma" else "any"
  let mut lines := s!"{pub} {tag}\n"
  for L in lanesOf p.is64 do
    let (o, c) := laneGuard p.is64 L
    let (ho, hc) := laneGuard p.is64 L hdrGuard
    defs := defs ++ o ++ s!"{resOf p (some L)} {pub}_x{L}({declV p.sig p.is64 L}) \{ return {impl}_x{L}({p.sig.args}); }\n" ++ c
    decls := decls ++ ho ++ s!"{resOf p (some L)} {pub}_x{L}({declV p.sig p.is64 L});\n" ++ hc
    rows := rows ++ o ++ s!"  \{\"{pub}\", \"{p.name}\", {L}, (mathri_fnptr){pub}_x{L}},\n" ++ c
    lines := lines ++ s!"{pub}_x{L} {tag}\n"
  let hdoc := s!"/* {p.func}_in: {doc}\n   {pub} runs {p.name} ({lean p.theorem_ p.axiom_}).\n   The versions _x{"/_x".intercalate ((lanesOf p.is64).map toString)} run the same program lane by lane. */\n"
  return (#[(p.name, if only then .fma else .any, .any, defs)], hdoc ++ fmaOnly only decls, lines,
    fmaOnly only rows)

/-! ## The enumeration -/

def implsTypes : String := "/* The enumeration (MATHRI_IMPLS), for the tests: no promise on its contents or its order. Call
   `fn` through its type: `float (*)(float)` (bits 32, lanes 1), `mathri_f32x4 (*)(mathri_f32x4)`
   (bits 32, lanes 4), and so on. */
typedef void (*mathri_fnptr)(void);
typedef struct {
  const char *name;     /* the program's own name, mathri_impl_<name minus mathri_> in the C */
  const char *func;     /* its family: \"sinf\", \"sin\", ... */
  int bits;             /* 32 or 64 */
  int acc;              /* within 2^acc ulp, -1 for correct rounding, -2 for an enclosure */
  double max_abs;       /* the promise holds for |x| <= max_abs, 0 for every input */
  int lanes;            /* 1 for the scalar program, else the SPMD version on that many lanes */
  int args;             /* 1 or 2 arguments (float (*)(float, float), ...), or 3 for a float or double
                           and an int64_t (float (*)(float, int64_t), mathri_f32x4 (*)(mathri_f32x4,
                           mathri_i64x4), ...) */
  unsigned flags;       /* MATHRI_IMPL_WORK, MATHRI_IMPL_NOFMA, MATHRI_IMPL_OFF */
  const char *theorem;  /* the Lean theorem */
  const char *axiom;    /* the axiom it rests on, or 0 */
  mathri_fnptr fn;
} mathri_impl;
#define MATHRI_IMPL_WORK 1u   /* kept for tests and measurements: no public name runs it */
#define MATHRI_IMPL_NOFMA 2u  /* the FMA-free variant, compiled for a target without FMA */
#define MATHRI_IMPL_OFF 4u    /* public names run it only where MATHRI_X86 is the other way */
typedef struct {
  const char *name;     /* the public name, without _xL */
  const char *impl;     /* the program it runs (mathri_impl.name) */
  int lanes;
  mathri_fnptr fn;
} mathri_export;
"

def cstr (s : String) : String := "\"" ++ s ++ "\""

def dblStr (q : ℚ) : String := s!"{ratStr q}.0"

/-- The `mathri_impls` rows of a program, its SPMD versions included. -/
def implRows (p : Prog) : String := Id.run do
  -- `nofma`: the row of a program for targets without FMA; `half`: a row on those targets
  let flags (nofma half : Bool) :=
    let ws := (if (if half then p.nwork else p.work) then ["MATHRI_IMPL_WORK"] else []) ++
      (if nofma then ["MATHRI_IMPL_NOFMA"] else []) ++
      match if half then p.narch else p.arch with
      | .any => []
      | .x86 => ["(MATHRI_X86 ? 0u : MATHRI_IMPL_OFF)"]
      | .other => ["(MATHRI_X86 ? MATHRI_IMPL_OFF : 0u)"]
    if ws.isEmpty then "0u" else " | ".intercalate ws
  let ax := match p.axiom_ with | some a => cstr a | none => "0"
  let m := match p.M with
    | some M => if M.den = 1 then s!"{M.num}.0" else s!"{M.num}.0 / {M.den}.0"
    | none => "0.0"
  let vax := if p.vtheorem.isSome then (match p.vaxiom with | some a => cstr a | none => "0") else ax
  -- the FMA-free program's: its own axiom, and its SPMD program's when that is another program
  let nax := match p.naxiom with | some a => cstr a | none => "0"
  let nvax := if p.nvtheorem.isSome then (match p.nvaxiom with | some a => cstr a | none => "0")
    else nax
  let row (L : Nat) (sym thm : String) (nofma half : Bool) :=
    let a := if nofma && p.nf.isSome then (if L = 1 then nax else nvax)
      else if L = 1 then ax else vax
    s!"  \{{cstr p.name}, {cstr p.func}, {if p.is64 then 64 else 32}, {if p.ival then -2 else p.acc.code}, {m}, {L}, {p.sig.code}, {flags nofma half}, {cstr thm}, {a}, (mathri_fnptr){sym}},\n"
  let one (L : Nat) (sym : String) : String :=
    let thm := if L = 1 then p.theorem_ else p.vtheorem.getD p.theorem_
    match p.nf with
    | some (_, _, nthm) =>
      perFma (row L sym thm false false) (row L sym (if L = 1 then nthm else p.nvtheorem.getD nthm) true true)
    | none =>
      if p.when == .any then perFma (row L sym thm false false) (row L sym thm false true)
      else guardWhen p.when (row L sym thm (p.when == .nofma) false)
  let mut out := one 1 (implName p.name)
  for L in lanesOf p.is64 do
    let (o, c) := laneGuard p.is64 L
    out := out ++ o ++ one L s!"{implName p.name}_x{L}" ++ c
  return out

/-- The declarations of a program and its SPMD versions, for `mathri.h` with `MATHRI_IMPLS`. -/
def implDecls (p : Prog) : String := Id.run do
  let rty := rtyOf p.is64
  let mut out := guardWhen p.when s!"{resOf p none} {implName p.name}({declS p.sig rty});\n"
  for L in lanesOf p.is64 do
    let (o, c) := laneGuard p.is64 L hdrGuard
    out := out ++ o ++ guardWhen p.when s!"{resOf p (some L)} {implName p.name}_x{L}({declV p.sig p.is64 L});\n" ++ c
  return out

/-! ## The public names kept -/

/-- The lines of `abi/exports.txt` that `now` breaks: a name gone, or gone from targets without
FMA. -/
def abiBreaks (old now : String) : List String :=
  let parse (s : String) : List (String × String) :=
    (s.splitOn "\n").filterMap fun l => match l.splitOn " " with
      | [n, t] => some (n, t)
      | _ => none
  let cur := parse now
  (parse old).filterMap fun (n, t) =>
    match cur.lookup n with
    | none => some s!"{n}: gone"
    | some t' => if t == "any" && t' != "any" then some s!"{n}: gone from targets without FMA" else none

/-- Remove the files of `sub` that the emitter wrote (C files whose first line says so), so that a
file it no longer writes does not stay behind. Any other file is left alone, read as bytes: an
editor's swap file need not be UTF-8. -/
def clearDir (sub : System.FilePath) : IO Unit := do
  if !(← sub.pathExists) then return
  for e in ← sub.readDir do
    if e.path.extension == some "c" || e.path.extension == some "h" then
      let head := (← IO.FS.readBinFile e.path).extract 0 genLine.utf8ByteSize
      if head == genLine.toUTF8 then IO.FS.removeFile e.path

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: mathri-emit DIR"; return 2
  let dir := System.FilePath.mk dir
  if let .error e := tabNamesE then IO.eprintln s!"Registry.tables: {e}"; return 1
  -- the programs, the families' first
  let mut progs : Array Prog := #[]
  let mut disps : Array Disp := #[]
  for φ in Registry.fams do
    -- a family with no ladder yet has work versions only, and no public names
    if !φ.ladder.isEmpty then
      match disp φ with
      | .ok d => disps := disps.push d
      | .error e => IO.eprintln e; return 1
    let d := dirRefs.find? (·.func == φ.F.name)
    let entries ← match pairs φ with
      | .ok es => pure es
      | .error e => IO.eprintln e; return 1
    for (work, nwork, m?, n?) in entries do
      match progOf φ.F work nwork m? n? >>= (withDir · d) >>= withAltDir64 >>= withCR >>= withAny >>= withAlt >>= withAlt64 with
      | .ok p =>
        -- the processors with a public name that runs it
        let runs (l : List (Registry.Rung φ.F)) := (φ.progsOf l).any fun r =>
          φ.F.progs.name r.impl.fn == p.name
        let archOf (l lx : List (Registry.Rung φ.F)) : Arch := match runs l, runs lx with
          | true, false => .other
          | false, true => .x86
          | _, _ => .any
        let a := archOf φ.ladder φ.ladderX86
        let na := archOf φ.ladderNoFma φ.ladderNoFmaX86
        progs := progs.push <| match p.when with
          | .any => { p with arch := a, narch := na }
          | .fma => { p with arch := a, narch := a }
          | .nofma => { p with arch := na, narch := na }
      | .error e => IO.eprintln e; return 1
  -- every directed-mode entry pairs a family with its own interval version, and reaches a program
  for d in dirRefs do
    if d.inName != d.func then
      IO.eprintln s!"Registry.{d.reg}: {d.func} with the interval version of {d.inName}"; return 1
    if (dirRefs.filter (·.func == d.func)).length > 1 then
      IO.eprintln s!"Registry.{d.reg}: {d.func} twice"; return 1
    if !progs.any (·.dir.map (·.1) == some s!"mathri_{d.func}_in") then
      IO.eprintln s!"Registry.{d.reg}: {d.func} reaches no correctly rounded program"; return 1
  -- every entry of `altDirs64` reaches a program
  for a in Registry.altDirs64 do
    if !progs.any (fun q => q.altDir64.isSome && q.dir.map (·.1) == some s!"mathri_{a.func}_in") then
      IO.eprintln s!"Registry.altDirs64: {a.func} reaches no program"; return 1
  -- every entry of `crModes32Spmd` reaches the SPMD versions of a program
  for (n, _, _) in crSpmdRefs do
    if !progs.any (fun q => q.vcrMode.isSome && q.name == n) then
      IO.eprintln s!"Registry.crModes32Spmd: {n} reaches no program"; return 1
  -- every entry of `crModes32SpmdNoFma` reaches the FMA-free SPMD versions of a program
  for (n, _, _) in crNfSpmdRefs do
    if !progs.any (fun q => q.nvcrMode.isSome && q.name == n) then
      IO.eprintln s!"Registry.crModes32SpmdNoFma: {n} reaches no program"; return 1
  -- every entry of `crModes32NoFma` reaches the FMA-free variant of a program
  for (n, _, _) in crNfRefs do
    if !progs.any (fun q => q.nfCrMode.isSome && q.name == n) then
      IO.eprintln s!"Registry.crModes32NoFma: {n} reaches no program"; return 1
  -- every entry of `crModes32` reaches a program
  for (n, _, _) in crRefs do
    if !progs.any (fun q => q.crMode.isSome && q.name == n) then
      IO.eprintln s!"Registry.crModes32: {n} reaches no program"; return 1
  -- every entry of `anyModes32` and `anyModes32Of2` reaches a program
  for a in anyRefs do
    if !progs.any (fun q => q.anyMode.isSome && q.name == a.name) then
      IO.eprintln s!"Registry.anyModes32: {a.name} reaches no program"; return 1
  for a in anyNfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAnyMode.isSome || (q.when == .nofma && q.anyMode.isSome))) then
      IO.eprintln s!"Registry.anyModes32NoFma: {a.name} reaches no program"; return 1
  -- every entry of `altModes32` reaches a program; its fallback is printed hidden, guard-free on
  -- every width the caller calls it: SPMD versions that run a program of their own need its proof
  -- in every mode (`crModes32Spmd`, `crModes32SpmdNoFma`), which also takes their guard away
  for a in altRefs do
    if !progs.any (fun q => q.alt.isSome && q.when != .nofma && q.name == a.name) then
      IO.eprintln s!"Registry.altModes32: {a.name} reaches no program"; return 1
  for a in altNfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAlt.isSome || (q.when == .nofma && q.alt.isSome))) then
      IO.eprintln s!"Registry.altModes32NoFma: {a.name} reaches no program"; return 1
  -- every entry of `altModes64` and `altModes64NoFma` reaches a program
  for a in alt64Refs do
    if !progs.any (fun q => q.alt64.isSome && q.when != .nofma && q.name == a.name) then
      IO.eprintln s!"Registry.altModes64: {a.name} reaches no program"; return 1
  for a in alt64NfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAlt64.isSome || (q.when == .nofma && q.alt64.isSome))) then
      IO.eprintln s!"Registry.altModes64NoFma: {a.name} reaches no program"; return 1
  let mut progs' : Array Prog := #[]
  for q in progs do
    let is (o : Option (String × String)) := o.map (·.1) == some q.name
    -- the programs that fall back on `q` with hardware FMA, and without
    let fmaCallers := progs.filter fun r => r.when != .nofma && is r.alt
    let nfCallers := progs.filter fun r => (r.when == .nofma && is r.alt) || is r.nfAlt ||
      (r.when == .any && r.nf.isNone && is r.alt)
    if fmaCallers.isEmpty && nfCallers.isEmpty then progs' := progs'.push q; continue
    if !fmaCallers.isEmpty && (q.when == .nofma || (q.anyMode.isNone && q.crMode.isNone) ||
        (q.vtheorem.isSome && q.vcrMode.isNone)) then
      IO.eprintln s!"{q.name}: a fallback, but not guard-free on every width"; return 1
    -- without FMA the fallback is the FMA-free program under its name, which must exist there and
    -- be guard-free on every width (and so has no FMA)
    if !nfCallers.isEmpty then
      let ok := q.when != .fma && match q.nf with
        | some _ => (q.nfAnyMode.isSome || q.nfCrMode.isSome) &&
          (q.nvtheorem.isNone || q.nvcrMode.isSome)
        | none => (q.anyMode.isSome || q.crMode.isSome) &&
          (q.vtheorem.isNone || q.vcrMode.isSome)
      if !ok then
        IO.eprintln s!"{q.name}: a fallback without FMA, but not an FMA-free program guard-free on \
          every width"
        return 1
    let hideCode := !fmaCallers.isEmpty || (!nfCallers.isEmpty && q.nf.isNone)
    let hideNf := !nfCallers.isEmpty || q.nfAnyMode.isSome
    let nf := if !hideNf then q.nf else q.nf.map fun (c, v, t) =>
      (altTargetCode q.name c, fun L => altTargetCode q.name (v L), t)
    progs' := progs'.push <| if hideCode then
        { q with code := altTargetCode q.name q.code,
                 vcode := fun L => altTargetCode q.name (q.vcode L), nf }
      else { q with nf }
  progs := progs'
  progs := progs ++ (Registry.sinfDomain.map progSinM).toArray ++ (Registry.cosfDomain.map progCosM).toArray
  -- the interval versions
  let mut ins : Array (Prog × String) := #[]
  for φ in Registry.inFams do
    match progOfIn φ.F φ.impl >>= withAnyIn with
    | .ok p => progs := progs.push p; ins := ins.push (p, φ.F.doc)
    | .error e => IO.eprintln e; return 1
  -- every entry of `anyModesIn` reaches an interval version
  for a in inAnyRefs do
    if !progs.any (fun q => q.ival && q.anyMode.isSome && q.name == a.name) then
      IO.eprintln s!"Registry.anyModesIn: {a.name} reaches no program"; return 1
  let names := progs.map (·.name)
  for n in names do
    if (names.filter (· == n)).size > 1 then IO.eprintln s!"{n}: two programs of that name"; return 1
  -- the C of every program: its text and what it names
  let thm (fma : Bool) (n : String) : String := match progs.find? (·.name == n) with
    | some p => match fma, p.nf with
      | false, some (_, _, t) => lean t p.naxiom
      | _, _ => lean p.theorem_ p.axiom_
    | none => "?"
  let mut funs : Funs := #[]
  let mut texts : Array (String × Array String) := #[]
  let mut manifest := ""
  let mut manifest64 := ""
  let mut manifest2 := ""
  let mut manifestN := ""
  let mut implDecl := ""
  let mut implRow := ""
  -- the programs with an error: all are reported before giving up
  let mut bad := 0
  for p in progs do
    let mut text := s!"/* {implName p.name}: {p.name}, {promStr p}" ++
      (match p.M with | some M => s!" on |x| <= {ratStr M}" | none => "") ++
      s!"{if p.work && p.nwork then " (work version)" else if p.work then " (work version with hardware FMA)"
        else if p.nwork then " (work version without hardware FMA)" else ""}.\n   {lean p.theorem_ p.axiom_}" ++
      (match p.nf with
       | some (_, _, t) => s!"\n   Without hardware FMA: an FMA-free program, {lean t p.naxiom}"
       | none => match p.when with
         | .fma => "\n   Only with hardware FMA (MATHRI_FMA)."
         | .nofma => "\n   Only without hardware FMA (!MATHRI_FMA)."
         | .any => "") ++
      (let one (a : Arch) (w : String) : String := match a with
        | .x86 => s!"\n   {w} public names run it only on x86 (MATHRI_X86)."
        | .other => s!"\n   {w} public names run it only on processors other than x86 (!MATHRI_X86)."
        | .any => ""
       if p.arch == p.narch then one p.arch "Its"
       else one p.arch "With hardware FMA, its" ++ one p.narch "Without hardware FMA, its") ++
      (match p.dir with
       | some (g, t) => s!"\n   In the directed rounding modes: the end of {g} the mode selects, Lean: {t}"
       | none => "") ++
      (match p.altDir64 with
       | some (g, t) => s!"\n   Before it, with hardware FMA: {g} in the caller's mode, on the inputs it covers, unless it returns NaN, Lean: {t}"
       | none => "") ++
      (match p.crMode with
       | some t => s!"\n   In the directed rounding modes: correctly rounded in that mode, by the same program without the rounding-mode guard{if p.nfCrMode.isSome then " (with hardware FMA)" else ""}, Lean: {t}"
       | none => "") ++
      (match p.nfCrMode with
       | some t => s!"\n   Without hardware FMA, in the directed rounding modes: correctly rounded in that mode, by the same program without the rounding-mode guard, Lean: {t}"
       | none => "") ++
      (match p.anyMode with
       | some t => s!"\n   In every rounding mode, without the rounding-mode guard{if p.nf.isSome && p.nfAnyMode.isNone then " (with hardware FMA; the FMA-free program keeps it)" else ""}, Lean: {t}"
       | none => "") ++
      (match p.nfAnyMode with
       | some t => s!"\n   Without hardware FMA, in every rounding mode, without the rounding-mode guard, Lean: {t}"
       | none => "") ++
      (match p.alt with
       | some (g, t) => s!"\n   In every rounding mode, without the rounding-mode guard{if p.nf.isSome && p.nfAlt.isNone then " (with hardware FMA; the FMA-free program keeps it)" else if p.nf.isSome then " (with hardware FMA)" else ""}: {g} outside round-to-nearest, Lean: {t}"
       | none => "") ++
      (match p.nfAlt with
       | some (g, t) => s!"\n   Without hardware FMA, in every rounding mode, without the rounding-mode guard: {g} outside round-to-nearest, Lean: {t}"
       | none => "") ++
      (match p.alt64 with
       | some (g, t) => s!"\n   In the directed rounding modes{if p.nf.isSome then " (with hardware FMA)" else ""}: {g}, without a change of mode, on the inputs it covers, Lean: {t}"
       | none => "") ++
      (match p.nfAlt64 with
       | some (g, t) => s!"\n   Without hardware FMA, in the directed rounding modes: {g}, without a change of mode, on the inputs it covers, Lean: {t}"
       | none => "") ++ " */\n"
    let mut refs : Array String := #[]
    match emitOne p.name p.when p.code (p.nf.map (·.1)) funs with
    | .ok (_, s, r, fs) =>
      text := text ++ s
      funs := fs
      refs := r
    | .error e => IO.eprintln s!"{p.name}: {e}"; bad := bad + 1
    for L in lanesOf p.is64 do
      let (o, c) := laneGuard p.is64 L
      match emitOne p.name p.when (p.vcode L) (p.nf.map (·.2.1 L)) funs with
      | .ok (_, s, r, fs) =>
        let vt := match p.vtheorem, p.nvtheorem with
          | some t, some n => s!"\n   {lean t p.vaxiom}\n   Without hardware FMA, {lean n p.nvaxiom}"
          | some t, none => s!"\n   {lean t p.vaxiom}"
          -- the FMA-free SPMD program alone is another: name both
          | none, some n => s!"\n   {lean p.theorem_ p.axiom_}\n   Without hardware FMA, {lean n p.nvaxiom}"
          | none, none => ""
        let vt := vt ++ (match p.vcrMode with
          | some t => s!"\n   In the directed rounding modes: correctly rounded in that mode, without the rounding-mode guard, Lean: {t}"
          | none => "") ++ (match p.nvcrMode with
          | some t => s!"\n   Without hardware FMA, in the directed rounding modes: correctly rounded in that mode, without the rounding-mode guard, Lean: {t}"
          | none => "") ++ " */\n"
        text := text ++ s!"\n/* {implName p.name}, lane by lane on {L} lanes.{vt}" ++ o ++ s ++ c
        funs := fs
        refs := refs ++ r
      | .error e => IO.eprintln s!"{p.name} (x{L}): {e}"; bad := bad + 1
    texts := texts.push (text, refs)
    implDecl := implDecl ++ implDecls p
    implRow := implRow ++ implRows p
    let req := match p.when with | .fma => "fma" | .nofma => "nofma" | .any => "any"
    let pstr := if p.ival then "in" else match p.acc with | .cr => "cr" | .p n => toString n
    if p.sig == .int then manifestN := manifestN ++ s!"{p.name} {bitsOf p.is64} {pstr} {req}\n"
    else if p.sig == .two then manifest2 := manifest2 ++ s!"{p.name} {bitsOf p.is64} {pstr} {req}\n"
    else if p.is64 then manifest64 := manifest64 ++ s!"{p.name} {pstr} {req}\n"
    else
      let M := match p.M with | some M => ratStr M | none => "full"
      manifest := manifest ++ s!"{p.name} {M} {pstr} {req}\n"
  if bad > 0 then IO.eprintln s!"{bad} errors"; return 1
  -- the public names
  let noCR := disps.any (·.noCR.isSome)
  let mut hdr := genLine ++ "#ifndef MATHRI_H\n#define MATHRI_H\n\n" ++
    fmaMacro ++ x86Macro ++ implsMacro ++ Vec.headerTypes ++ Vec.inTypes ++
    "\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n" ++ declMacros noCR ++ "\n"
  let mut exports := ""
  let mut exportRow := ""
  let mut thunks : Array (String × When × Arch × String) := #[]
  for d0 in disps do
    let named f := { d0 with func := f, doc := s!"the C23 name of {d0.func}, the same programs. {d0.doc}" }
    for d in d0 :: (aliases d0.func).map named do
      let (defs, decls, lines, rows) := emitDisp d thm fun n => (progs.find? (·.name == n)).any (·.fails)
      thunks := thunks ++ defs
      hdr := hdr ++ decls ++ "\n"
      exports := exports ++ lines
      exportRow := exportRow ++ rows
  for (p0, doc) in ins do
    for p in p0 :: (aliases p0.func).map fun f => { p0 with func := f } do
      let (defs, decls, lines, rows) := emitIn p doc
      thunks := thunks ++ defs
      hdr := hdr ++ decls ++ "\n"
      exports := exports ++ lines
      exportRow := exportRow ++ rows
  hdr := hdr ++ "#if MATHRI_IMPLS\n/* The programs, under their own names. */\n" ++ implDecl ++ "\n" ++
    implsTypes ++ "extern const mathri_impl mathri_impls[];\nextern const unsigned mathri_nimpls;\n" ++
    "extern const mathri_export mathri_exports[];\nextern const unsigned mathri_nexports;\n#endif\n\n" ++
    -- the macros that wrote the declarations are not the header's interface
    String.join ((declMacroNames noCR).map (s!"#undef {·}\n")) ++
    "\n#ifdef __cplusplus\n}\n#endif\n\n#endif\n"
  -- the public names kept
  let abi : System.FilePath := "abi/exports.txt"
  let mut newNames := false
  if ← abi.pathExists then
    -- a checkout may have CRLF line ends
    let old := (← IO.FS.readFile abi).replace "\r\n" "\n"
    let breaks := abiBreaks old exports
    if !breaks.isEmpty then
      IO.eprintln s!"{abi}: public names broken:\n{"\n".intercalate breaks}"
      return 1
    newNames := old != exports
  else newNames := true
  if newNames then
    IO.FS.writeFile (dir / "exports.txt") exports
    IO.println s!"{abi}: new public names; record them with: cp {dir / "exports.txt"} {abi}"
  -- a table is one array under one name: the same contents (`Registry.tables`) under two are an error
  let mut twice := false
  for f in funs do
    if f.hint.isNone && f.name.startsWith "tab_" then
      for g in funs do
        -- the type and the length: a body leaves out the zeros at the end
        if g.hint.isNone && f.name < g.name && g.body == f.body &&
            g.proto == f.proto.replace s!"mathri_{f.name}[" s!"mathri_{g.name}[" then
          let users (n : String) := ", ".intercalate ((funs.filter (·.refs.contains n)).toList.map (·.name))
          IO.eprintln s!"{f.name} ({users f.name}), {g.name} ({users g.name}): one table: {f.proto}"
          twice := true
  if twice then return 1
  -- the files
  let pl := place funs (progs.zip texts |>.map fun (p, _, r) => (p.name, r))
  -- `prelude.h`, `tables.h` and `shared/fail.c` are written by hand: no generated file may take
  -- their place
  for f in funs do
    if pl.get? f.name == some (.own f.name) && ownPath f == "shared/fail.c" then
      IO.eprintln s!"{f.name}: its file would be the hand-written {ownPath f}"; return 1
  let internal := genLine ++ "#ifndef MATHRI_INTERNAL_H\n#define MATHRI_INTERNAL_H\n\n" ++
    "#include \"mathri.h\"\n#include \"tables.h\"\n#include \"prelude.h\"\n" ++ Vec.prelude ++
    "\n/* The tables, and the functions several files call (tables.h). */\n" ++ String.join (funs.toList.filterMap fun f =>
      if pl.get? f.name == some (.own f.name) && f.hint != some .hot then some f.decl else none) ++
    "\n/* The public names: each calls the program its promise picks (one jump). */\n" ++
    thunkMacros (disps.any fun d => (d.rows ++ d.rowsX86).any fun (_, t, u) => t.1 != t.2 || u.any fun u => u.1 != u.2) ++
    "\n#endif\n"
  for sub in ["impl", "shared", "inline", "table"] do
    clearDir (dir / sub)
    IO.FS.createDirAll (dir / sub)
  IO.FS.writeFile (dir / "internal.h") internal
  IO.FS.writeFile (dir / "mathri.h") hdr
  for (p, text, refs) in progs.zip texts do
    let mine := thunks.filter (·.1 == p.name)
    let th := if mine.isEmpty then "" else
      "\n/* The public names that run it. */\n" ++
      String.join ([When.any, .fma, .nofma].map fun w => guardWhen w <|
        String.join ([Arch.any, .x86, .other].map fun a => guardArch a <|
          String.join (mine.toList.filterMap fun (_, w', a', l) =>
            if w' == w && a' == a then some l else none)))
    let body := unitHead funs pl (.prog p.name) refs "../" ++ "\n" ++ text ++ th
    -- a work version is compiled only with `MATHRI_IMPLS`, but not one that another program runs
    -- outside round-to-nearest (`MATHRI_RM_ALT`): that one every build needs
    let fallback := (altRefs ++ altNfRefs).any (·.alt.name == p.name)
    -- where a public name runs it: a condition of the preprocessor (none: everywhere)
    let cond (w : Bool) (a : Arch) : String := if w then "0" else match a with
      | .any => "1" | .x86 => "MATHRI_X86" | .other => "!MATHRI_X86"
    let (c, nc) := (cond p.work p.arch, cond p.nwork p.narch)
    let (wo, wc) := if fallback || (c == "1" && nc == "1") then ("", "")
      else if c == "0" && nc == "0" then ("#if MATHRI_IMPLS\n", "#endif\n")
      else
        let e := if c == nc then c else s!"(MATHRI_FMA ? {c} : {nc})"
        -- the macros: internal.h is not read yet here
        (s!"#include \"../mathri.h\"\n#if {e} || MATHRI_IMPLS\n", "#endif\n")
    IO.FS.writeFile (dir / s!"impl/{(p.name.drop 7).toString}.c") (genLine ++ wo ++ body ++ wc)
  for f in funs do
    if pl.get? f.name == some (.own f.name) then
      let head := unitHead funs pl (.own f.name) f.refs "../"
      let text := match f.hint with
        | none => genLine ++ s!"#include \"../tables.h\"\n\n" ++ f.hidden
        | some .hot =>
          let g := s!"MATHRI_INLINE_{f.name.toUpper}_H"
          genLine ++ s!"#ifndef {g}\n#define {g}\n" ++ head ++ "\n" ++ fmaIf f.fma f.text ++ "\n#endif\n"
        | some _ => genLine ++ head ++ "\n" ++ fmaIf f.fma f.hidden
      IO.FS.writeFile (dir / ownPath f) text
  -- the enumeration
  IO.FS.writeFile (dir / "impls.c") (genLine ++ "#include \"internal.h\"\n\n#if MATHRI_IMPLS\n" ++
    "const mathri_impl mathri_impls[] = {\n" ++ implRow ++
    "};\nconst unsigned mathri_nimpls = sizeof mathri_impls / sizeof mathri_impls[0];\n" ++
    "const mathri_export mathri_exports[] = {\n" ++ exportRow ++
    "};\nconst unsigned mathri_nexports = sizeof mathri_exports / sizeof mathri_exports[0];\n#endif\n")
  IO.FS.writeFile (dir / "manifest.txt") manifest
  IO.FS.writeFile (dir / "manifest64.txt") manifest64
  IO.FS.writeFile (dir / "manifest2.txt") manifest2
  IO.FS.writeFile (dir / "manifestn.txt") manifestN
  IO.println s!"wrote {progs.size} program(s) and {exports.splitOn "\n" |>.length |> (· - 1)} public name(s) to {dir}"
  return 0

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
