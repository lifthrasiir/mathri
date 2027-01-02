/-
The printer of a library: the registrations of certified programs (`Mathri.Registry.Entries`) as C
files, checked against each other. `MathriEmit.lean` prints the library of `Mathri.Registry` with it
and describes the files; `MathriEmitSpecial.lean` prints the special functions
(`Mathri.Registry.special`), a library beside that one.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Mathri.Emit.C
public import Mathri.Emit.CVec
public import Mathri.Emit.Check
public import Mathri.Registry.Base

@[expose] public section

namespace Mathri.Emit.Library

open Mathri Mathri.Emit

abbrev Code := Funs → Except String (Printed × Funs)

/-- When a line holds: on every target (`any`), only with hardware FMA, or only without. -/
inductive When | any | fma | nofma
  deriving BEq

/-- The processors a line holds on: all, the Apple M4 alone (`MATHRI_M4`), or all but it. -/
inductive Arch | any | m4 | other
  deriving BEq

/-- A program as printed. -/
structure Prog where
  /-- Its own name, `mathri_<func>_<acc>[_<suffix>]`; printed as `implName name`. -/
  name : String
  func : String
  is64 : Bool
  acc : Acc
  /-- What `acc` counts (`Registry.Fam.unit`). -/
  unit : Registry.AccUnit := .ulp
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
  /-- With `ival`, no enclosure but a sine and a cosine, each with this accuracy
  (`Mathri.InFamily.sincos`). -/
  sincos : Option Acc := none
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
  /-- Separate all-mode proofs for SPMD point programs, with and without FMA. -/
  vAnyMode : Option String := none
  nvAnyMode : Option String := none
  /-- The program run outside round-to-nearest in place of the guard and the theorem
  (`Mathri.Registry.altModes32`). -/
  alt : Option (String × String) := none
  /-- The same for the FMA-free program `nf` (`Mathri.Registry.altModes32NoFma`). -/
  nfAlt : Option (String × String) := none
  /-- The binary64 program run outside round-to-nearest on part of the domain in place of the
  guard, and the theorem (`Mathri.Registry.altModes64`, `tryModes`). -/
  alt64 : Option (String × String) := none
  /-- The same for the FMA-free program `nf` (`Mathri.Registry.altModes64NoFma`). -/
  nfAlt64 : Option (String × String) := none
  /-- The fast path run in the caller's mode before the interval version of `dir` (with hardware
  FMA), and the theorem (`Mathri.Registry.altDirs64`, `tryDirs`). -/
  altDir64 : Option (String × String) := none
  /-- The same for the FMA-free program (`Mathri.Registry.altDirs64NoFma`, `tryDirsNoFma`). -/
  nfAltDir64 : Option (String × String) := none
  /-- The program that the FMA-free interval version runs outside round-to-nearest, with no change of mode,
  and the theorem (`Mathri.Registry.altInsNoFma`). -/
  nfAltIn : Option (String × String) := none
  /-- The program with FMA that the interval version tries outside round-to-nearest, with no change of mode,
  and the theorem (`Mathri.Registry.tryIns`). -/
  altIn : Option (String × String) := none
  /-- The program (FMA-free, or its counterpart with FMA) that the one with hardware FMA runs outside round-to-nearest, the theorem, and
  where (`Mathri.Registry.altInsFma`, `altInsOn`, `altDirsFma`, `altModes64On`, `tryModesOn`). -/
  onAlt : Option (String × String × Registry.Reach) := none
  /-- The same for a program with an FMA (`Mathri.Registry.tryInsFma`). -/
  onAltF : Option (String × String × Registry.Reach) := none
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
  /-- What `code`, `vcode` and `nf` print, for `Check.clashes`. -/
  bodies : Check.Bodies

def lanesOf (is64 : Bool) : List Nat := if is64 then Vec.lanes64 else Vec.lanes32

def rtyOf (is64 : Bool) : String := if is64 then "double" else "float"

def vtyOf (is64 : Bool) (L : Nat) : String := if is64 then s!"mathri_f64x{L}" else s!"mathri_f32x{L}"

-- the library to print (`Lib`) and its tables are parameters of nearly every definition below: classes, so
-- that nothing passes them on by hand
set_option linter.concreteInstances false

/-- The names of the tables (`Mathri.Registry.tables`). -/
class Tables where
  list : List (String × List Nat)

variable [Tables]

/-- The names of the tables, or why they are none. -/
def tabNamesE : Except String TabNames := TabNames.ofList Tables.list

/-- The names of the tables; `main` reports the error, if any. -/
def tabNames : TabNames := match tabNamesE with | .ok T => T | .error _ => {}

/-- The result type of a program, scalar or on `L` lanes: that of its arguments, or for an interval
version the pair (`Mathri.Emit.Vec.inTypes`). -/
def resOf (p : Prog) : Option Nat → String
  | none => if p.ival then s!"mathri_f{bitsOf' p.is64}_{sfx}" else rtyOf p.is64
  | some L => if p.ival then vtyOf p.is64 L ++ "_" ++ sfx else vtyOf p.is64 L
where
  sfx : String := if p.sincos.isSome then "sincos" else "in"
  bitsOf' (is64 : Bool) : Nat := if is64 then 64 else 32

/-- The signature of a family's public names. -/
def sigOf {Fn : Type} (F : Family Fn) : Sig :=
  if F.intFirst && F.progs.intArg then .intl else Sig.of F.progs.arity F.progs.intArg

def printFn : {Fn : Type} → Kind Fn → Fn → Code
  | _, .f32, f => fun fs => fn1 { f with name := implName f.name } fs tabNames
  | _, .f64, f => fun fs => fn1d { f with name := implName f.name } fs tabNames
  | _, .f32x2, f => fun fs => fn2 { f with name := implName f.name } fs tabNames
  | _, .f64x2, f => fun fs => fn2d { f with name := implName f.name } fs tabNames
  | _, .f32n, f => fun fs => fn2n { f with name := implName f.name } fs tabNames
  | _, .f64n, f => fun fs => fn2nd { f with name := implName f.name } fs tabNames
  | _, .f32x3, f => fun fs => fn3 { f with name := implName f.name } fs tabNames
  | _, .f64x3, f => fun fs => fn3d { f with name := implName f.name } fs tabNames

/-- What `printFn` and `printVec` print. -/
def bodyOf : {Fn : Type} → Kind Fn → Fn → Check.Body
  | _, .f32, f => ⟨f.body⟩
  | _, .f64, f => ⟨f.body⟩
  | _, .f32x2, f => ⟨f.body⟩
  | _, .f64x2, f => ⟨f.body⟩
  | _, .f32n, f => ⟨f.body⟩
  | _, .f64n, f => ⟨f.body⟩
  | _, .f32x3, f => ⟨f.body⟩
  | _, .f64x3, f => ⟨f.body⟩

def printVec : {Fn : Type} → Kind Fn → Fn → Nat → Code
  | _, .f32, f, L => fun fs => Vec.fn1 L { f with name := implName f.name } fs tabNames
  | _, .f64, f, L => fun fs => Vec.fn1d L { f with name := implName f.name } fs tabNames
  | _, .f32x2, f, L => fun fs => Vec.fn2 L { f with name := implName f.name } fs tabNames
  | _, .f64x2, f, L => fun fs => Vec.fn2d L { f with name := implName f.name } fs tabNames
  | _, .f32n, f, L => fun fs => Vec.fn2n L { f with name := implName f.name } fs tabNames
  | _, .f64n, f, L => fun fs => Vec.fn2nd L { f with name := implName f.name } fs tabNames
  | _, .f32x3, f, L => fun fs => Vec.fn3 L { f with name := implName f.name } fs tabNames
  | _, .f64x3, f, L => fun fs => Vec.fn3d L { f with name := implName f.name } fs tabNames

/-- The SPMD versions of a ladder entry named `name`: their code, and their program's theorem and
axiom when it is not the scalar one, checked to have the name and the promise of the scalar one. Either
may be the one with FMA (`progOf` counts both). -/
def spmdOf {Fn : Type} (F : Family Fn) (name : String) (m : Registry.Rung F) :
    Except String ((Nat → Code) × Option String × Option String) := do
  let k := F.progs
  match m.spmd with
  | none => pure (printVec k m.impl.fn, none, none)
  | some v =>
    if k.name v.fn != name then throw s!"{name}: its SPMD program is named {k.name v.fn}"
    if v.acc != m.impl.acc then throw s!"{name}: its SPMD program promises something else"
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
      sig := sigOf F, theorem_ := e.impl.theorem_, axiom_ := e.impl.axiom_,
      fma := k.hasFma e.impl.fn || e.spmd.any (k.hasFma ·.fn), fails, code := printFn k e.impl.fn, vcode, vtheorem, vaxiom,
      nf := none,
      bodies :=
        let rs := m?.toList ++ n?.toList
        ⟨rs.map (bodyOf k ·.impl.fn), rs.map fun r => bodyOf k (r.spmd.getD r.impl).fn⟩ }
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

/-- An interval program, or the pair `res` for the kinds that have one (`InFamily.sincos`). -/
def printInFn (res : String := "in") : {Fn : Type} → InKind Fn → Fn → Code
  | _, .f32, f => fun fs => fn1i { f with name := implName f.name } fs tabNames res
  | _, .f32x2, f => fun fs => fn2i { f with name := implName f.name } fs tabNames
  | _, .f64x2, f => fun fs => fn2di { f with name := implName f.name } fs tabNames
  | _, .f64, f => fun fs => fn1di { f with name := implName f.name } fs tabNames res
  | _, .f32n, f => fun fs => fn2ni { f with name := implName f.name } fs tabNames
  | _, .f64n, f => fun fs => fn2ndi { f with name := implName f.name } fs tabNames
  | _, .f32x3, f => fun fs => fn3i { f with name := implName f.name } fs tabNames

/-- What `printInFn` and `printInVec` print. -/
def bodyOfIn : {Fn : Type} → InKind Fn → Fn → Check.Body
  | _, .f32, f => ⟨f.body⟩
  | _, .f64, f => ⟨f.body⟩
  | _, .f32x2, f => ⟨f.body⟩
  | _, .f64x2, f => ⟨f.body⟩
  | _, .f32n, f => ⟨f.body⟩
  | _, .f64n, f => ⟨f.body⟩
  | _, .f32x3, f => ⟨f.body⟩

def printInVec (res : String := "in") : {Fn : Type} → InKind Fn → Fn → Nat → Code
  | _, .f32, f, L => fun fs => Vec.fn1i L { f with name := implName f.name } fs tabNames res
  | _, .f32x2, f, L => fun fs => Vec.fn2i L { f with name := implName f.name } fs tabNames
  | _, .f64x2, f, L => fun fs => Vec.fn2di L { f with name := implName f.name } fs tabNames
  | _, .f64, f, L => fun fs => Vec.fn1di L { f with name := implName f.name } fs tabNames res
  | _, .f32n, f, L => fun fs => Vec.fn2ni L { f with name := implName f.name } fs tabNames
  | _, .f64n, f, L => fun fs => Vec.fn2ndi L { f with name := implName f.name } fs tabNames
  | _, .f32x3, f, L => fun fs => Vec.fn3i L { f with name := implName f.name } fs tabNames

/-- `c` with the cold path of the directed modes (`MATHRI_RM_DIR`, `MATHRI_RM_DIRV` on `L` lanes;
`MATHRI_RM_DIR2`, `MATHRI_RM_DIRV2` for two arguments, `MATHRI_RM_DIR3`, `MATHRI_RM_DIRV3` for three) in place of the rounding-mode guard's
(`MATHRI_RM_RETRY`, `MATHRI_RM_RETRY2`): it returns the end of `g`, the public name of a strict
interval version, that the mode selects. A program that can fail (`MATHRI_RM_RETRYN2`) gets
`MATHRI_RM_DIRN2`, `MATHRI_RM_DIRVN2`, which take its name and ignore it: the directed modes run
only `g`, never the program. With `any` (`g` proved in every mode and printed without its guard,
`Mathri.Registry.anyModesIn`) it takes the variants `MATHRI_RM_DIRA…`, `MATHRI_RM_DIRVA…`, which run
`g` in the caller's mode with no write of the mode. -/
def dirCode (g o : String) (is64 two : Bool) (L : Option Nat) (c : Code) (int : Bool := false)
    (any : Bool := false) (three : Bool := false) : Code := fun fs => do
  let (p, fs') ← c fs
  let n := if int then "I2" else if three then "3" else if two then "2" else ""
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
Lean: the tests check them (tests/exhaustive32.c, tests/driver.c).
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
  | "log1mexpf" | "sincpif" | "asecf" | "cathetusf" =>
      pure "0"
  | "sinhcf" => pure "mathri_fabsf(x) >= 0x1.77d5dcp6f"
  | "i0f" => pure "mathri_fabsf(x) >= 0x1.6f9a64p6f"
  | "i1f" => pure "mathri_fabsf(x) >= 0x1.6fa004p6f"
  | "cscf" | "cothf" => pure "mathri_fabsf(x) <= 0x1p-128f"
  | "cotf" | "cschf" => pure "mathri_fabsf(x) < 0x1p-128f"
  -- past 2^128 up to 1858552*2^-149, below the largest finite value from the next input (`Special.Rerf.rerf_big`)
  | "rerff" => pure "mathri_fabsf(x) < 0x1.c5bf9p-129f"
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
  | "hypot3f" => pure "mathri_hypot3f_in(x * 0.5f, y * 0.5f, z * 0.5f).lo >= 0x1p127f"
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

/-- A library to print. -/
class Lib where
  /-- What it registers. -/
  reg : Registry.Entries
  /-- Other programs, after those of the families: the work versions on a domain. -/
  extra : List Prog := []
  /-- The program that `dirOverflow` calls for a family, if it is no public name. -/
  over : String → Option IR.Fn2ND := fun _ => none
  /-- What prints it, for the first line of each file. -/
  by_ : String
  /-- `none` for the library itself. `some s` for one beside it: it declares its names in
  `mathri_<s>.h` and goes in the directory `<s>`, and it runs the functions and tables that the
  library already printed has in files of their own (`theirs`). -/
  name : Option String := none
  /-- Whether the public names are checked against `abi/exports.txt` (`abi/exports_<s>.txt`): not for
  a part of a library. -/
  abi : Bool := true
  /-- The comment at the beginning of the header. -/
  doc : String := ""

variable [Lib]

/-- What the library registers. -/
abbrev reg : Registry.Entries := Lib.reg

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
  /-- Three arguments (`Mathri.Dir32Of3`). -/
  three : Bool := false

/-- The arguments of the family. -/
def DirRef.sig (d : DirRef) : Sig :=
  if d.int then .int else if d.three then .three else if d.two then .two else .one

def DirRef.of1 (d : Dir32) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, false, false,
   s!"Mathri.Dir32.isRound ({d.func} in Mathri.Registry.dirs32)", "dirs32", false, false⟩

def DirRef.of2 (d : Dir32Of2) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, false,
   s!"Mathri.Dir32Of2.isRound ({d.func} in Mathri.Registry.dirs32Of2)", "dirs32Of2", false, false⟩

def DirRef.of3 (d : Dir32Of3) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, false, false,
   s!"Mathri.Dir32Of3.isRound ({d.func} in Mathri.Registry.dirs32Of3)", "dirs32Of3", false, true⟩

def DirRef.of64 (d : Dir64) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, false, true,
   s!"Mathri.Dir64.isRound ({d.func} in Mathri.Registry.dirs64)", "dirs64", false, false⟩

def DirRef.of64Of2 (d : Dir64Of2) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64Of2.isRound ({d.func} in Mathri.Registry.dirs64Of2)", "dirs64Of2", false, false⟩

def DirRef.of64Of2F (d : Dir64Of2F) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64Of2F.isRound ({d.func} in Mathri.Registry.dirs64Of2F)", "dirs64Of2F", false, false⟩

def DirRef.ofN (d : Dir32N) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, false,
   s!"Mathri.Dir32N.isRound ({d.func} in Mathri.Registry.dirs32N)", "dirs32N", true, false⟩

def DirRef.ofN64 (d : Dir64N) : DirRef :=
  ⟨d.func, d.inF.name, d.inF.progs.name d.impl.fn, true, true,
   s!"Mathri.Dir64N.isRound ({d.func} in Mathri.Registry.dirs64N)", "dirs64N", true, false⟩

/-- Every directed-mode entry: binary32 and binary64, of one argument, of two, of three, and of a
float and an integer. -/
def dirRefs : List DirRef :=
  reg.dirs32.map .of1 ++ reg.dirs32Of2.map .of2 ++ reg.dirs32Of3.map .of3 ++ reg.dirs64.map .of64 ++
    reg.dirs64Of2.map .of64Of2 ++ reg.dirs64Of2F.map .of64Of2F ++
    reg.dirs32N.map .ofN ++ reg.dirs64N.map .ofN64

/-- Whether `mathri_<f>_cr` first tries a program of its own in the directed modes. -/
def crTries (f : String) : Bool :=
  (reg.altDirs64 ++ reg.altDirs64NoFma).any (·.func == f) || (reg.tryDirs ++ reg.tryDirsNoFma).any (·.func == f) ||
    reg.tryDirSplit.any (·.scalar.func == f)

/-- Whether the interval version `g` runs in every mode without its guard
(`Mathri.Registry.anyModesIn`, `withAnyIn`): with hardware FMA, and without (no FMA-free variant
of its own, one that an entry of `anyModesIn` proves too, or one that runs another program outside
round-to-nearest, `Mathri.Registry.altInsNoFma`, with FMA by `altInsFma`, `altInsOn` or `altIns`). An interval version of
`Mathri.Registry.tryIns` or `tryInsNoFma` changes the mode by itself, for the inputs that its first program leaves; but
where `_cr` has such a program of its own (`crTries`), the inputs that this leaves would try the same kernel again. -/
def inAnyDir (g : String) : Bool × Bool :=
  let all := reg.altInsNoFma.any fun a => a.F.progs.name a.fn == g
  -- on the targets where `g` changes the mode it does so by itself
  let own := reg.inFams.any fun φ => φ.F.progs.name φ.impl.fn == g && crTries φ.F.name
  let tryNf := !own && reg.tryInsNoFma.any fun a => a.F.progs.name a.fn == g
  let fma := !own && reg.tryIns.any (fun a => a.F.progs.name a.fn == g) ||
    tryNf && reg.altInsFma.any (fun (n, _) => s!"mathri_{n}" == g) || reg.anyModesIn.any (fun a => a.F.progs.name a.fn == g) ||
    all && (reg.altInsFma.any (fun (n, _) => s!"mathri_{n}" == g) ||
      reg.altInsOn.any (fun (a, _) => a.F.progs.name a.fn == g) ||
      reg.altIns.any fun (a, _) => a.F.progs.name a.fn == g)
  let nf := reg.anyModesIn.any (fun a => a.F.progs.name a.fn == g) && reg.inFams.any fun φ => φ.F.progs.name φ.impl.fn == g &&
    match φ.impl.nf with
    | none => true
    | some v => reg.anyModesIn.any fun a => a.F.progs.name a.fn == g && a.implThm == v.theorem_
  (fma, nf || all || tryNf)

/-- Whether the interval version `g` runs another program than its own outside round-to-nearest: the first
stage of the fast path of `_cr` there. -/
def inOther (g : String) : Bool :=
  !reg.anyModesIn.any (fun a => a.F.progs.name a.fn == g) &&
    reg.altInsNoFma.any fun a => a.F.progs.name a.fn == g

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
  if p.is64 != d.is64 || p.sig != d.sig then
    throw s!"{p.name}: directed modes for a program that is not binary{if d.is64 then 64 else 32} of {if d.three then 3 else if d.two then 2 else 1} argument(s)"
  if p.fails && p.sig != .two && p.sig != .int then
    throw s!"{p.name}: directed modes for a program that can fail, not of two arguments"
  let g := d.g
  if g != s!"mathri_{d.inName}_in" then throw s!"{g}: not the interval version of {d.inName}"
  let o ← dirOverflow d.func
  let (aF, aN) := inAnyDir g
  let wrap (any : Bool) (c : Code) (L : Option Nat) : Code := dirCode g o d.is64 d.two L c d.int any d.three
  -- without an FMA-free variant of `p`, its program runs in both builds: with the FMA-free `g` too
  let aP := aF && (p.nf.isSome || aN)
  -- the overflow test that is a program of its own
  let withOver (c : Code) : Code := match Lib.over d.func with
    | none => c
    | some o => fun fs => do
      let (h, fs1) ← fn2nd o fs tabNames
      let (q, fs2) ← c fs1
      return ({ q with helpers := h.helpers ++ q.helpers, refs := q.refs ++ h.refs }, fs2)
  return { p with code := withOver (wrap aP p.code none),
                  vcode := fun L => wrap aP (p.vcode L) (some L),
                  nf := p.nf.map fun (c, v, t) =>
                    (withOver (wrap aN c none), fun L => wrap aN (v L) (some L), t),
                  dir := some (g, d.theorem_),
                  bodies := { p.bodies with
                    scalar := (Lib.over d.func).toList.map (⟨·.body⟩) ++ p.bodies.scalar } }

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
  reg.crModes32.map (fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)) ++
    reg.crModes64.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The names of the binary64 programs of `crRefs` (from `Mathri.Registry.crModes64` or
`crModes64NoFma`). -/
def cr64Names : List String :=
  (reg.crModes64 ++ reg.crModes64NoFma).map fun c => c.F.progs.name c.impl.fn

/-- The entries of `Mathri.Registry.crModes32Spmd`: the program's name, the theorem of its SPMD
versions' program and the theorem for the directed modes. -/
def crSpmdRefs : List (String × String × String) :=
  reg.crModes32Spmd.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The entries of `Mathri.Registry.crModes32NoFma`: the FMA-free program's name, its own theorem
and the theorem for the directed modes. -/
def crNfRefs : List (String × String × String) :=
  reg.crModes32NoFma.map (fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)) ++
    reg.crModes64NoFma.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

/-- The entries of `Mathri.Registry.crModes32SpmdNoFma`: the program's name, the theorem of the
FMA-free variant's SPMD program and the theorem for the directed modes. -/
def crNfSpmdRefs : List (String × String × String) :=
  reg.crModes32SpmdNoFma.map fun c => (c.F.progs.name c.impl.fn, c.impl.theorem_, c.theorem_)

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
      -- `withFirst64` has replaced the guard
      let drop (c : Code) := if p.nfAltDir64.isSome then c else anyCode p.name c
      pure (some (drop c, fun L => drop (v L), nt), some t', nvcrMode)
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

def anyRefs : List AnyRef := reg.anyModes32.map .of ++ reg.anyModes32Of2.map .of2

/-- The entries of `Mathri.Registry.anyModes32NoFma` and `anyModes32Of2NoFma`: FMA-free
variants. -/
def anyNfRefs : List AnyRef :=
  reg.anyModes32NoFma.map .of ++ reg.anyModes32Of2NoFma.map .of2

def anySpmdRefs : List AnyRef := reg.anyModes32Spmd.map .of

def anyNfSpmdRefs : List AnyRef := reg.anyModes32SpmdNoFma.map .of

/-- The all-mode theorem for a distinct point program on the SPMD lanes. -/
def anySpmd (p : Prog) (v : Option String) (nf : Bool) : Except String (Option String) := do
  let refs := if nf then anyNfSpmdRefs else anySpmdRefs
  let some a := refs.find? (·.name == p.name) | return none
  if a.two || p.sig != .one || some a.implThm != v || a.acc != p.acc then
    throw s!"{p.name}: SPMD all-mode proof does not match the program"
  return some a.theorem_

/-- `p` without the rounding-mode guard when an entry of `Mathri.Registry.anyModes32` (or
`anyModes32Of2`) proves it in every mode: the scalar program, and the SPMD versions when they run
the same program or have their own all-mode proof. Its FMA-free variant keeps the guard, unless an entry of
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
    let vAnyMode ← anySpmd p p.vtheorem (p.when == .nofma)
    let vcode := if p.vtheorem.isNone || vAnyMode.isSome then fun L => anyCode p.name (p.vcode L) else p.vcode
    q := { q with code := anyCode p.name p.code, vcode, vAnyMode, anyMode := some a.theorem_ }
  if let some n := n? then
    let some (c, v, t) := p.nf
      | throw s!"{p.name}: an FMA-free variant proved in every mode, but none printed"
    if n.implThm != t || n.acc != p.acc then
      throw s!"{p.name}: the FMA-free variant proved in every mode is not the one printed"
    let nvAnyMode ← anySpmd p p.nvtheorem true
    let v' := if p.nvtheorem.isNone || nvAnyMode.isSome then fun L => anyCode p.name (v L) else v
    q := { q with nf := some (anyCode p.name c, v', t), nvAnyMode, nfAnyMode := some n.theorem_ }
  return q

/-- The entries of `Mathri.Registry.anyModesIn`, interval versions proved in every mode, and of
`Mathri.Registry.crModesIn`, programs of two correctly rounded results. -/
def inAnyRefs : List AnyRef :=
  (reg.anyModesIn.map fun a => ⟨a.F.progs.name a.fn, a.implThm, .cr, a.theorem_, false⟩) ++
    reg.crModesIn.map fun a => ⟨a.F.progs.name a.fn, a.implThm, .cr, a.theorem_, false⟩

/-- The interval version `p` without the rounding-mode guard when an entry of
`Mathri.Registry.anyModesIn` proves it in every mode: the scalar program and its SPMD versions (which run
the same program, or one that has an entry too). Its FMA-free variant keeps the guard, unless another entry (its
`implThm` the variant's theorem) proves the variant in every mode too. -/
def withAnyIn (p : Prog) : Except String Prog := do
  let rs := inAnyRefs.filter (·.name == p.name)
  -- the guard changes to round-to-nearest, whose correct rounding is not that of the caller's mode
  if p.sincos == some .cr then
    for t in p.theorem_ :: (p.vtheorem.toList ++ (p.nf.map (·.2.2)).toList) do
      if !rs.any (·.implThm == t) then throw s!"{p.name}: {t} is not in Registry.crModesIn"
  if rs.isEmpty then return p
  if !p.ival then throw s!"{p.name}: in Registry.anyModesIn, but no interval version"
  let some a := rs.find? (·.implThm == p.theorem_)
    | throw s!"{p.name}: the interval version proved in every mode is not the one printed"
  if let some t := p.vtheorem then
    if !rs.any (·.implThm == t) then throw s!"{p.name}: the program of its SPMD versions is not proved in every mode"
  let mut q := { p with code := anyCode p.name p.code, vcode := fun L => anyCode p.name (p.vcode L),
                        anyMode := some a.theorem_ }
  if let some (c, v, t) := p.nf then
    if let some n := rs.find? (·.implThm == t) then
      -- `withAltIn` has replaced the guard
      let drop (c : Code) := if p.nfAltIn.isSome then c else anyCode p.name c
      q := { q with nf := some (drop c, fun L => drop (v L), t), nfAnyMode := some n.theorem_ }
  for r in rs do
    if r.implThm != p.theorem_ && p.nf.map (·.2.2) != some r.implThm && p.vtheorem != some r.implThm then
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

def altRefs : List AltRef := reg.altModes32.map .of ++ reg.altModes32Of2.map .of2

/-- The entries of `Mathri.Registry.altModes32NoFma` and `altModes32Of2NoFma`: programs of
FMA-free ladders. -/
def altNfRefs : List AltRef :=
  reg.altModes32NoFma.map .of ++ reg.altModes32Of2NoFma.map .of2

/-- The entry for the program `name` with the theorem `thm`, else any for the name (its caller then says that
the entry is not for the program printed). -/
def altRefFor (refs : List AltRef) (name thm : String) : Option AltRef :=
  (refs.find? fun a => a.name == name && a.implThm == thm) <|> refs.find? (·.name == name)

/-- Whether the program of the SPMD versions, `vthm`, if they run one of their own, has an entry with the
fallback of the scalar program's, `a`. -/
def altSpmd (refs : List AltRef) (a : AltRef) (vthm : Option String) : Bool :=
  vthm.all fun t => refs.any fun r =>
    r.name == a.name && r.implThm == t && r.acc == a.acc && r.alt.name == a.alt.name &&
      r.alt.theorem_ == a.alt.theorem_

/-- `p` running, outside round-to-nearest, the program of `Mathri.Registry.altModes32` in place of
the guard: the scalar program, and the SPMD versions when they run the same program. The FMA-free
program under its name (`nf`, or `p` itself when only FMA-free ladders have it) does the same with
an entry of `Mathri.Registry.altModes32NoFma`, whose fallback is an FMA-free program proved in
every mode (`anyModes32NoFma`, or a program of both ladders in `anyModes32`: `main` checks that it
is guard-free without FMA); without one it keeps the guard. The fallback may also be a correctly
rounded program that rounds in every mode itself (`crModes32`, `crModes32NoFma`, matched by its own
theorem): correct rounding in every mode is the weaker promise in every mode too. A program of both
ladders alike takes the entry of `altModes32` in both. A program whose SPMD versions run a program
of their own (`Registry.progV`) needs an entry for that one too, with the same fallback (`altSpmd`): else those
would keep the guard and, outside round-to-nearest, return other results than the scalar function. Where the
scalar program is proved in every mode itself (`withAny`) and the SPMD versions run another, the entry is for that
other program, and its fallback, the scalar program again under a name of its own, serves them alone. -/
def withAlt (p : Prog) : Except String Prog := do
  -- the program an entry is for: that of the SPMD versions alone, where the scalar one needs no fallback
  let vOnly := p.anyMode.isSome && p.vtheorem.isSome
  let thm := if vOnly then p.vtheorem.getD p.theorem_ else p.theorem_
  let nvOnly := p.nfAnyMode.isSome && p.nvtheorem.isSome
  let nthm := if nvOnly then p.nvtheorem.getD "" else (p.nf.map (·.2.2)).getD p.theorem_
  let a? := if p.when == .nofma then none else altRefFor altRefs p.name thm
  let n? := altRefFor altNfRefs p.name (if p.when == .nofma then thm else nthm)
  if a?.isNone && n?.isNone then return p
  let two := (a?.map (·.two)).getD false || (n?.map (·.two)).getD false
  if p.is64 || p.sig != (if two then .two else .one) || p.ival || p.dir.isSome || p.crMode.isSome then
    throw s!"{p.name}: a fallback for a program that is not binary32 of one argument (two: \
      altModes32Of2)"
  let mut q := p
  if let some a := a? then
    if a.implThm != thm || a.acc != p.acc then
      throw s!"{p.name}: the program proved in every mode is not the one printed"
    if p.anyMode.isSome && !vOnly then
      throw s!"{p.name}: a fallback for a program proved in every mode"
    if !anyRefs.any (fun r => r.name == a.alt.name && r.theorem_ == a.alt.theorem_) &&
        !crRefs.any (fun r => r.1 == a.alt.name && r.2.1 == a.alt.implThm) then
      throw s!"{p.name}: its fallback {a.alt.name} is in neither Registry.anyModes32 nor \
        Registry.crModes32"
    if !altSpmd altRefs a p.vtheorem then
      throw s!"{p.name}: a fallback, but none for the program of its SPMD versions"
    let g := implName a.alt.name
    q := { q with code := if vOnly then p.code else altCode p.name g p.code two,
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
      if n.implThm != thm then
        throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
      if p.anyMode.isSome && !vOnly then
        throw s!"{p.name}: a fallback for a program proved in every mode"
      if !altSpmd altNfRefs n p.vtheorem then
        throw s!"{p.name}: an FMA-free fallback, but none for the program of its SPMD versions"
      q := { q with code := if vOnly then p.code else altCode p.name g p.code two,
                    vcode := fun L => altCode p.name s!"{g}_x{L}" (p.vcode L) two,
                    alt := some (n.alt.name, n.theorem_) }
    | _, some (c, v, t) =>
      if n.implThm != nthm then
        throw s!"{p.name}: the FMA-free program proved in every mode is not the one printed"
      if p.nfAnyMode.isSome && !nvOnly then
        throw s!"{p.name}: a fallback for an FMA-free program proved in every mode"
      if !altSpmd altNfRefs n p.nvtheorem then
        throw s!"{p.name}: an FMA-free fallback, but none for the program of its SPMD versions"
      q := { q with nf := some (if nvOnly then c else altCode p.name g c two, fun L => altCode p.name s!"{g}_x{L}" (v L) two, t),
                    nfAlt := some (n.alt.name, n.theorem_) }
    | _, none =>
      throw s!"{p.name}: in Registry.altModes32NoFma, but the same program in both ladders: \
        list it in Registry.altModes32"
  return q

/-- Where a program run outside round-to-nearest takes its arguments from. -/
inductive AltOn where
  /-- `|x|`'s word below the bound (`Mathri.AltMode64`). -/
  | below (b : BitVec 64)
  /-- One kernel inside the interval, another tried outside it (`Mathri.Window64`). -/
  | window (lo b : BitVec 64) (ends : IR.Fn1D)
  /-- `|x|`'s word in `[lo, b)`, and its result is not NaN (`Mathri.AltDir64`). -/
  | range (lo b : BitVec 64)
  /-- Its result is not NaN (`Mathri.TryMode`, `Mathri.TryDir`). -/
  | notNaN
  /-- Its result is not the NaN of the word `undW32`, `undW64` (`Mathri.TryModeN`). -/
  | notUndec
  /-- The lower end it gives is not NaN (`Mathri.TryIn`). -/
  | notNaNIn
  /-- Every argument (`Mathri.Registry.altInsNoFma`). -/
  | all
  /-- First on `|x|`'s word in `[lo, b)`, then, where the result is NaN, the program itself, which needs no
  guard (`Mathri.Registry.crModes64`); only when `x`'s word, or a lane's, is below `w`. -/
  | first (lo b w : BitVec 64)

/-- The interval program under another name. -/
def InKind.rename : {Fn : Type} → InKind Fn → Fn → String → Fn
  | _, .f32, f, n => { f with name := n }
  | _, .f64, f, n => { f with name := n }
  | _, .f32x2, f, n => { f with name := n }
  | _, .f64x2, f, n => { f with name := n }
  | _, .f32n, f, n => { f with name := n }
  | _, .f64n, f, n => { f with name := n }
  | _, .f32x3, f, n => { f with name := n }

/-- The program under another name. -/
def rename : {Fn : Type} → Kind Fn → Fn → String → Fn
  | _, .f32, f, n => { f with name := n }
  | _, .f64, f, n => { f with name := n }
  | _, .f32x2, f, n => { f with name := n }
  | _, .f64x2, f, n => { f with name := n }
  | _, .f32n, f, n => { f with name := n }
  | _, .f64n, f, n => { f with name := n }
  | _, .f32x3, f, n => { f with name := n }
  | _, .f64x3, f, n => { f with name := n }

/-- The name of the program that `n` runs outside round-to-nearest: one for each `n`, as several run the same
one, each in its own file. -/
def anyName (n : String) : String := n ++ "_any"

/-- An entry of `Mathri.Registry.altModes64`, `tryModes`, `altDirs64`, `tryDirs` or of a list of FMA-free
programs: the program `name` runs `alt` outside round-to-nearest. -/
structure Alt64Ref where
  name : String
  implThm : String
  acc : Acc
  is64 : Bool
  sig : Sig
  altName : String
  fma : Bool
  code : Code
  vcode : Nat → Code
  dom : AltOn
  theorem_ : String
  /-- The SPMD versions run a program of their own (`Mathri.TrySplit`). -/
  split : Bool := false

def Alt64Ref.of (any : String → String) (a : AltMode64) : Alt64Ref :=
  let n := a.F.progs.name a.impl.fn
  let g := rename .f64 a.alt (any n)
  { name := n, implThm := a.impl.theorem_, acc := a.impl.acc, is64 := true, sig := .one,
    altName := any n, fma := Kind.hasFma .f64 g, code := printFn .f64 g,
    vcode := printVec .f64 g,
    dom := if a.bound == wEvery64 then .all else .below a.bound, theorem_ := a.theorem_ }

def Alt64Ref.ofWindow (a : Window64) : Alt64Ref :=
  let r := Alt64Ref.of anyName a.entry
  { r with dom := .window a.lo a.entry.bound a.ends, theorem_ := a.theorem_ }

def Alt64Ref.ofTry (any : String → String) (a : TryMode) : Alt64Ref :=
  let k := a.F.progs
  let n := k.name a.impl.fn
  let g := rename k a.alt (any n)
  { name := n, implThm := a.impl.theorem_, acc := a.impl.acc, is64 := k.is64,
    sig := Sig.of k.arity k.intArg, altName := any n, fma := k.hasFma g, code := printFn k g, vcode := printVec k g,
    dom := .notNaN, theorem_ := a.theorem_ }

def Alt64Ref.ofTryN (any : String → String) (a : TryModeN) : Alt64Ref :=
  let k := a.F.progs
  let n := k.name a.impl.fn
  let g := rename k a.alt (any n)
  { name := n, implThm := a.impl.theorem_, acc := a.impl.acc, is64 := k.is64,
    sig := Sig.of k.arity k.intArg, altName := any n, fma := k.hasFma g, code := printFn k g, vcode := printVec k g,
    dom := .notUndec, theorem_ := a.theorem_ }

/-- The program of the caller's mode printed from its SPMD form in the SPMD versions. -/
def Alt64Ref.ofAltSplit (any : String → String) (a : AltSplit) : Alt64Ref :=
  let r := Alt64Ref.of any a.scalar
  let v := rename .f64 a.spmd r.altName
  { r with vcode := printVec .f64 v, fma := r.fma || Kind.hasFma .f64 v }

/-- Keep the same main program and promise, but emit the second fast path for SPMD. -/
def Alt64Ref.ofSplit (any : String → String) (a : TrySplit) : Alt64Ref :=
  let r := ofTry any a.scalar
  let k := a.scalar.F.progs
  let v := rename k a.spmd r.altName
  { r with vcode := printVec k v, fma := r.fma || k.hasFma v, split := true }

/-- The program and its theorem, for the comment of the C; tools/checklib.py (`apart`) reads that it is split. -/
def Alt64Ref.told (a : Alt64Ref) : String × String :=
  (implName a.altName ++ (if a.split then " (another program in the SPMD versions)" else ""), a.theorem_)

def alt64Refs : List Alt64Ref :=
  reg.altModes64.map (.of anyName) ++ reg.altSplit.map (.ofAltSplit anyName) ++ reg.windows64.map .ofWindow ++
    reg.tryModes.map (.ofTry anyName) ++ reg.trySplit.map (.ofSplit anyName) ++ reg.tryModesN.map (.ofTryN anyName)

/-- The entries of `Mathri.Registry.altModes64On` and `tryModesOn`. -/
def alt64OnRefs : List (Alt64Ref × Registry.Reach) :=
  reg.altModes64On.map (fun (a, r) => (.of anyName a, r)) ++ reg.tryModesOn.map (fun (a, r) => (.ofTry anyName a, r)) ++
    reg.tryModesNOn.map fun (a, r) => (.ofTryN anyName a, r)

/-- `any` names the program that runs outside round-to-nearest. -/
def alt64NfRefsNamed (any : String → String) : List Alt64Ref :=
  reg.altModes64NoFma.map (.of any) ++ reg.tryModesNoFma.map (.ofTry any) ++
    reg.trySplitNoFma.map (.ofSplit any) ++ reg.tryModesNNoFma.map (.ofTryN any)

def alt64NfRefs : List Alt64Ref := alt64NfRefsNamed anyName

/-- Where a program of the caller's mode runs, of the lanes at hand: on every target, on all but the Apple M4,
or on it alone. -/
inductive Use where
  | all | notM4 | m4
  deriving BEq

/-- `Mathri.Registry.Reach` on `L` lanes. -/
def useOf (r : Registry.Reach) (L : Option Nat) : Option Use :=
  match r.m4.contains (L.getD 1), r.other.contains (L.getD 1) with
  | true, true => some .all
  | true, false => some .m4
  | false, true => some .notM4
  | false, false => none

/-- Where the FMA-free program `n` on `L` lanes runs it: `Entries.switchLanesNoFma`. -/
def nfUse (n : String) (L : Nat) : Use :=
  if reg.switchLanesNoFma.any fun (m, l) => l ≤ L && s!"mathri_{m}" == n then .notM4 else .all

/-- `c` (the program `n`, or its SPMD version on `L` lanes) with another program than its own behind the
rounding-mode guard: outside round-to-nearest it runs `a`'s program, printed after it, guard-free, on the
arguments `a.dom` says, and `n`'s `__rn` on the others. `MATHRI_RM_ALT64` in place of the guard chooses
between the two calls; the choices that look at a result, or at lanes, are a function `__try`, which
`MATHRI_RM_ALT64V`, `MATHRI_RM_ALTDIR64`, `MATHRI_RM_TRY` or `MATHRI_RM_TRYN` defines after `__rn`, so that round-to-nearest
does not save registers for them. `a`'s program is then inlined there (`MATHRI_IMPL_TRY`). Where `use` is not
every target, `MATHRI_RM_ENTRY_SWITCH` or `MATHRI_RM_ENTRY_M4` leaves the choice between `__rn` and it to the
target. -/
def alt64Code (n : String) (a : Alt64Ref) (L : Option Nat) (c : Code) (use : Use := .all) : Code := fun fs => do
  let (p, fs1) ← c fs
  let (g, fs2) ← anyCode a.altName (match L with | none => a.code | some L => a.vcode L) fs1
  let (g, fs2) ← match a.dom, L with
    | .window _ _ e, none => do
      let h := n ++ "_end"
      let (v, fs3) ← anyCode h (printFn .f64 (rename .f64 e h)) fs2
      pure ({ g with helpers := g.helpers ++ v.helpers,
                       defn := g.defn ++ v.defn.replace "MATHRI_IMPL " "MATHRI_IMPL_TRY ",
                       refs := g.refs ++ v.refs }, fs3)
    | _, _ => pure (g, fs2)
  let gname := implName a.altName ++ (L.map (s!"_x{·}")).getD ""
  let hex (w : BitVec 64) := s!"UINT64_C(0x{String.ofList (Nat.toDigits 16 w.toNat)})"
  let ty := (match L with | none => if a.dom matches .notNaNIn then (if a.is64 then "mathri_f64" else "mathri_f32")
                                    else rtyOf a.is64
                          | some L => vtyOf a.is64 L) ++ if a.dom matches .notNaNIn then "_in" else ""
  let f := implName n
  let some gdecl := (g.defn.splitOn "\n").find? (·.startsWith "MATHRI_IMPL ")
    | throw s!"{n}: no definition of {gname}"
  let some params := (gdecl.splitOn "(")[1]? | throw s!"{n}: {gdecl}"
  let params := (params.splitOn ")").headD ""
  let switch := use != .all
  let entry := if use == .m4 then "MATHRI_RM_ENTRY_M4" else "MATHRI_RM_ENTRY_SWITCH"
  if switch && (a.dom matches .first ..) then throw s!"{n}: in switchLanesNoFma, but right in every mode"
  if switch && (a.dom matches .below _) && L.isNone then
    throw s!"{n}: a program for part of the domain on some targets only"
  let pre := "  MATHRI_RM_ENTRY("
  let mut out : Array String := #[]
  let mut k := 0
  let mut tried := false
  -- where `__rn` is defined, by the macro before the program
  let mut at_ : Option Nat := none
  -- whether the inputs outside the range and the NaNs of `a`'s program go to two functions
  let mut apart := false
  for l in p.defn.splitOn "\n" do
    -- nothing runs `__rn`
    if (a.dom matches .all | .first ..) && !switch && l.startsWith "MATHRI_RM_RETRY" then continue
    if l.startsWith "MATHRI_RM_" then at_ := some out.size
    let mut l := l
    if a.dom matches .range .. then
      if l.startsWith "MATHRI_RM_DIRA(" && (l.splitOn ", ").any inOther then
        l := "MATHRI_RM_DIRE(" ++ (l.drop "MATHRI_RM_DIRA(".length).toString
        apart := true
      if l.startsWith "MATHRI_RM_DIRVA(" && (l.splitOn ", ").any fun g => inOther (g.replace s!"_x{L.getD 1}" "") then
        apart := true
    if l.startsWith pre then
      -- `MATHRI_RM_ENTRY(f, args);`, the first of `args` the name of a program that can fail
      let f' :: args := ((l.drop pre.length).dropEnd 2).toString.splitOn ", " | throw s!"{n}: {l}"
      let gargs := ", ".intercalate (args.filter (· != "mathri_fn"))
      let params := (if args.contains "mathri_fn" then "const char *mathri_fn, " else "") ++ params
      -- the scalar program that takes a lane left undecided, and its arguments there
      let f1 (L : Nat) := f'.replace s!"_x{L}" ""
      let args1 := ", ".intercalate (args.map fun x => if x == "mathri_fn" then x else s!"{x}[mathri_i]")
      let args := ", ".intercalate args
      -- `first` calls nothing but `a`'s program: one that can fail stays as it is behind it
      let one := if a.dom matches .first .. then gargs else args
      if !(a.dom matches .notNaN | .notUndec | .notNaNIn | .all) && one != "x" then
        throw s!"{n}: a guard of a program of one argument expected"
      let try? := match a.dom, L with
        | .below _, none | .all, _ | .first .., _ => none
        | .window .., none => some s!"MATHRI_RM_WINDOW64_END({f})"
        | .window lo b _, some L => some s!"MATHRI_RM_WINDOW64V({f}, {gname}, {hex lo}, {hex b}, {L})"
        | .below b, some L => some s!"MATHRI_RM_ALT64V({f}, {gname}, {hex b}, {L})"
        -- the program itself says which arguments it covers
        | .range 0#64 0xffffffffffffffff#64, L? =>
          let v := if L?.isSome then "V" else ""
          let l := (L?.map (s!", {·}")).getD ""
          some <| if apart then s!"MATHRI_RM_ALTDIR64{v}A({f}, {gname}{l})"
            else s!"MATHRI_RM_ALTDIR64{v}({f}, {gname}, 0, {hex 0xffffffffffffffff#64}{l})"
        | .range lo b, none => some s!"MATHRI_RM_ALTDIR64{if apart then "E" else ""}({f}, {gname}, {hex lo}, {hex b})"
        | .range lo b, some L => some s!"MATHRI_RM_ALTDIR64V{if apart then "E" else ""}({f}, {gname}, {hex lo}, {hex b}, {L})"
        | .notNaN, none => some s!"MATHRI_RM_TRY({ty}, {f'}, ({params}), ({args}), {gname}, ({gargs}))"
        | .notNaN, some L =>
          some s!"MATHRI_RM_TRYV({ty}, {L}, {f'}, ({params}), ({args}), {gname}, ({gargs}), {f1 L}, ({args1}))"
        | .notUndec, none => some s!"MATHRI_RM_TRYN({ty}, {f'}, ({params}), ({args}), {gname}, ({gargs}))"
        | .notUndec, some L =>
          some s!"MATHRI_RM_TRYNV({ty}, {L}, {rtyOf a.is64}, {f'}, ({params}), ({args}), {gname}, ({gargs}), {f1 L}, ({args1}))"
        | .notNaNIn, none => some s!"MATHRI_RM_TRYI({ty}, {f'}, ({params}), ({args}), {gname}, ({gargs}))"
        | .notNaNIn, some L =>
          some s!"MATHRI_RM_TRYIV({ty}, {L}, {f'}, ({params}), ({args}), {gname}, ({gargs}), \
            {if a.is64 then "mathri_f64" else "mathri_f32"}_in, {f1 L}, ({args1}))"
      match a.dom, try?, at_ with
      | .all, _, _ => out := out.push <| if switch then s!"  {entry}({f'}, {gname}, {gargs});"
          else s!"  MATHRI_RM_ALT({gname}, {gargs});"
      | .first lo b w, _, _ =>
        out := out.push <| match L with
          | none => s!"  MATHRI_RM_FIRST64({gname}, {hex lo}, {hex (min b w)}, x);"
          | some L => s!"  MATHRI_RM_FIRST64V({gname}, {hex lo}, {hex b}, {hex (min b w)}, {L}, x);"
      | .window lo b _, some t, some i =>
        if let some L := L then
          -- Lanes outside the window call the scalar entry. No vector retry is needed.
          out := (out.set! i t).push s!"  MATHRI_RM_ENTRY_TRY({f}_x{L}, x);"
          tried := true
        else
          out := (out.insertIdx! (i + 1) t).push s!"  MATHRI_RM_WINDOW64({f}, {gname}, {hex lo}, {hex b}, x);"
      | .below b, none, _ => out := out.push s!"  MATHRI_RM_ALT64({f}, {gname}, {hex b}, x);"
      | _, some t, some i =>
        out := (out.insertIdx! (i + 1) t).push <|
          if switch then s!"  {entry}({f'}, {f'}__try, {args});" else s!"  MATHRI_RM_ENTRY_TRY({f'}, {args});"
        tried := true
      | _, _, _ => throw s!"{n}: no macro of the rounding-mode guard"
      k := k + 1
    else out := out.push l
  if k != 1 then throw s!"{n}: no plain rounding-mode guard to replace"
  let sto (l : String) := if tried then "MATHRI_IMPL_TRY " ++ (l.drop "MATHRI_IMPL ".length).toString else l
  let gdefn := "\n".intercalate ((g.defn.splitOn "\n").map fun l => if l == gdecl then sto l else l)
  return ({ p with helpers := p.helpers ++ g.helpers,
                   defn := sto (gdecl.dropEnd 2).toString ++ ";\n" ++ "\n".intercalate out.toList ++ gdefn,
                   refs := p.refs ++ g.refs }, fs2)

/-- `c` (by lanes) with `a`'s program outside round-to-nearest where `r` says, elsewhere `old`.
An FMA override needs an existing FMA entry so that `Prog.split` has already isolated the no-FMA build. -/
def onCode (n : String) (a : Alt64Ref) (r : Registry.Reach) (c old : Option Nat → Code) (oldFma : Option Bool)
    (L : Option Nat) : Code := fun fs => do
  if a.fma && oldFma != some true then
    throw s!"{n}: an FMA override without an FMA program for the directed modes"
  match useOf r L with
  | none => old L fs
  | some u =>
    if oldFma.isSome && u != .all then throw s!"{n}: two programs for the directed modes, one on some targets only"
    alt64Code n a L (c L) u fs

/-- `p`, the same program in both ladders, as two: for `a`, a program with an FMA that only targets with
hardware FMA are to run. -/
def Prog.split (p : Prog) (a : Alt64Ref) : Prog :=
  if p.when == .any && p.nf.isNone && a.fma then
    { p with nf := some (p.code, p.vcode, p.theorem_), nvtheorem := p.vtheorem, naxiom := p.axiom_,
             nvaxiom := p.vaxiom }
  else p

/-- `p` running, outside round-to-nearest, the program of `Mathri.Registry.altModes64` or `tryModes` on part
of the domain in place of the guard (`alt64Code`): the scalar program and the SPMD versions, which then run
that program's SPMD versions. The FMA-free program does the same with an entry of
`Mathri.Registry.altModes64NoFma` or `tryModesNoFma`. -/
def withAlt64 (p : Prog) : Except String Prog := do
  let a? := if p.when == .nofma then none else alt64Refs.find? (·.name == p.name)
  -- a fallback of `altModes32` may have the name `anyName` and is no `static` function
  let n? := (alt64NfRefsNamed (if p.alt.isSome then (anyName · ++ "_nf") else anyName)).find? (·.name == p.name)
  let o? := if p.when == .nofma then none else alt64OnRefs.find? (·.1.name == p.name)
  if a?.isNone && n?.isNone && o?.isNone then return p
  -- the FMA-free program may take one where the program with FMA has a fallback of `altModes32` (`withAlt`)
  let other := if a?.isNone && o?.isNone && p.nf.isSome then p.nfAlt.isSome || p.nfAnyMode.isSome
    else p.alt.isSome || p.anyMode.isSome
  if p.ival || p.dir.isSome || other || p.crMode.isSome then
    throw s!"{p.name}: a program for part of the domain outside round-to-nearest, with no need of it"
  for r in a?.toList ++ n?.toList ++ o?.toList.map (·.1) do
    if r.is64 != p.is64 || r.sig != p.sig then
      throw s!"{p.name}: the program run outside round-to-nearest takes other arguments"
  let p := match a? with | some a => p.split a | none => p
  let mut q := p
  if let some a := a? then
    if a.implThm != p.theorem_ || a.acc != p.acc then
      throw s!"{p.name}: the program run outside round-to-nearest is not the one printed"
    q := { q with code := alt64Code p.name a none p.code,
                  vcode := fun L => alt64Code p.name a (some L) (p.vcode L),
                  alt64 := some a.told }
  if let some (o, r) := o? then
    if o.implThm != p.theorem_ || o.acc != p.acc then
      throw s!"{p.name}: the program run outside round-to-nearest is not the one printed"
    let by_ (p : Prog) (L : Option Nat) : Code := match L with | none => p.code | some L => p.vcode L
    let c := onCode p.name o r (by_ p) (by_ q) (a?.map (·.fma))
    q := { q with code := c none, vcode := fun L => c (some L), onAlt := some (implName o.altName, o.theorem_, r) }
  if let some n := n? then
    if n.acc != p.acc then
      throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
    match p.when, p.nf with
    | .nofma, _ =>
      if n.implThm != p.theorem_ then
        throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
      q := { q with code := alt64Code p.name n none p.code,
                    vcode := fun L => alt64Code p.name n (some L) (p.vcode L) (nfUse p.name L),
                    alt64 := some n.told }
    | _, some (c, v, t) =>
      if n.implThm != t then
        throw s!"{p.name}: the FMA-free program run outside round-to-nearest is not the one printed"
      q := { q with nf := some (alt64Code p.name n none c,
                                fun L => alt64Code p.name n (some L) (v L) (nfUse p.name L), t),
                    nfAlt64 := some n.told }
    | _, none =>
      throw s!"{p.name}: in Registry.altModes64NoFma, but the same program in both ladders"
  return q

/-- Entries of `Mathri.AltDir64` and `Mathri.TryDir`, `name` the family. -/
def altDirRefsOf (ds : List AltDir64) (ts : List TryDir) (name : String) : List Alt64Ref :=
  let n := anyName name
  ds.map (fun a =>
    let g := rename .f64 a.alt n
    let v := a.spmd.elim g fun q => rename .f64 q.val n
    { name := a.func, implThm := "", acc := .cr, is64 := true, sig := .one, altName := n,
      fma := Kind.hasFma .f64 g || Kind.hasFma .f64 v, code := printFn .f64 g,
      vcode := printVec .f64 v, dom := .range a.lo a.bound,
      theorem_ := a.theorem_ }) ++
  ts.map fun a =>
    let g := rename a.k a.alt n
    { name := a.func, implThm := "", acc := .cr, is64 := a.k.is64, sig := Sig.of a.k.arity a.k.intArg,
      altName := n, fma := a.k.hasFma g, code := printFn a.k g, vcode := printVec a.k g, dom := .notNaN,
      theorem_ := a.theorem_ }

/-- An entry of `Mathri.TryDirSplit`: another program in the SPMD versions. -/
def altDirRefsOfSplit (ts : List TryDirSplit) (name : String) : List Alt64Ref :=
  ts.flatMap fun a =>
    let k := a.scalar.k
    let v := rename k a.spmd (anyName name)
    (altDirRefsOf [] [a.scalar] name).map fun r => { r with vcode := printVec k v, fma := r.fma || k.hasFma v }

/-- The entries of `Mathri.Registry.altDirs64`, `tryDirs` and `tryDirSplit`, `name` the family. -/
def altDirRefs (name : String) : List Alt64Ref :=
  altDirRefsOf reg.altDirs64 reg.tryDirs name ++ altDirRefsOfSplit reg.tryDirSplit name

/-- The entries of `Mathri.Registry.altDirs64NoFma` and `tryDirsNoFma`. -/
def altDirNfRefs (name : String) : List Alt64Ref := altDirRefsOf reg.altDirs64NoFma reg.tryDirsNoFma name

/-- `p` with the fast paths of `Mathri.Registry.altDirs64` or `tryDirs` for its directed modes (`withDir`): the
program with hardware FMA and its SPMD versions run it first outside round-to-nearest, and take the interval
version where it returns NaN (`alt64Code`). The FMA-free program does the same with an entry of
`altDirs64NoFma` or `tryDirsNoFma`; without one it keeps the interval version alone. -/
def withAltDir64 (p : Prog) : Except String Prog := do
  let some (g, _) := p.dir | return p
  let find (l : List Alt64Ref) := l.find? (fun a => s!"mathri_{a.name}_in" == g)
  let a? := find (altDirRefs p.name)
  let n? := find (altDirNfRefs p.name)
  let o? := reg.altDirsFma.findSome? fun (f, r) => (n?.filter (·.name == f)).map (·, r)
  for a in a?.toList ++ n?.toList do
    if a.is64 != p.is64 || a.sig != p.sig || p.acc != .cr then
      throw s!"{p.name}: a fast path for the directed modes of a program that is not correctly rounded, of \
        the same arguments"
  let mut q := p
  if let some a := a? then
    if p.when == .nofma || (p.when == .any && p.nf.isNone) then
      throw s!"{p.name}: a fast path for the directed modes, with FMA, of a program without an FMA-free one"
    q := { q with code := alt64Code p.name a none p.code,
                  vcode := fun L => alt64Code p.name a (some L) (p.vcode L),
                  altDir64 := some (implName a.altName, a.theorem_) }
  if let some (a, r) := o? then
    if a?.isSome || p.nf.isNone then
      throw s!"{p.name}: in Registry.altDirsFma, with a fast path of its own or without an FMA-free program"
    let old (L : Option Nat) : Code := match L with | none => p.code | some L => p.vcode L
    let c := onCode p.name a r old old none
    q := { q with code := c none, vcode := fun L => c (some L), onAlt := some (implName a.altName, a.theorem_, r) }
  if let some a := n? then
    if a.fma then throw s!"{p.name}: an FMA-free fast path for the directed modes that uses FMA"
    if let some (c, v, t) := p.nf then
      q := { q with nf := some (alt64Code p.name a none c, fun L => alt64Code p.name a (some L) (v L) (nfUse p.name L), t),
                    nfAltDir64 := some (implName a.altName, a.theorem_) }
    else if p.when == .nofma then
      q := { q with code := alt64Code p.name a none p.code,
                    vcode := fun L => alt64Code p.name a (some L) (p.vcode L) (nfUse p.name L),
                    nfAltDir64 := some (implName a.altName, a.theorem_) }
  return q

/-- The entry of `Mathri.Registry.altDirs64NoFma` that the FMA-free program of `p` tries first, when `p` is a
program of `Mathri.Registry.crModes64NoFma`: right in every mode by itself, it has no interval version to
take the inputs that the entry leaves (`withAltDir64`). -/
def first64Of (p : Prog) : Option Alt64Ref :=
  if p.nf.isSome && p.dir.isNone && cr64Names.contains p.name && crNfRefs.any (·.1 == p.name) then
    reg.altDirs64NoFma.findSome? fun d =>
      if s!"mathri_{d.func}_cr" == p.name then
        (altDirRefsOf [d] [] p.name).head?.map ({ · with dom := .first d.lo d.bound d.worth })
      else none
  else none

/-- `p`, checked by `withCR`, whose FMA-free program tries the entry `first64Of p` first in the directed
modes: `alt64Code` in place of the guard that `withCR` drops. -/
def withFirst64 (p : Prog) : Except String Prog := do
  let some a := first64Of p | return p
  if a.fma then throw s!"{p.name}: an FMA-free fast path for the directed modes that uses FMA"
  let some (c, v, t) := p.nf | return p
  return { p with nf := some (alt64Code p.name a none c, fun L => alt64Code p.name a (some L) (v L) (nfUse p.name L), t),
                  nfAltDir64 := some (implName a.altName, a.theorem_) }

/-- An entry of `Mathri.Registry.altInsNoFma` or `tryInsNoFma`: the program and its theorem. -/
structure AltInRef where
  {Fn : Type}
  k : InKind Fn
  fn : Fn
  scalar : Option Fn
  dom : AltOn
  theorem_ : String

def altInRefs : List AltInRef :=
  reg.altInsNoFma.map (fun a => ⟨a.F.progs, a.fn, none, .all, a.theorem_⟩) ++
    reg.tryInsNoFma.map (fun a => ⟨a.F.progs, a.fn, a.scalar.map Subtype.val, .notNaNIn, a.theorem_⟩) ++
    reg.tryInsNoFmaF.map fun a => ⟨a.F.progs, a.fn, none, .notNaNIn, a.theorem_⟩

/-- The FMA-free interval version `p` with the program of an entry of `Mathri.Registry.altInsNoFma` outside
round-to-nearest, in place of the rounding-mode guard: another program of the family that encloses in every
mode, where the one of round-to-nearest is the faster there. An entry of `Mathri.Registry.tryInsNoFma` does
it but for the arguments it leaves to the change of mode.

With hardware FMA, where `Mathri.Registry.altInsFma` says, `p` runs the same program, or those of the entries of
`altInsNoFma` that use FMA, when it has any: the first the scalar program, the last that of the SPMD versions. -/
def withAltIn (p : Prog) : Except String Prog := do
  let (fs, ns) := (altInRefs.filter fun a => a.k.name a.fn == p.name).partition fun a => a.k.hasFma a.fn
  let some ⟨k, fn, scalar, dom, thm⟩ := ns.head? |
    if fs.isEmpty then return p else throw s!"{p.name}: in Registry.altInsNoFma only with FMA"
  let sf := scalar.getD fn
  if k.hasFma fn || k.hasFma sf then throw s!"{p.name}: in Registry.altInsNoFma or tryInsNoFma with a program that uses FMA"
  -- a program that leaves arguments to `p`'s own may be one that cannot fail (`Mathri.TryInF`)
  if k.hasFail fn != k.hasFail sf || k.hasFail fn != p.fails && !(dom matches .notNaNIn && p.fails) then
    throw s!"{p.name}: in Registry.altInsNoFma, one program can fail, one not"
  if !p.ival then
    throw s!"{p.name}: in Registry.altInsNoFma or tryInsNoFma, but no interval version"
  let g := InKind.rename k fn (anyName p.name)
  let sg := InKind.rename k sf (anyName p.name)
  let r : Alt64Ref := { name := p.name, implThm := "", acc := .cr, is64 := k.is64, sig := Sig.of k.arity k.intArg,
                        altName := anyName p.name, fma := false,
                        code := printInFn "in" k sg, vcode := printInVec "in" k g,
                        dom, theorem_ := thm }
  let alt := some (implName r.altName, thm)
  -- the same program with and without FMA: two, as the one with FMA may have a guard of its own
  let (c, v, t) := p.nf.getD (p.code, p.vcode, p.theorem_)
  let mut q := p
  if let some (_, where_) := reg.altInsFma.find? fun (n, _) => s!"mathri_{n}" == p.name then
    let old (L : Option Nat) : Code := match L with | none => p.code | some L => p.vcode L
    let c ← match fs.head?, fs.getLast? with
      | some s, some v => do
        if p.nf.isNone || !p.fma || fs.length > 2 then
          throw s!"{p.name}: in Registry.altInsNoFma with FMA, but no FMA-free variant, or more than two"
        for a in [s, v] do
          if a.k.hasFail a.fn || a.scalar.isSome || !(a.dom matches .all) then
            throw s!"{p.name}: in Registry.altInsNoFma with FMA, a program for part of the domain"
        let rf := { r with fma := true, dom := .all, theorem_ := s.theorem_,
                           code := printInFn "in" s.k (InKind.rename s.k s.fn (anyName p.name)),
                           vcode := printInVec "in" v.k (InKind.rename v.k v.fn (anyName p.name)) }
        -- `old` has the plain guard, not a second program, so that `rf` may run on some targets only
        pure fun L => match useOf where_ L with
          | none => old L
          | some u => alt64Code p.name rf L (old L) u
      | _, _ => pure (onCode p.name r where_ old old none)
    let thms := if fs.isEmpty then thm else " and ".intercalate (fs.map (·.theorem_)).eraseDups
    q := { q with code := c none, vcode := fun L => c (some L), onAlt := some (implName r.altName, thms, where_) }
  else if !fs.isEmpty then throw s!"{p.name}: in Registry.altInsNoFma with FMA, but not in altInsFma"
  if let some (a, where_) := reg.tryInsFma.find? fun (a, _) => a.F.progs.name a.fn == p.name then
    let k := a.F.progs
    if !k.hasFma a.fn || p.nf.isNone then
      throw s!"{p.name}: in Registry.tryInsFma, but the program or the interval version has no FMA"
    if k.hasFail a.fn || p.fails then throw s!"{p.name}: in Registry.tryInsFma, but one of the programs can fail"
    let g := InKind.rename k a.fn (anyName p.name)
    let r : Alt64Ref := { name := p.name, implThm := "", acc := .cr, is64 := k.is64, sig := Sig.of k.arity k.intArg,
                          altName := anyName p.name, fma := true, code := printInFn "in" k g,
                          vcode := printInVec "in" k g, dom := .notNaNIn, theorem_ := a.theorem_ }
    let q₀ := q
    let c (L : Option Nat) : Code := match useOf where_ L with
      | none => match L with | none => q₀.code | some L => q₀.vcode L
      | some .all => alt64Code p.name r L (match L with | none => p.code | some L => p.vcode L)
      | some _ => fun _ => throw s!"{p.name}: in Registry.tryInsFma on some targets only"
    q := { q with code := c none, vcode := fun L => c (some L), onAltF := some (implName r.altName, a.theorem_, where_) }
  return { q with nf := some (alt64Code p.name r none c, fun L => alt64Code p.name r (some L) (v L) (nfUse p.name L), t),
                  naxiom := if p.nf.isSome then p.naxiom else p.axiom_, nfAltIn := alt }

/-- The interval version `p` with FMA running the program of its entry of `Mathri.Registry.altInsOn` outside
round-to-nearest, where the entry's `Reach` says, in place of the rounding-mode guard. -/
def withAltInOn (p : Prog) : Except String Prog := do
  let some (a, where_) := reg.altInsOn.find? (fun (a, _) => a.F.progs.name a.fn == p.name) | return p
  let k := a.F.progs
  if !p.ival || p.anyMode.isSome || p.onAlt.isSome then
    throw s!"{p.name}: in Registry.altInsOn, with no need of it"
  -- the program of `altInsNoFma` is the one without FMA; `p` without a variant of its own would be both
  if !k.hasFma a.fn || p.nf.isNone then
    throw s!"{p.name}: in Registry.altInsOn, but no program with an FMA beside one without"
  if k.hasFail a.fn != p.fails then
    throw s!"{p.name}: in Registry.altInsOn, one program can fail, one not"
  let g := InKind.rename k a.fn (anyName p.name)
  let r : Alt64Ref := { name := p.name, implThm := "", acc := .cr, is64 := k.is64, sig := Sig.of k.arity k.intArg,
                        altName := anyName p.name, fma := true,
                        code := printInFn "in" k g, vcode := printInVec "in" k g,
                        dom := .all, theorem_ := a.theorem_ }
  let old (L : Option Nat) : Code := match L with | none => p.code | some L => p.vcode L
  let c (L : Option Nat) : Code := match useOf where_ L with
    | none => old L
    | some u => alt64Code p.name r L (old L) u
  return { p with code := c none, vcode := fun L => c (some L), onAlt := some (implName r.altName, a.theorem_, where_) }

/-- The interval version `p` with FMA with the program of an entry of `Mathri.Registry.tryIns` tried outside
round-to-nearest, in place of the rounding-mode guard: as an entry of `tryInsNoFma` does without FMA
(`withAltIn`, which comes first). -/
def withTryIn (p : Prog) : Except String Prog := do
  let some a := reg.tryIns.find? (fun a => a.F.progs.name a.fn == p.name) | return p
  let k := a.F.progs
  let sf := (a.scalar.map Subtype.val).getD a.fn
  if !p.ival then throw s!"{p.name}: in Registry.tryIns, but no interval version"
  if p.onAlt.isSome then throw s!"{p.name}: in Registry.tryIns and altInsFma"
  if k.hasFail a.fn || k.hasFail sf then throw s!"{p.name}: in Registry.tryIns with a program that can fail"
  let r : Alt64Ref := { name := p.name, implThm := "", acc := .cr, is64 := k.is64, sig := Sig.of k.arity k.intArg,
                        altName := anyName p.name, fma := true,
                        code := printInFn "in" k (InKind.rename k sf (anyName p.name)),
                        vcode := printInVec "in" k (InKind.rename k a.fn (anyName p.name)),
                        dom := .notNaNIn, theorem_ := a.theorem_ }
  -- without hardware FMA a program for both builds keeps its guard
  let p := p.split r
  if p.nf.isNone then throw s!"{p.name}: in Registry.tryIns, but without a program for each build"
  return { p with code := alt64Code p.name r none p.code, vcode := fun L => alt64Code p.name r (some L) (p.vcode L),
                  altIn := some (implName r.altName, a.theorem_) }

/-- The interval version `p` with the program of an entry of `Mathri.Registry.altIns` outside round-to-nearest
where the target has an FMA, on the lanes of its `Reach`, in place of the rounding-mode guard. -/
def withAltInFma (p : Prog) : Except String Prog := do
  let some (a, where_) := reg.altIns.find? (fun (a, _) => a.F.progs.name a.fn == p.name) | return p
  if p.nf.isNone || p.onAlt.isSome || !p.ival then
    throw s!"{p.name}: in Registry.altIns, but without an FMA-free program of its own, or in altInsFma too"
  if a.F.progs.hasFail a.fn then throw s!"{p.name}: in Registry.altIns with a program that can fail"
  let g := InKind.rename a.F.progs a.fn (anyName p.name)
  let res := if p.sincos.isSome then "sincos" else "in"
  let r : Alt64Ref := { name := p.name, implThm := "", acc := .cr, is64 := a.F.progs.is64,
                        sig := Sig.of a.F.progs.arity a.F.progs.intArg, altName := anyName p.name,
                        fma := a.F.progs.hasFma a.fn, code := printInFn res a.F.progs g,
                        vcode := printInVec res a.F.progs g, dom := .all, theorem_ := a.theorem_ }
  let c (L : Option Nat) : Code :=
    let old : Code := match L with | none => p.code | some L => p.vcode L
    match useOf where_ L with
    | none => old
    | some u => alt64Code p.name r L old u
  return { p with code := c none, vcode := fun L => c (some L),
                  onAlt := some (implName r.altName, a.theorem_, where_) }

/-- The program of an interval version, checked to have its name and no `fail` node. -/
def progOfIn {Fn : Type} (F : InFamily Fn) (i : InImpl F) : Except String Prog := do
  let k := F.progs
  let name := k.name i.fn
  let sfx := match F.sincos with | some a => a.suffix | none => "in"
  if name != s!"mathri_{F.name}_{sfx}" then throw s!"{name}: not the interval version of {F.name}"
  if F.sincos.isSome && (k.arity != 1 || k.intArg) then throw s!"{name}: `sincos` with two arguments"
  let res := if F.sincos.isSome then "sincos" else "in"
  -- only a family whose promise says where a run may fail (`InFamily.mayFail`) can fail
  let fails := k.hasFail i.fn
  if fails && F.mayFail.isNone then throw s!"{name}: an interval version that can fail"
  if let some v := i.nf then
    if k.name v.fn != name then throw s!"{name}: its FMA-free variant is named {k.name v.fn}"
    if k.hasFma v.fn then throw s!"{name}: its FMA-free variant uses FMA"
    if k.hasFail v.fn != fails then throw s!"{name}: its variants differ in whether they can fail"
    -- a program without FMA may still have a variant: another program, faster on targets without it
    if v.theorem_ == i.theorem_ then throw s!"{name}: its own FMA-free variant"
  -- the program of the SPMD versions, when another
  let vs := reg.inSpmd.filter fun v => v.F.progs.name v.impl.fn == name
  if vs.length > 1 then throw s!"{name}: two programs in Registry.inSpmd"
  let vi := vs.head?
  if let some v := vi then
    if v.F.progs.hasFail v.impl.fn != fails then throw s!"{name}: its SPMD program differs in whether it can fail"
    if v.impl.theorem_ == i.theorem_ then throw s!"{name}: its own SPMD program"
    if k.hasFma i.fn && i.nf.isNone then throw s!"{name}: an SPMD program, but no FMA-free variant"
  return { name, func := F.name, is64 := k.is64, acc := .cr, work := false,
           sig := Sig.of k.arity k.intArg,
           theorem_ := i.theorem_, axiom_ := i.axiom_, fma := k.hasFma i.fn,
           when := if k.hasFma i.fn && i.nf.isNone then .fma else .any,
           code := printInFn res k i.fn, vcode := (vi.map fun v => printInVec res v.F.progs v.impl.fn).getD (printInVec res k i.fn),
           vtheorem := vi.map (·.impl.theorem_), vaxiom := vi.bind fun _ => i.axiom_,
           nf := i.nf.map fun v => (printInFn res k v.fn, printInVec res k v.fn, v.theorem_),
           naxiom := i.axiom_, ival := true, sincos := F.sincos,
           fails,
           bodies :=
             let bs := (i.nf.toList.map (·.fn)).map (bodyOfIn k)
             let b := bodyOfIn k i.fn
             ⟨b :: bs, (vi.map fun v => bodyOfIn v.F.progs v.impl.fn).getD b :: bs⟩ }

def ratStr (q : ℚ) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def accStr (a : Acc) (u : Registry.AccUnit := .ulp) : String :=
  match a, u with
  | .cr, _ => "correctly rounded"
  | .p n, .ulp => s!"within 2^{n} ulp"
  | .p n, .cond => s!"within 2^{n} (1 + K) ulp, K the condition number"
  | .p n, .amp => s!"within 2^{n} ulp or units of the amplitude"

/-- What a program promises, in words. -/
def promStr (p : Prog) : String :=
  match p.sincos with
  | some a => s!"sine and cosine, each {accStr a}"
  | none => if p.ival then "an enclosure" else accStr p.acc p.unit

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
functions it names in `funs`, so the files naming it are known when it is placed. The functions of
`theirs` have files in the library printed before: only what the files of this one name is placed. -/
def place (funs : Funs) (theirs : Std.HashSet String) (progs : Array (String × Array String)) :
    Std.HashMap String Unit' := Id.run do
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
    if theirs.contains f.name then
      if !us.isEmpty then out := out.insert f.name (.own f.name)
      continue
    -- named by functions of `theirs` alone
    if us.isEmpty && !theirs.isEmpty then continue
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
def _root_.Mathri.Emit.Fun.externAttr (f : Fun) : String := match f.hint with
  | some .cold => "MATHRI_HIDDEN MATHRI_NOINLINE MATHRI_COLD "
  | _ => "MATHRI_HIDDEN "

/-- Its definition, in its own file. -/
def _root_.Mathri.Emit.Fun.hidden (f : Fun) : String := f.externAttr ++ f.proto ++ f.body

/-- Its declaration, in `internal.h`. -/
def _root_.Mathri.Emit.Fun.decl (f : Fun) : String :=
  f.struct_ ++ f.externAttr ++ (if f.hint.isNone then "extern " else "") ++ f.proto ++ ";\n"

/-- `text` under `#if MATHRI_FMA` when `fma`. -/
def fmaIf (fma : Bool) (text : String) : String :=
  if fma then "#if MATHRI_FMA\n" ++ text ++ "#endif\n" else text

def genLine : String := s!"/* Generated by {Lib.by_}. Do not edit. */\n"

/-- The functions and tables of `funs` that the library in `dir` has in files of their own, checked
to be the same there, down to the functions they name: `funs` print one text for a name, and a
library printed from other sources may have another. -/
def theirsIn (dir : System.FilePath) (funs : Funs) : IO (Except String (Std.HashSet String)) := do
  let byName : Std.HashMap String Fun := funs.foldl (fun m f => m.insert f.name f) {}
  let mut texts : Std.HashMap String String := {}
  for f in funs do
    if ← (dir / ownPath f).pathExists then
      texts := texts.insert f.name ((← IO.FS.readFile (dir / ownPath f)).replace "\r\n" "\n")
  let has (text part : String) : Bool := (text.splitOn part).length > 1
  for f in funs do
    let some text := texts[f.name]? | continue
    let differs (n part : String) := s!"{dir / ownPath f}: another {n}, without the line\n\
      {((part.splitOn "\n").find? (!has text ·)).getD ""}\nRun mathri-emit on {dir} first."
    let own := if f.hint == some .hot then f.text else f.hidden
    if !has text own then return .error (differs f.name own)
    -- the functions in its file (`static`)
    let mut todo := f.refs.toList
    let mut seen : Std.HashSet String := {}
    while true do
      let r :: rest := todo | break
      todo := rest
      if seen.contains r || texts.contains r then continue
      seen := seen.insert r
      let some g := byName[r]? | return .error (differs r "")
      if !has text g.text then return .error (differs r g.text)
      todo := g.refs.toList ++ todo
  return .ok (texts.fold (fun acc n _ => acc.insert n) {})

/-- The beginning of a file of `unit`: `internal.h`, then the headers of the functions its own
functions (`own`, in the order of `funs`) and its main text name (`refs`), then those functions,
`static`. -/
def unitHead (funs : Funs) (theirs : Std.HashSet String) (pl : Std.HashMap String Unit') (unit : Unit')
    (refs : Array String) (up : String) : String := Id.run do
  let own := funs.filter fun f => pl.get? f.name == some unit && unit != .own f.name
  let named := own.foldl (fun acc f => acc ++ f.refs) refs
  let mut incs := ""
  for f in funs do
    if f.hint == some .hot && pl.get? f.name == some (.own f.name) && named.contains f.name &&
        unit != .own f.name then
      incs := incs ++ s!"#include \"{up}{if theirs.contains f.name then "../" else ""}{ownPath f}\"\n"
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

/-- `a` on the M4, `b` elsewhere, `a` alone when they agree. -/
def perArch (a b : String) : String :=
  if a == b then a else "#if MATHRI_M4\n" ++ a ++ "#else\n" ++ b ++ "#endif\n"

/-- A family's public names and the programs behind them. -/
structure Disp where
  func : String
  is64 : Bool
  sig : Sig
  doc : String
  /-- The accuracy, the programs with hardware FMA and those without (`none`: the family exists
  only with FMA), each as the program of scalar code and that of the SPMD versions. -/
  rows : List (Acc × (String × String) × Option (String × String))
  /-- The same on the M4 (`Registry.Fam.ladderM4`, `ladderNoFmaM4`). -/
  rowsM4 : List (Acc × (String × String) × Option (String × String))
  /-- No `mathri_<func>_cr`, and why (`Family.noCR`). -/
  noCR : Option String := none
  /-- The `N` of the first `mathri_<func>_pN` (`Registry.Fam.minP`). -/
  minP : Nat := 0
  /-- What the accuracies count (`Registry.Fam.unit`): the names are `mathri_<func>_pN`, `_pNk` or `_pNa`. -/
  unit : Registry.AccUnit := .ulp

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
  if φ.unit != .ulp && F.noCR.isNone then throw s!"{F.name}: a `unit` other than ulps for a family with `cr`"
  let rows ← dispRows F φ.minP φ.ladder φ.ladderNoFma ""
  let rowsM4 ← dispRows F φ.minP φ.ladderM4 φ.ladderNoFmaM4 " on the M4"
  if rows.any (·.2.2.isNone) != rowsM4.any (·.2.2.isNone) then
    throw s!"{F.name}: public names without FMA on the M4 or elsewhere, not on both"
  -- the FMA-free programs have no FMA (`progOf` checks the work versions too)
  for m in φ.ladderNoFma ++ φ.ladderNoFmaM4 ++ φ.workNoFma do
    for q in m.progs do
      for i in [some q.impl, q.spmd].filterMap id do
        if F.progs.hasFma i.fn then
          throw s!"{F.progs.name i.fn}: in the FMA-free ladder of {F.name}, with an FMA"
  return { func := F.name, is64 := F.progs.is64, sig := sigOf F,
           doc := F.doc, noCR := F.noCR, minP := φ.minP, unit := φ.unit,
           rows, rowsM4 }

/-- A family's programs by name, in the order of the C: those of its ladder and work versions with
FMA, each with the entry of the same name in the FMA-free ones, if any, then those of the FMA-free
ones alone; before them, whether the first and the second are work versions (alike when there is
one). A name is once in each list. -/
def pairs (φ : Registry.Fam) :
    Except String (List (Bool × Bool × Option (Registry.Rung φ.F) × Option (Registry.Rung φ.F))) := do
  let lad := φ.ladder ++ φ.ladderM4
  let ladNf := φ.ladderNoFma ++ φ.ladderNoFmaM4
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

/-- The suffix of a public name: `cr`, or `pN` with the letter of its unit. -/
def accName (a : Acc) (k : Registry.AccUnit) : String := a.suffix ++ k.suffix

def exportName (func : String) (a : Acc) (k : Registry.AccUnit := .ulp) : String := s!"mathri_{func}_{accName a k}"

/-- `mathri_f_p0..p2 run mathri_f_p0`, … : the names grouped by the programs they run, in scalar
code and in their SPMD versions. -/
def ranges (func : String) (rows : List (Acc × String × String)) (thm : String → String) (k : Registry.AccUnit := .ulp) :
    String :=
  let groups := rows.foldl (fun (acc : List (List Acc × (String × String))) (a, t) =>
    match acc with
    | (accs, t') :: rest => if t == t' then (accs ++ [a], t') :: rest else ([a], t) :: acc
    | [] => [([a], t)]) []
  ",\n   ".intercalate <| groups.reverse.map fun (accs, (s, v)) =>
    let names := match accs.head?, accs.getLast? with
      | some a, some b => if a == b then exportName func a k else s!"{exportName func a k}..{accName b k}"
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

/-- The parameters of a scalar function of signature `s` on `T`: `T x`, `T x, T y`, `T x, int64_t n`, `int32_t n, T x`. -/
def declS (s : Sig) (T : String) : String := s.decl T (if s == .intl then "int32_t" else "int64_t")

/-- The parameters of its version on `L` lanes (`mathri_i64xL`, or `mathri_i32xL`, for the integer). -/
def declV (s : Sig) (is64 : Bool) (L : Nat) : String :=
  s.decl (vtyOf is64 L) (if s == .intl then s!"mathri_i32x{L}" else s!"mathri_i64x{L}")

/-- The arguments of the call of the program on `L` lanes behind a public name: an `int32_t` is widened. -/
def argsV (s : Sig) (L : Nat) : String := if s == .intl then s!"x, mathri_convertvector(n, mathri_i64x{L})" else s.args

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
def declMacros (noCR : Bool := false) (more : List Sig := []) : String := Id.run do
  let mut out := "/* MATHRI_GRID32(D, f) and MATHRI_GRID64(D, f) apply D(f, a) to every accuracy a of the
   public names mathri_<f>_<a>; MATHRI_DECL32 and MATHRI_DECL64 declare one name and its SPMD
   versions. */\n"
  for is64 in [false, true] do
    let b := bitsOf is64
    let t := rtyOf is64
    out := out ++ gridMacro is64
    -- only when a family has no `cr`, so that the header is unchanged otherwise
    if noCR then out := out ++ gridMacro is64 true
    for n in [Sig.one, .two, .int] ++ more do
      out := out ++ laneMacro s!"MATHRI_DECL{b}{n.sfx}" "f, a" is64
        s!"{t} mathri_##f##_##a({declS n t});"
        (fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L});") hdrGuard
  return out

/-- The names of the macros `declMacros` defines. -/
def declMacroNames (noCR : Bool := false) (more : List Sig := []) : List String :=
  (((declMacros noCR more).splitOn "\n").filterMap fun l =>
    if l.startsWith "#define " then
      some ((((l.drop 8).toString.splitOn "(").head!).splitOn " ").head!
    else none).eraseDups

/-- For `internal.h`: `MATHRI_THUNKb(f, a, t)` defines `mathri_<f>_<a>` and its SPMD versions as calls
of the program `mathri_impl_<t>`; `MATHRI_EXPORTb(f, a, t)` their rows of `mathri_exports`. With
`split` (a rung that runs other programs in its SPMD versions, `Registry.rungAt`), also the scalar
name alone (`MATHRI_THUNKSb`, `MATHRI_EXPORTSb`) and the SPMD versions alone (`MATHRI_THUNKVb`,
`MATHRI_EXPORTVb`), each defined in the file of the program it calls. With `own := false`, only the
macros of the signatures `more`, for a library whose `../internal.h` has the others. -/
def thunkMacros (split : Bool) (more : List Sig := []) (own : Bool := true) : String := Id.run do
  let mut out := ""
  for is64 in [false, true] do
    let b := bitsOf is64
    let t := rtyOf is64
    for n in (if own then [Sig.one, .two, .int] else []) ++ more do
      let s := s!"{t} mathri_##f##_##a({declS n t}) \{ return mathri_impl_##t({n.args}); }"
      let v := fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L}) \{ return mathri_impl_##t##_x{L}({argsV n L}); }"
      -- a program that can fail is given the public name, for its report
      let sN := s!"{t} mathri_##f##_##a({declS n t}) \{ return mathri_impl_##t##__n(\"mathri_\" #f \"_\" #a, {n.args}); }"
      let vN := fun L => s!"{vtyOf is64 L} mathri_##f##_##a##_x{L}({declV n is64 L}) \{ return mathri_impl_##t##_x{L}__n(\"mathri_\" #f \"_\" #a \"_x{L}\", {argsV n L}); }"
      out := out ++ laneMacro s!"MATHRI_THUNK{b}{n.sfx}" "f, a, t" is64 s v
      out := out ++ laneMacro s!"MATHRI_THUNKN{b}{n.sfx}" "f, a, t" is64 sN vN
      if split then
        out := out ++ s!"#define MATHRI_THUNKS{b}{n.sfx}(f, a, t) {s}\n"
        out := out ++ s!"#define MATHRI_THUNKNS{b}{n.sfx}(f, a, t) {sN}\n"
        out := out ++ laneMacro s!"MATHRI_THUNKV{b}{n.sfx}" "f, a, t" is64 "" v
        out := out ++ laneMacro s!"MATHRI_THUNKNV{b}{n.sfx}" "f, a, t" is64 "" vN
    unless own do continue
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
  | .m4 => "#if MATHRI_M4\n" ++ ls ++ "#endif\n"
  | .other => "#if !MATHRI_M4\n" ++ ls ++ "#endif\n"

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
  let split := (d.rows ++ d.rowsM4).any fun (_, t, u) => t.1 != t.2 || u.any fun u => u.1 != u.2
  let b := bitsOf d.is64
  let tag := if only then "fma" else "any"
  let short (t : String) := (t.drop 7).toString
  let mut defs : Array (String × When × Arch × String) := #[]
  let mut lines := ""
  let mut rows := ""
  for ((a, t, u), (_, tm, um)) in d.rows.zip d.rowsM4 do
    let call (m t : String) := s!"{m}{b}({d.func}, {accName a d.unit}, {short t})\n"
    let call' (m t : String) := s!"{m}({d.func}, {accName a d.unit}, {short t})\n"
    let thunk (t k : String) := s!"MATHRI_THUNK{if fails t then "N" else ""}{k}{b}{d.sig.sfx}"
    -- each name is defined in the file of the program it runs, under the condition it runs it; a
    -- rung that runs another program in its SPMD versions, in the files of both
    let place1 (w : When) (c : Arch) (st : String × String) : Array (String × When × Arch × String) :=
      if st.1 == st.2 then #[(st.1, w, c, call' (thunk st.1 "") st.1)]
      else #[(st.1, w, c, call' (thunk st.1 "S") st.1), (st.2, w, c, call' (thunk st.2 "V") st.2)]
    -- `st` on every processor but the M4, `sm` there
    let place (w : When) (st sm : String × String) : Array (String × When × Arch × String) :=
      if st == sm then place1 w .any st else place1 w .m4 sm ++ place1 w .other st
    let exportOf (st : String × String) : String :=
      if st.1 == st.2 then call "MATHRI_EXPORT" st.1
      else call "MATHRI_EXPORTS" st.1 ++ call "MATHRI_EXPORTV" st.2
    defs := match u with
      | some u =>
        let um := um.getD u
        if u == t && um == tm then defs ++ place .any t tm
        else defs ++ place .fma t tm ++ place .nofma u um
      | none => defs ++ place .fma t tm
    rows := rows ++ perArch (perFma (exportOf tm) (exportOf (um.getD tm)))
      (perFma (exportOf t) (exportOf (u.getD t)))
    let n := exportName d.func a d.unit
    lines := lines ++ s!"{n} {tag}\n"
    for L in lanesOf d.is64 do
      lines := lines ++ s!"{n}_x{L} {tag}\n"
  let fmaRows := d.rows.map fun (a, t, _) => (a, t)
  let nfRows := d.rows.map fun (a, t, u) => (a, u.getD t)
  let fmaM4 := d.rowsM4.map fun (a, t, _) => (a, t)
  let nfM4 := d.rowsM4.map fun (a, t, u) => (a, u.getD t)
  let doc := s!"/* {d.func}: {d.doc}
   {ranges d.func fmaRows (thm true) d.unit}." ++
    (if only then "\n   Only with hardware FMA (MATHRI_FMA)."
     -- the same names, but an FMA-free program under one of them: say so, with its theorem
     else if fmaRows == nfRows &&
         fmaRows.all fun (_, s, v) => thm true s == thm false s && thm true v == thm false v then ""
     else s!"\n   Without hardware FMA: {ranges d.func nfRows (thm false) d.unit}.") ++
    (if fmaM4 == fmaRows then "" else s!"\n   On the Apple M4: {ranges d.func fmaM4 (thm true) d.unit}.") ++
    (if only || nfM4 == nfRows then ""
     else s!"\n   On the Apple M4 without hardware FMA: {ranges d.func nfM4 (thm false) d.unit}.") ++
    (match d.noCR with | some w => s!"\n   No mathri_{d.func}_cr: {w}" | none => "") ++
    (if d.minP == 0 then "" else s!"\n   The names start at mathri_{d.func}_p{d.minP}{d.unit.suffix}: no program is proved more accurate.") ++
    s!"\n   The versions _x{"/_x".intercalate ((lanesOf d.is64).map toString)} run {if split then "their own programs, where named, else the same programs" else "the same programs"} lane by lane. */\n"
  return (defs,
    doc ++ fmaOnly only
      (if d.minP != 0 || d.unit != .ulp then "\n".intercalate (d.rows.map fun (a, _) =>
          s!"MATHRI_DECL{b}{d.sig.sfx}({d.func}, {accName a d.unit})") ++ "\n"
        else s!"MATHRI_GRID{b}{if d.noCR.isSome then "P" else ""}(MATHRI_DECL{b}{d.sig.sfx}, {d.func})\n"),
    lines, fmaOnly only rows)

/-! ## The interval versions' public names -/

/-- The public names of an interval version: `mathri_<func>_in` and its SPMD versions, each a call
of the program. Their definitions, declarations, `exports.txt` lines and `mathri_exports` rows. -/
def emitIn1 (p : Prog) (sfx doc : String) : Array (String × When × Arch × String) × String × String × String := Id.run do
  let pub := s!"mathri_{p.func}_{sfx}"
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
  let hdoc := s!"/* {p.func}_{sfx}: {doc}\n   {pub} runs {p.name} ({lean p.theorem_ p.axiom_}).\n   The versions _x{"/_x".intercalate ((lanesOf p.is64).map toString)} run the same program lane by lane. */\n"
  return (#[(p.name, if only then .fma else .any, .any, defs)], hdoc ++ fmaOnly only decls, lines,
    fmaOnly only rows)

/-- The same; for a program that returns a sine and a cosine, under its accuracy and every weaker one that no
weaker program of the function (`others`: their accuracies) has. -/
def emitIn (p : Prog) (doc : String) (others : List Acc) : Array (String × When × Arch × String) × String × String × String :=
  match p.sincos with
  | none => emitIn1 p "in" doc
  | some a =>
    ((grid p.is64).filter fun b => decide (a.le b) &&
        !others.any fun a' => a' != a && decide (a.le a') && decide (a'.le b)).foldl (fun (d, h, l, r) b =>
      let (d', h', l', r') := emitIn1 p b.suffix (if b == a then doc else s!"as {p.func}_{a.suffix}.")
      (d ++ d', h ++ h', l ++ l', r ++ r')) (#[], "", "", "")

/-! ## The enumeration -/

def implsTypes : String := "/* The enumeration (MATHRI_IMPLS), for the tests: no promise on its contents or its order. Call
   `fn` through its type: `float (*)(float)` (bits 32, lanes 1), `mathri_f32x4 (*)(mathri_f32x4)`
   (bits 32, lanes 4), and so on. */
typedef void (*mathri_fnptr)(void);
typedef struct {
  const char *name;     /* the program's own name, mathri_impl_<name minus mathri_> in the C */
  const char *func;     /* its family: \"sinf\", \"sin\", ... */
  int bits;             /* 32 or 64 */
  int acc;              /* within 2^acc ulp (of the names _pNk and _pNa: 2^acc of their units), -1 for correct rounding, -2 for an enclosure, -3 for a sine and a cosine */
  double max_abs;       /* the promise holds for |x| <= max_abs, 0 for every input */
  int lanes;            /* 1 for the scalar program, else the SPMD version on that many lanes */
  int args;             /* 1 or 2 arguments (float (*)(float, float), ...), or 3 for a float or double
                           and an int64_t (float (*)(float, int64_t), mathri_f32x4 (*)(mathri_f32x4,
                           mathri_i64x4), ...); 4 for three arguments; 5 as 3, but the public names
                           take the integer first, as an int32_t */
  unsigned flags;       /* MATHRI_IMPL_WORK, MATHRI_IMPL_NOFMA, MATHRI_IMPL_OFF */
  const char *theorem;  /* the Lean theorem */
  const char *axiom;    /* the axiom it rests on, or 0 */
  mathri_fnptr fn;
} mathri_impl;
#define MATHRI_IMPL_WORK 1u   /* kept for tests and measurements: no public name runs it */
#define MATHRI_IMPL_NOFMA 2u  /* the FMA-free variant, compiled for a target without FMA */
#define MATHRI_IMPL_OFF 4u    /* public names run it only where MATHRI_M4 is the other way */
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
      | .m4 => ["(MATHRI_M4 ? 0u : MATHRI_IMPL_OFF)"]
      | .other => ["(MATHRI_M4 ? MATHRI_IMPL_OFF : 0u)"]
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
    s!"  \{{cstr p.name}, {cstr p.func}, {if p.is64 then 64 else 32}, {match p.sincos with | some _ => -3 | none => if p.ival then -2 else p.acc.code}, {m}, {L}, {p.sig.code}, {flags nofma half}, {cstr thm}, {a}, (mathri_fnptr){sym}},\n"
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
  let mut out := guardWhen p.when s!"{resOf p none} {implName p.name}({declS p.sig.prog rty});\n"
  for L in lanesOf p.is64 do
    let (o, c) := laneGuard p.is64 L hdrGuard
    out := out ++ o ++ guardWhen p.when s!"{resOf p (some L)} {implName p.name}_x{L}({declV p.sig.prog p.is64 L});\n" ++ c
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

/-- What `check` finds, which `emit` prints. -/
structure Checked where
  progs : Array Prog
  disps : Array Disp
  /-- The public names: the C that runs each, their declarations in the header, and their lines of
  `abi/exports.txt` and of `mathri_exports`. -/
  thunks : Array (String × When × Arch × String)
  decls : String
  exports : String
  exportRow : String
  /-- Whether `abi/exports.txt` has to be recorded again. -/
  newNames : Bool

/-- The theorem behind the program `n`, with hardware FMA or without. -/
def thmOf (progs : Array Prog) (fma : Bool) (n : String) : String := match progs.find? (·.name == n) with
  | some p => match fma, p.nf with
    | false, some (_, _, t) => lean t p.naxiom
    | _, _ => lean p.theorem_ p.axiom_
  | none => "?"

/-- Where the public names are recorded. -/
def abiFile : System.FilePath := s!"abi/exports{match Lib.name with | none => "" | some s => s!"_{s}"}.txt"

/-- Everything that can be wrong with the registry but in the C itself, found before any C is printed:
that takes many times as long. Every error is reported (one can follow from another above it);
`none` if there is any. -/
def check : IO (Option Checked) := do
  let bad ← IO.mkRef 0
  let fail (e : String) : IO Unit := do IO.eprintln e; bad.modify (· + 1)
  if let .error e := tabNamesE then fail s!"Registry.tables: {e}"
  -- the programs, the families' first
  let mut progs : Array Prog := #[]
  let mut disps : Array Disp := #[]
  for φ in reg.fams do
    -- a family with no ladder yet has work versions only, and no public names
    if !φ.ladder.isEmpty then
      match disp φ with
      | .ok d => disps := disps.push d
      | .error e => fail e
    let d := dirRefs.find? (·.func == φ.F.name)
    let entries ← match pairs φ with
      | .ok es => pure es
      | .error e => fail e; pure []
    for (work, nwork, m?, n?) in entries do
      match (progOf φ.F work nwork m? n?).map ({ · with unit := φ.unit }) >>= (withDir · d) >>= withAltDir64 >>= withFirst64 >>= withCR >>= withAny >>= withAlt >>= withAlt64 with
      | .ok p =>
        -- the processors with a public name that runs it
        let runs (l : List (Registry.Rung φ.F)) := (φ.progsOf l).any fun r =>
          φ.F.progs.name r.impl.fn == p.name
        let archOf (l lm : List (Registry.Rung φ.F)) : Arch := match runs l, runs lm with
          | true, false => .other
          | false, true => .m4
          | _, _ => .any
        let a := archOf φ.ladder φ.ladderM4
        let na := archOf φ.ladderNoFma φ.ladderNoFmaM4
        progs := progs.push <| match p.when with
          | .any => { p with arch := a, narch := na }
          | .fma => { p with arch := a, narch := a }
          | .nofma => { p with arch := na, narch := na }
      | .error e => fail e
  -- every directed-mode entry pairs a family with its own interval version, and reaches a program
  for d in dirRefs do
    if d.inName != d.func then
      fail s!"Registry.{d.reg}: {d.func} with the interval version of {d.inName}"
    if (dirRefs.filter (·.func == d.func)).length > 1 then
      fail s!"Registry.{d.reg}: {d.func} twice"
    if !progs.any (·.dir.map (·.1) == some s!"mathri_{d.func}_in") then
      fail s!"Registry.{d.reg}: {d.func} reaches no correctly rounded program"
  -- every entry of `altDirs64`, `tryDirs` and `tryDirSplit` reaches a program
  for a in altDirRefs "" do
    if !progs.any (fun q => q.altDir64.isSome && q.dir.map (·.1) == some s!"mathri_{a.name}_in") then
      fail s!"Registry.altDirs64, tryDirs, tryDirSplit: {a.name} reaches no program"
  for a in altDirNfRefs "" do
    if !progs.any (fun q => q.nfAltDir64.isSome &&
        (q.dir.map (·.1) == some s!"mathri_{a.name}_in" || q.name == s!"mathri_{a.name}_cr")) then
      fail s!"Registry.altDirs64NoFma, tryDirsNoFma: {a.name} reaches no program"
  -- every entry of `crModes32Spmd` reaches the SPMD versions of a program
  for (n, _, _) in crSpmdRefs do
    if !progs.any (fun q => q.vcrMode.isSome && q.name == n) then
      fail s!"Registry.crModes32Spmd: {n} reaches no program"
  -- every entry of `crModes32SpmdNoFma` reaches the FMA-free SPMD versions of a program
  for (n, _, _) in crNfSpmdRefs do
    if !progs.any (fun q => q.nvcrMode.isSome && q.name == n) then
      fail s!"Registry.crModes32SpmdNoFma: {n} reaches no program"
  -- every entry of `crModes32NoFma` reaches the FMA-free variant of a program
  for (n, _, _) in crNfRefs do
    if !progs.any (fun q => q.nfCrMode.isSome && q.name == n) then
      fail s!"Registry.crModes32NoFma: {n} reaches no program"
  -- every entry of `crModes32` reaches a program
  for (n, _, _) in crRefs do
    if !progs.any (fun q => q.crMode.isSome && q.name == n) then
      fail s!"Registry.crModes32: {n} reaches no program"
  -- every entry of `anyModes32` and `anyModes32Of2` reaches a program
  for a in anyRefs do
    if !progs.any (fun q => q.anyMode.isSome && q.name == a.name) then
      fail s!"Registry.anyModes32: {a.name} reaches no program"
  for a in anyNfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAnyMode.isSome || (q.when == .nofma && q.anyMode.isSome))) then
      fail s!"Registry.anyModes32NoFma: {a.name} reaches no program"
  for a in anySpmdRefs do
    if !progs.any (fun q => q.when != .nofma && q.vAnyMode.isSome && q.name == a.name) then
      fail s!"Registry.anyModes32Spmd: {a.name} reaches no program"
  for a in anyNfSpmdRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nvAnyMode.isSome || (q.when == .nofma && q.vAnyMode.isSome))) then
      fail s!"Registry.anyModes32SpmdNoFma: {a.name} reaches no program"
  -- every entry of `altModes32` reaches a program; its fallback is printed hidden, guard-free on
  -- every width the caller calls it: SPMD versions that run a program of their own need its proof
  -- in every mode (`crModes32Spmd`, `anyModes32Spmd` or their no-FMA forms), which also takes their guard away
  for a in altRefs do
    if !progs.any (fun q => q.alt.isSome && q.when != .nofma && q.name == a.name &&
        (q.theorem_ == a.implThm || q.vtheorem == some a.implThm)) then
      fail s!"Registry.altModes32: {a.name} reaches no program"
  for a in altNfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAlt.isSome || (q.when == .nofma && q.alt.isSome))) then
      fail s!"Registry.altModes32NoFma: {a.name} reaches no program"
  -- every entry of `altModes64`, `altSplit`, `tryModes`, `altModes64NoFma` and `tryModesNoFma` reaches a program
  for a in alt64Refs do
    if !progs.any (fun q => q.alt64.isSome && q.when != .nofma && q.name == a.name) then
      fail s!"Registry.altModes64, tryModes: {a.name} reaches no program"
  for a in alt64NfRefs do
    if !progs.any (fun q => q.name == a.name &&
        (q.nfAlt64.isSome || (q.when == .nofma && q.alt64.isSome))) then
      fail s!"Registry.altModes64NoFma, tryModesNoFma: {a.name} reaches no program"
  let mut progs' : Array Prog := #[]
  for q in progs do
    let is (o : Option (String × String)) := o.map (·.1) == some q.name
    -- the programs that fall back on `q` with hardware FMA, and without
    let fmaCallers := progs.filter fun r => r.when != .nofma && is r.alt
    let nfCallers := progs.filter fun r => (r.when == .nofma && is r.alt) || is r.nfAlt ||
      (r.when == .any && r.nf.isNone && is r.alt)
    if fmaCallers.isEmpty && nfCallers.isEmpty then progs' := progs'.push q; continue
    if !fmaCallers.isEmpty && (q.when == .nofma || (q.anyMode.isNone && q.crMode.isNone) ||
        (q.vtheorem.isSome && q.vcrMode.isNone && q.vAnyMode.isNone)) then
      fail s!"{q.name}: a fallback, but not guard-free on every width"
    -- without FMA the fallback is the FMA-free program under its name, which must exist there and
    -- be guard-free on every width (and so has no FMA)
    if !nfCallers.isEmpty then
      let ok := q.when != .fma && match q.nf with
        | some _ => (q.nfAnyMode.isSome || q.nfCrMode.isSome) &&
          (q.nvtheorem.isNone || q.nvcrMode.isSome || q.nvAnyMode.isSome)
        | none => (q.anyMode.isSome || q.crMode.isSome) &&
          (q.vtheorem.isNone || q.vcrMode.isSome || q.vAnyMode.isSome)
      if !ok then
        fail s!"{q.name}: a fallback without FMA, but not an FMA-free program guard-free on \
          every width"
    let hideCode := !fmaCallers.isEmpty || (!nfCallers.isEmpty && q.nf.isNone)
    let hideNf := !nfCallers.isEmpty || q.nfAnyMode.isSome
    let nf := if !hideNf then q.nf else q.nf.map fun (c, v, t) =>
      (altTargetCode q.name c, fun L => altTargetCode q.name (v L), t)
    progs' := progs'.push <| if hideCode then
        { q with code := altTargetCode q.name q.code,
                 vcode := fun L => altTargetCode q.name (q.vcode L), nf }
      else { q with nf }
  progs := progs'
  progs := progs ++ Lib.extra.toArray
  -- the interval versions
  let mut ins : Array (Prog × String) := #[]
  for φ in reg.inFams do
    match progOfIn φ.F φ.impl >>= withAltIn >>= withTryIn >>= withAltInFma >>= withAnyIn >>= withAltInOn with
    | .ok p => progs := progs.push p; ins := ins.push (p, φ.F.doc)
    | .error e => fail e
  for v in reg.inSpmd do
    if !progs.any (fun q => q.ival && q.vtheorem.isSome && q.name == v.F.progs.name v.impl.fn) then
      fail s!"Registry.inSpmd: {v.F.progs.name v.impl.fn} reaches no program"
  -- every entry of `anyModesIn` reaches an interval version
  for a in inAnyRefs do
    if !progs.any (fun q => q.ival && q.anyMode.isSome && q.name == a.name) then
      fail s!"Registry.anyModesIn: {a.name} reaches no program"
  for a in reg.altInsNoFma do
    if !progs.any (fun q => q.nfAltIn.isSome && q.name == a.F.progs.name a.fn) then
      fail s!"Registry.altInsNoFma: {a.F.progs.name a.fn} reaches no program"
  let nfAlts := (alt64NfRefs.map (·.name)) ++ altInRefs.map (fun a => a.k.name a.fn) ++
    progs.toList.filterMap fun p => if p.nfAltDir64.isSome then some p.name else none
  for n in reg.altInsFma.map (s!"mathri_{·.1}") ++ reg.altDirsFma.map (s!"mathri_{·.1}_cr") ++
      reg.altInsOn.map (fun (a, _) => a.F.progs.name a.fn) ++
      reg.altIns.map (fun (a, _) => a.F.progs.name a.fn) ++ alt64OnRefs.map (·.1.name) do
    if !progs.any (fun q => q.onAlt.isSome && q.name == n) then
      fail s!"Registry.altInsFma, altInsOn, altIns, altDirsFma, altModes64On, tryModesOn: {n} reaches no program"
  for (n, _) in reg.switchLanesNoFma do
    if !nfAlts.contains s!"mathri_{n}" then fail s!"Registry.switchLanesNoFma: {n} is no program of another mode's"
  for a in reg.tryIns do
    if !progs.any (fun q => q.altIn.isSome && q.name == a.F.progs.name a.fn) then
      fail s!"Registry.tryIns: {a.F.progs.name a.fn} reaches no program"
  for a in reg.tryInsNoFma do
    if !progs.any (fun q => q.nfAltIn.isSome && q.name == a.F.progs.name a.fn) then
      fail s!"Registry.tryInsNoFma: {a.F.progs.name a.fn} reaches no program"
  for (a, _) in reg.tryInsFma do
    if !progs.any (fun q => q.onAltF.isSome && q.name == a.F.progs.name a.fn) then
      fail s!"Registry.tryInsFma: {a.F.progs.name a.fn} reaches no program"
  for a in reg.tryInsNoFmaF do
    if !progs.any (fun q => q.nfAltIn.isSome && q.name == a.F.progs.name a.fn) then
      fail s!"Registry.tryInsNoFmaF: {a.F.progs.name a.fn} reaches no program"
  let names := progs.map (·.name)
  for n in names do
    if (names.filter (· == n)).size > 1 then fail s!"{n}: two programs of that name"
  -- the functions and the tables that they call
  for e in Check.clashes tabNames (progs.toList.map fun p => (p.name, p.bodies)) do fail e
  -- the public names
  let mut decls_ := ""
  let mut exports := ""
  let mut exportRow := ""
  let mut thunks : Array (String × When × Arch × String) := #[]
  for d0 in disps do
    let named f := { d0 with func := f, doc := s!"the C23 name of {d0.func}, the same programs. {d0.doc}" }
    for d in d0 :: (aliases d0.func).map named do
      let (defs, decls, lines, rows) := emitDisp d (thmOf progs) fun n => (progs.find? (·.name == n)).any (·.fails)
      thunks := thunks ++ defs
      decls_ := decls_ ++ decls ++ "\n"
      exports := exports ++ lines
      exportRow := exportRow ++ rows
  for (p0, doc) in ins do
    for p in p0 :: (aliases p0.func).map fun f => { p0 with func := f } do
      let (defs, decls, lines, rows) := emitIn p doc <|
        ins.toList.filterMap fun (q, _) => if q.func == p0.func then q.sincos else none
      thunks := thunks ++ defs
      decls_ := decls_ ++ decls ++ "\n"
      exports := exports ++ lines
      exportRow := exportRow ++ rows
  -- the public names kept
  let abi := abiFile
  let mut newNames := false
  if !Lib.abi then pure ()
  else if ← abi.pathExists then
    -- a checkout may have CRLF line ends
    let old := (← IO.FS.readFile abi).replace "\r\n" "\n"
    let breaks := abiBreaks old exports
    if !breaks.isEmpty then
      fail s!"{abi}: public names broken:\n{"\n".intercalate breaks}"
    newNames := old != exports
  else newNames := true
  if (← bad.get) > 0 then IO.eprintln s!"{← bad.get} errors"; return none
  return some { progs, disps, thunks, decls := decls_, exports, exportRow, newNames }

/-- Print the library into `base` (the directory `Lib.name` of `base` for one beside the library). -/
def emit (base : System.FilePath) : IO UInt32 := do
  let dir := match Lib.name with | none => base | some s => base / s
  let hdrFile := match Lib.name with | none => "mathri.h" | some s => s!"mathri_{s}.h"
  -- from a file of `dir` to `base`
  let toBase := if Lib.name.isNone then "" else "../"
  let sfx := match Lib.name with | none => "" | some s => s!"_{s}"
  let guard := s!"MATHRI{sfx.toUpper}"
  let some { progs, disps, thunks, decls, exports, exportRow, newNames } ← check | return 1
  -- the C of every program: its text and what it names
  let mut funs : Funs := #[]
  let mut texts : Array (String × Array String) := #[]
  let mut manifest := ""
  let mut manifest64 := ""
  let mut manifest2 := ""
  let mut manifest3 := ""
  let mut manifestN := ""
  let mut implDecl := ""
  let mut implRow := ""
  -- the programs with an error: all are reported before giving up
  let mut bad := 0
  let mut said ← IO.monoMsNow
  for p in progs do
    let t0 ← IO.monoMsNow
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
        | .m4 => s!"\n   {w} public names run it only on the Apple M4 (MATHRI_M4)."
        | .other => s!"\n   {w} public names run it only on processors other than the Apple M4 (!MATHRI_M4)."
        | .any => ""
       if p.arch == p.narch then one p.arch "Its"
       else one p.arch "With hardware FMA, its" ++ one p.narch "Without hardware FMA, its") ++
      (match p.dir with
       | some (g, t) => s!"\n   In the directed rounding modes: the end of {g} the mode selects, Lean: {t}"
       | none => "") ++
      (match p.altDir64 with
       | some (g, t) => s!"\n   Before it, with hardware FMA: {g} in the caller's mode, on the inputs it covers, unless it returns NaN, Lean: {t}"
       | none => "") ++
      (match p.nfAltDir64 with
       | some (g, t) => s!"\n   Before it, without hardware FMA: {g} in the caller's mode, on the inputs it covers, unless it returns NaN, Lean: {t}"
       | none => "") ++
      (match p.altIn with
       | some (g, t) => s!"\n   With hardware FMA, in the directed rounding modes: {g} in the caller's mode, unless it returns NaN, Lean: {t}"
       | none => "") ++
      (match p.nfAltIn with
       | some (g, t) => s!"\n   Without hardware FMA, in the directed rounding modes: {g}, without a change of mode, Lean: {t}"
       | none => "") ++
      (match p.onAltF with
       | some (g, t, r) => s!"\n   With hardware FMA, in the directed rounding modes: {g} without a change of mode ({", ".intercalate (r.m4.map fun n => if n == 1 then "scalar" else s!"_x{n}")}), unless it returns NaN, Lean: {t}"
       | none => "") ++
      (match p.onAlt with
       | some (g, t, r) =>
         let lanes (l : List Nat) := ", ".intercalate (l.map fun n => if n == 1 then "scalar" else s!"_x{n}")
         let what := if r.m4 == r.other then lanes r.m4 else
           "; ".intercalate ((if r.m4.isEmpty then [] else [s!"on the Apple M4: {lanes r.m4}"]) ++
             if r.other.isEmpty then [] else [s!"on other processors: {lanes r.other}"])
         s!"\n   With hardware FMA, in the directed rounding modes: {g} without a change of mode where it is faster ({what}), Lean: {t}"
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
       | some (g, t) => s!"\n   {if p.anyMode.isSome && p.vtheorem.isSome then "The SPMD versions" else "In every rounding mode, without the rounding-mode guard"}{if p.nf.isSome && p.nfAlt.isNone then " (with hardware FMA; the FMA-free program keeps it)" else if p.nf.isSome then " (with hardware FMA)" else ""}: {g} outside round-to-nearest, Lean: {t}"
       | none => "") ++
      (match p.nfAlt with
       | some (g, t) => s!"\n   Without hardware FMA, {if p.nfAnyMode.isSome && p.nvtheorem.isSome then "the SPMD versions" else "in every rounding mode, without the rounding-mode guard"}: {g} outside round-to-nearest, Lean: {t}"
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
        let vt := vt ++ (match p.vAnyMode with
          | some t => s!"\n   In every rounding mode without the rounding-mode guard, Lean: {t}"
          | none => "") ++ (match p.nvAnyMode with
          | some t => s!"\n   Without hardware FMA, in every rounding mode without the rounding-mode guard, Lean: {t}"
          | none => "")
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
    -- more than a second for one program is a fault of the printer: name it; and the progress every minute
    let t1 ← IO.monoMsNow
    if t1 - t0 > 1000 then IO.eprintln s!"{p.name}: printed in {t1 - t0} ms"
    if t1 - said > 60000 then
      IO.eprintln s!"{texts.size} of {progs.size} programs printed"
      said := t1
    implDecl := implDecl ++ implDecls p
    implRow := implRow ++ implRows p
    let req := match p.when with | .fma => "fma" | .nofma => "nofma" | .any => "any"
    let pstr := if p.sincos.isSome then "sincos" else if p.ival then "in" else match p.acc with | .cr => "cr" | .p n => toString n
    if p.sig == .int || p.sig == .intl then manifestN := manifestN ++ s!"{p.name} {bitsOf p.is64} {pstr} {req}\n"
    else if p.sig == .three then manifest3 := manifest3 ++ s!"{p.name} {bitsOf p.is64} {pstr} {req}\n"
    else if p.sig == .two then manifest2 := manifest2 ++ s!"{p.name} {bitsOf p.is64} {pstr} {req}\n"
    else if p.is64 then manifest64 := manifest64 ++ s!"{p.name} {pstr} {req}\n"
    else
      let M := match p.M with | some M => ratStr M | none => "full"
      manifest := manifest ++ s!"{p.name} {M} {pstr} {req}\n"
  if bad > 0 then IO.eprintln s!"{bad} errors"; return 1
  let noCR := disps.any (·.noCR.isSome)
  -- the signatures of the special functions alone: their macros are always in that library, whichever
  -- families are printed, so that `tools/merge_emit.py` need not join them
  let more := [Sig.three, .intl].filter fun s => Lib.name == some "special" || disps.any (·.sig == s)
  let hdr := genLine ++ Lib.doc ++ s!"#ifndef {guard}_H\n#define {guard}_H\n\n" ++
    (if Lib.name.isNone then fmaMacro ++ m4Macro ++ implsMacro ++ Vec.headerTypes ++ Vec.inTypes
     else "#include \"mathri.h\"\n") ++
    (if Lib.name == some "special" || progs.any (·.sincos.isSome) then "\n" ++ Vec.sincosTypes else "") ++
    "\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n" ++ declMacros noCR more ++ "\n" ++ decls ++
    "#if MATHRI_IMPLS\n/* The programs, under their own names. */\n" ++ implDecl ++ "\n" ++
    (if Lib.name.isNone then implsTypes else "") ++
    s!"extern const mathri_impl mathri{sfx}_impls[];\nextern const unsigned mathri{sfx}_nimpls;\n" ++
    s!"extern const mathri_export mathri{sfx}_exports[];\nextern const unsigned mathri{sfx}_nexports;\n#endif\n\n" ++
    -- the macros that wrote the declarations are not the header's interface
    String.join ((declMacroNames noCR more).map (s!"#undef {·}\n")) ++
    "\n#ifdef __cplusplus\n}\n#endif\n\n#endif\n"
  if Lib.name.isSome then IO.FS.createDirAll dir
  -- a part of a library always has its own, for `tools/merge_emit.py`
  if newNames || !Lib.abi then
    IO.FS.writeFile (dir / "exports.txt") exports
  if newNames then
    IO.println s!"{abiFile}: new public names; record them with: cp {dir / "exports.txt"} {abiFile}"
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
  let theirs ← if Lib.name.isNone then pure {} else
    match ← theirsIn base funs with
    | .ok g => pure g
    | .error e => IO.eprintln e; return 1
  let pl := place funs theirs (progs.zip texts |>.map fun (p, _, r) => (p.name, r))
  -- `prelude.h`, `tables.h` and `shared/fail.c` are written by hand: no generated file may take
  -- their place
  for f in funs do
    if pl.get? f.name == some (.own f.name) && ownPath f == "shared/fail.c" then
      IO.eprintln s!"{f.name}: its file would be the hand-written {ownPath f}"; return 1
  let split := disps.any fun d => (d.rows ++ d.rowsM4).any fun (_, t, u) => t.1 != t.2 || u.any fun u => u.1 != u.2
  let internal := genLine ++ s!"#ifndef {guard}_INTERNAL_H\n#define {guard}_INTERNAL_H\n\n" ++
    (if Lib.name.isNone then
      "#include \"mathri.h\"\n#include \"tables.h\"\n#include \"prelude.h\"\n" ++ Vec.prelude
     else s!"#include \"../internal.h\"\n#include \"../{hdrFile}\"\n") ++
    "\n/* The tables, and the functions several files call (tables.h). */\n" ++ String.join (funs.toList.filterMap fun f =>
      if pl.get? f.name == some (.own f.name) && f.hint != some .hot && !theirs.contains f.name then some f.decl
      else none) ++
    -- `../internal.h` has the macros already, but those of the special functions' own signatures
    (if Lib.name.isSome then
      if Lib.name == some "special" then
        "\n/* The public names of three arguments, and those with an integer first. */\n" ++
        thunkMacros true more false
      else ""
     else
      "\n/* The public names: each calls the program its promise picks (one jump). */\n" ++
      thunkMacros split more) ++
    "\n#endif\n"
  for sub in ["impl", "shared", "inline", "table"] do
    clearDir (dir / sub)
    IO.FS.createDirAll (dir / sub)
  IO.FS.writeFile (dir / "internal.h") internal
  IO.FS.writeFile (base / hdrFile) hdr
  for (p, text, refs) in progs.zip texts do
    let mine := thunks.filter (·.1 == p.name)
    let th := if mine.isEmpty then "" else
      "\n/* The public names that run it. */\n" ++
      String.join ([When.any, .fma, .nofma].map fun w => guardWhen w <|
        String.join ([Arch.any, .m4, .other].map fun a => guardArch a <|
          String.join (mine.toList.filterMap fun (_, w', a', l) =>
            if w' == w && a' == a then some l else none)))
    let body := unitHead funs theirs pl (.prog p.name) refs "../" ++ "\n" ++ text ++ th
    -- a work version is compiled only with `MATHRI_IMPLS`, but not one that another program runs
    -- outside round-to-nearest (`MATHRI_RM_ALT`): that one every build needs
    let fallback := (altRefs ++ altNfRefs).any (·.alt.name == p.name)
    -- where a public name runs it: a condition of the preprocessor (none: everywhere)
    let cond (w : Bool) (a : Arch) : String := if w then "0" else match a with
      | .any => "1" | .m4 => "MATHRI_M4" | .other => "!MATHRI_M4"
    let (c, nc) := (cond p.work p.arch, cond p.nwork p.narch)
    let (wo, wc) := if fallback || (c == "1" && nc == "1") then ("", "")
      else if c == "0" && nc == "0" then ("#if MATHRI_IMPLS\n", "#endif\n")
      else
        let e := if c == nc then c else s!"(MATHRI_FMA ? {c} : {nc})"
        -- the macros: internal.h is not read yet here
        (s!"#include \"../{toBase}mathri.h\"\n#if {e} || MATHRI_IMPLS\n", "#endif\n")
    IO.FS.writeFile (dir / s!"impl/{(p.name.drop 7).toString}.c") (genLine ++ wo ++ body ++ wc)
  for f in funs do
    if pl.get? f.name == some (.own f.name) && !theirs.contains f.name then
      let head := unitHead funs theirs pl (.own f.name) f.refs "../"
      let text := match f.hint with
        | none => genLine ++ s!"#include \"../{toBase}tables.h\"\n\n" ++ f.hidden
        | some .hot =>
          let g := s!"MATHRI_INLINE_{f.name.toUpper}_H"
          genLine ++ s!"#ifndef {g}\n#define {g}\n" ++ head ++ "\n" ++ fmaIf f.fma f.text ++ "\n#endif\n"
        | some _ => genLine ++ head ++ "\n" ++ fmaIf f.fma f.hidden
      IO.FS.writeFile (dir / ownPath f) text
  -- the enumeration
  IO.FS.writeFile (dir / "impls.c") (genLine ++ "#include \"internal.h\"\n\n#if MATHRI_IMPLS\n" ++
    s!"const mathri_impl mathri{sfx}_impls[] = \{\n" ++ implRow ++
    s!"};\nconst unsigned mathri{sfx}_nimpls = sizeof mathri{sfx}_impls / sizeof mathri{sfx}_impls[0];\n" ++
    s!"const mathri_export mathri{sfx}_exports[] = \{\n" ++ exportRow ++
    s!"};\nconst unsigned mathri{sfx}_nexports = sizeof mathri{sfx}_exports / sizeof mathri{sfx}_exports[0];\n#endif\n")
  IO.FS.writeFile (dir / "manifest.txt") manifest
  IO.FS.writeFile (dir / "manifest64.txt") manifest64
  IO.FS.writeFile (dir / "manifest2.txt") manifest2
  IO.FS.writeFile (dir / "manifestn.txt") manifestN
  if !manifest3.isEmpty then IO.FS.writeFile (dir / "manifest3.txt") manifest3
  IO.println s!"wrote {progs.size} program(s) and {exports.splitOn "\n" |>.length |> (· - 1)} public name(s) to {dir}"
  return 0

/-- The command line of a printer called `prog`: print into `DIR`, or `--check` alone. -/
def run (prog : String) : List String → IO UInt32
  | ["--check"] => do return if (← check).isSome then 0 else 1
  | [dir] => if dir.startsWith "-" then usage else emit dir
  | _ => usage
where usage : IO UInt32 := do IO.eprintln s!"usage: {prog} DIR\n       {prog} --check"; return 2

end Mathri.Emit.Library
