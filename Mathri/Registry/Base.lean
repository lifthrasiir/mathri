/-
What a registration of certified programs is made of: the rungs of a family's ladders, the family
(`Fam`), its interval version (`InFam`), and what one module registers (`Entries`).
`Mathri.Registry` lists the certified functions; a family registered in a module of its own
(`Mathri.Registry.Special.<Func>`) defines an `Entries` there, listed in `Mathri.Registry.Special`.
-/
module

public import Mathri.Promise.AnyModeIn
public import Mathri.Promise.CRModeIn
public import Mathri.Promise.AltIn
public import Mathri.Promise.Window64
public import Mathri.Promise.Alt2
public import Mathri.Promise.CR64
public import Mathri.Promise.Dir64F
public import Mathri.Promise.AltDir64
public import Mathri.Promise.TrySplit
public import Mathri.Promise.TryDirSplit
public import Mathri.Promise.TryNaN
public import Mathri.Promise.AltSplit
public import Mathri.Promise.TryIn
public import Mathri.Promise.TryInF

@[expose] public section

namespace Mathri.Registry

open Mathri

/-- A rung of a ladder (`Fam`): a program of the family, and the program its SPMD versions run. -/
structure Rung {Fn : Type} (F : Family Fn) where
  impl : Impl F
  /-- The program the SPMD versions run, if not `impl`: one with the same name and promise, proved
  on its own, whose shape suits lanes that disagree (e.g. one core instead of a branch with a core
  in each arm, which SPMD code runs twice). -/
  spmd : Option (Impl F) := none
  /-- The program the SPMD versions of the rung's public names run, when another than `impl`
  (`rungAt`): a program of its own, printed once like any other, whose own SPMD versions run
  `vspmd` (as `spmd` for `impl`). -/
  vimpl : Option (Impl F) := none
  vspmd : Option (Impl F) := none
  /-- The rung's accuracy, when weaker than its programs' (`rungAt`): the public names it serves are
  those whose promise it implies. Each program keeps the accuracy it is proved for. -/
  acc : Option Acc := none

/-- The accuracy of a rung: its own, else its program's. -/
def Rung.accuracy {Fn : Type} {F : Family Fn} (r : Rung F) : Acc := r.acc.getD r.impl.acc

/-- The programs of a rung, each as a rung of its own: the scalar one and, if another, the SPMD
one. -/
def Rung.progs {Fn : Type} {F : Family Fn} (r : Rung F) : List (Rung F) :=
  { impl := r.impl, spmd := r.spmd } :: (r.vimpl.map fun v => { impl := v, spmd := r.vspmd }).toList

/-- A rung at accuracy `a` whose public names run `scalar` in their scalar code and `spmd` in their
SPMD versions: two programs, each proved at an accuracy that implies `a` (by `Family.weaken`), each
printed once however many rungs run it. E.g. the FMA-free `tanf` at `p0`: `tanf_cr` in scalar code,
an FMA-free `p0` program in the SPMD versions. -/
def rungAt {Fn : Type} {F : Family Fn} (a : Acc) (scalar spmd : Rung F) : Rung F :=
  { scalar with vimpl := some spmd.impl, vspmd := spmd.spmd, acc := some a }

/-- What the accuracies `_pN` of a family count, and the letter after the `N` of its public names. -/
inductive AccUnit where
  /-- `_pN`: ulps. -/
  | ulp
  /-- `_pNk`: ulps, times 1 more than the condition number of the function (`F32.CondClose`, `F64.CondClose`). -/
  | cond
  /-- `_pNa`: ulps, or units of the function's amplitude where these are larger (`F32.AmpClose`, `F64.AmpClose`). -/
  | amp
  deriving DecidableEq

def AccUnit.suffix : AccUnit → String
  | .ulp => ""
  | .cond => "k"
  | .amp => "a"

/-- A family and its programs. Its public names run `ladder` on targets with hardware FMA and
`ladderNoFma` on targets without, preferred first (`Mathri.pick`): two lists of their own,
`if fma then [cr, p0, pN, …] else [cr', p0', pM, …]`, never one list of pairs, because a program and
the FMA-free program under the same name need not carry the same accuracies, nor exist at the same
steps. `work` and `workNoFma` are the other programs on every input, kept for tests and
measurements, with FMA and without: what no rung runs, being no faster than a more accurate
program, or what a program falls back on outside round-to-nearest. A name may be a rung's in one of
the FMA and FMA-free ladders and a work version's in the other.

- The two are chosen for x86-64, whose performance most processors resemble more than the M4's.
  `ladderM4` and `ladderNoFmaM4` are what the Apple M4 (`MATHRI_M4`) runs in their place, by default
  the same: the exceptions, for a program that pays only on one of the two. The M4 always has FMA;
  `ladderNoFmaM4` is for the tests and timings of the FMA-free programs there (`MATHRI_NO_FMA`).
- Every program of `ladderNoFma` and `workNoFma`, and its SPMD program, has no FMA.
- A program without FMA that runs on both kinds of targets is listed in both lists.
- The same name in both lists means the same promise (the name says the family and the accuracy):
  the C prints the program of the FMA list under `#if MATHRI_FMA` and the other under `#else`,
  or once when they are the same program. A program in only one of them is printed only for its
  targets.
- A program appears once in a ladder, under the accuracy it is proved for: not one body relabeled
  at several rungs. A `NoFma.for…` that gives the same program whatever rung it is given
  (`forAsinhCR`, `forSinhP0`, …) is taken once, at the accuracy that program is proved for.
- A rung may run separate programs in scalar code and in the SPMD versions (`rungAt`), at an
  accuracy each of them implies. Only a rung's accuracy may be weaker than its programs'.
- Every program of a ladder is the choice of some public name in that ladder. Every public name has
  a program in `ladder`; in `ladderNoFma`, either every name has one or none does (the family then
  exists only with FMA).

`MathriEmit` checks all of these. -/
structure Fam where
  {Fn : Type}
  F : Family Fn
  ladder : List (Rung F)
  ladderNoFma : List (Rung F)
  ladderM4 : List (Rung F) := ladder
  ladderNoFmaM4 : List (Rung F) := ladderNoFma
  work : List (Rung F) := []
  workNoFma : List (Rung F) := []
  /-- The least `N` of the public names `mathri_<func>_pN`, for a family without `cr` whose most
  accurate program is only proved within `2^minP` ulp; 0 for every other. -/
  minP : ℕ := 0
  /-- What its accuracies count (`AccUnit`). Not ulps alone only for a family without `cr` (`Family.noCR`). -/
  unit : AccUnit := .ulp

/-- The programs of the rungs `l` (`Rung.progs`), each once, by name, in order. -/
def Fam.progsOf (φ : Fam) (l : List (Rung φ.F)) : List (Rung φ.F) :=
  (l.flatMap Rung.progs).foldl (fun acc r =>
    if acc.any (φ.F.progs.name ·.impl.fn == φ.F.progs.name r.impl.fn) then acc else acc ++ [r]) []

/-- The programs on every input that a target with hardware FMA (`fma`) or without has: its ladder,
then its work versions. -/
def Fam.runs (φ : Fam) (fma : Bool) : List (Rung φ.F) :=
  φ.progsOf (if fma then φ.ladder ++ φ.ladderM4 ++ φ.work
    else φ.ladderNoFma ++ φ.ladderNoFmaM4 ++ φ.workNoFma)

/-- A rung from a certified program. -/
def prog {C Fn : Type} {F : Family Fn} (mk : C → Impl F) (c : C) : Rung F := { impl := mk c }

/-- A rung `c` whose SPMD versions run the program `v`. -/
def progV {C Fn : Type} {F : Family Fn} (mk : C → Impl F) (c v : C) : Rung F :=
  { impl := mk c, spmd := some (mk v) }

/-- A rung of an FMA-free ladder made by an automatic variant of `Mathri.Registry.NoFma` (`nf`)
from the program `c` with FMA, if it makes one. -/
def auto {C Fn : Type} {F : Family Fn} (mk : C → Impl F) (nf : C → Option C) (c : C) :
    Option (Rung F) :=
  (nf c).map (prog mk)

/-- An interval version and its program (`mathri_<func>_in`). -/
structure InFam where
  {Fn : Type}
  F : InFamily Fn
  impl : InImpl F

/-- The program that the SPMD versions of an interval version run, when not that of its `InFam`: one with the
same name, under the same axiom (e.g. without the table lookups of the scalar one, which each lane would make
for itself). In a build without FMA they run `InImpl.nf`, if there is one. -/
structure InSpmd where
  {Fn : Type}
  F : InFamily Fn
  impl : InNf F

/-- On which lanes (1: scalar code) a program with hardware FMA runs, outside round-to-nearest, the FMA-free
program of the caller's mode: on the Apple M4 (`MATHRI_M4`) and on the others. On the others it does what it
did without. Changing the mode costs the more the fewer lanes share it, and more on the M4 than on x86. -/
structure Reach where
  m4 : List Nat
  other : List Nat

/-- The same lanes on every target. -/
def Reach.both (l : List Nat) : Reach := ⟨l, l⟩

/-- What one module registers, or a whole library: its families, their interval versions, and the
lists of the directed modes and of the programs proved in every rounding mode. `Mathri.Registry`
says what each is, at its list of the same name. -/
structure Entries where
  fams : List Fam := []
  inFams : List InFam := []
  inSpmd : List InSpmd := []
  dirs32 : List Dir32 := []
  dirs32Of2 : List Dir32Of2 := []
  /-- As `dirs32Of2`, of three arguments. -/
  dirs32Of3 : List Dir32Of3 := []
  dirs32N : List Dir32N := []
  dirs64 : List Dir64 := []
  altDirs64 : List AltDir64 := []
  altDirs64NoFma : List AltDir64 := []
  dirs64Of2 : List Dir64Of2 := []
  dirs64Of2F : List Dir64Of2F := []
  dirs64N : List Dir64N := []
  crModes32 : List CRMode32 := []
  crModes32NoFma : List CRMode32 := []
  crModes32Spmd : List CRMode32 := []
  crModes32SpmdNoFma : List CRMode32 := []
  anyModesIn : List AnyModeIn := []
  /-- As `anyModesIn`, for the programs of two correctly rounded results, which must be here. -/
  crModesIn : List CRModeIn := []
  altInsNoFma : List AnyModeIn := []
  /-- As `tryInsNoFma`, for the programs with FMA. -/
  tryIns : List TryIn := []
  tryInsNoFma : List TryIn := []
  tryInsNoFmaF : List TryInF := []
  anyModes32 : List AnyMode32 := []
  anyModes32Spmd : List AnyMode32 := []
  anyModes32Of2 : List AnyMode32Of2 := []
  anyModes32NoFma : List AnyMode32 := []
  anyModes32SpmdNoFma : List AnyMode32 := []
  anyModes32Of2NoFma : List AnyMode32Of2 := []
  altModes32 : List AltMode32 := []
  altModes32NoFma : List AltMode32 := []
  altModes32Of2 : List AltMode32Of2 := []
  altModes32Of2NoFma : List AltMode32Of2 := []
  crModes64 : List CRMode64 := []
  crModes64NoFma : List CRMode64 := []
  altModes64 : List AltMode64 := []
  /-- Like `altModes64`, with an SPMD form of the program of the caller's mode. -/
  altSplit : List AltSplit := []
  /-- Directed kernels with a fast interval and a separate end program. -/
  windows64 : List Window64 := []
  altModes64NoFma : List AltMode64 := []
  tryModes : List TryMode := []
  tryModesNoFma : List TryMode := []
  /-- Like `tryModes`, with an independently verified SPMD fast path. -/
  trySplit : List TrySplit := []
  trySplitNoFma : List TrySplit := []
  tryDirs : List TryDir := []
  tryDirsNoFma : List TryDir := []
  /-- Like `tryDirs`, with an independently verified SPMD fast path. -/
  tryDirSplit : List TryDirSplit := []
  /-- The FMA-free programs whose SPMD versions, on this many lanes or more, change the rounding mode on
  the Apple M4 (`MATHRI_M4`) in place of running the program of the caller's mode: one change, shared by the lanes, costs less
  there than what that program costs more. By C name, without `mathri_`. -/
  switchLanesNoFma : List (String × Nat) := []
  /-- The interval versions with FMA, by C name without `mathri_`, that run their entry of `altInsNoFma`,
  `tryInsNoFma` or `tryInsNoFmaF` outside round-to-nearest, and where. -/
  altInsFma : List (String × Reach) := []
  /-- As `altInsNoFma` for the interval versions with FMA: programs with an FMA, and where they run outside
  round-to-nearest. Not together with an entry of `altInsFma`. -/
  altInsOn : List (AnyModeIn × Reach) := []
  /-- As `tryInsNoFma`, programs with an FMA, for the interval versions with FMA alone, and where: there instead of
  `altInsFma`'s. -/
  tryInsFma : List (TryIn × Reach) := []
  /-- The interval versions with FMA that run another program with FMA in the directed modes
  (`Mathri.AltIn`), and where; elsewhere they change the mode. -/
  altIns : List (AltIn × Reach) := []
  /-- The `_cr` with FMA, by family, that first try their entry of `altDirs64NoFma` or `tryDirsNoFma` in the
  directed modes, and where. -/
  altDirsFma : List (String × Reach) := []
  /-- As `altModes64`, but only where the `Reach` says; elsewhere the entry of `altModes64` runs, if any. -/
  altModes64On : List (AltMode64 × Reach) := []
  /-- The same as `tryModes`. -/
  tryModesOn : List (TryMode × Reach) := []
  /-- As `tryModes` and `tryModesNoFma`, for programs that can also return NaN as the result. -/
  tryModesN : List TryModeN := []
  tryModesNNoFma : List TryModeN := []
  /-- As `tryModesOn`. -/
  tryModesNOn : List (TryModeN × Reach) := []

/-- The registrations of several modules, in order. -/
def Entries.join (l : List Entries) : Entries where
  fams := l.flatMap (·.fams)
  inFams := l.flatMap (·.inFams)
  inSpmd := l.flatMap (·.inSpmd)
  dirs32 := l.flatMap (·.dirs32)
  dirs32Of2 := l.flatMap (·.dirs32Of2)
  dirs32Of3 := l.flatMap (·.dirs32Of3)
  dirs32N := l.flatMap (·.dirs32N)
  dirs64 := l.flatMap (·.dirs64)
  altDirs64 := l.flatMap (·.altDirs64)
  altDirs64NoFma := l.flatMap (·.altDirs64NoFma)
  dirs64Of2 := l.flatMap (·.dirs64Of2)
  dirs64Of2F := l.flatMap (·.dirs64Of2F)
  dirs64N := l.flatMap (·.dirs64N)
  crModes32 := l.flatMap (·.crModes32)
  crModes32NoFma := l.flatMap (·.crModes32NoFma)
  crModes32Spmd := l.flatMap (·.crModes32Spmd)
  crModes32SpmdNoFma := l.flatMap (·.crModes32SpmdNoFma)
  anyModesIn := l.flatMap (·.anyModesIn)
  crModesIn := l.flatMap (·.crModesIn)
  altInsNoFma := l.flatMap (·.altInsNoFma)
  tryIns := l.flatMap (·.tryIns)
  tryInsNoFma := l.flatMap (·.tryInsNoFma)
  tryInsNoFmaF := l.flatMap (·.tryInsNoFmaF)
  anyModes32 := l.flatMap (·.anyModes32)
  anyModes32Spmd := l.flatMap (·.anyModes32Spmd)
  anyModes32Of2 := l.flatMap (·.anyModes32Of2)
  anyModes32NoFma := l.flatMap (·.anyModes32NoFma)
  anyModes32SpmdNoFma := l.flatMap (·.anyModes32SpmdNoFma)
  anyModes32Of2NoFma := l.flatMap (·.anyModes32Of2NoFma)
  altModes32 := l.flatMap (·.altModes32)
  altModes32NoFma := l.flatMap (·.altModes32NoFma)
  altModes32Of2 := l.flatMap (·.altModes32Of2)
  altModes32Of2NoFma := l.flatMap (·.altModes32Of2NoFma)
  crModes64 := l.flatMap (·.crModes64)
  crModes64NoFma := l.flatMap (·.crModes64NoFma)
  altModes64 := l.flatMap (·.altModes64)
  altSplit := l.flatMap (·.altSplit)
  windows64 := l.flatMap (·.windows64)
  altModes64NoFma := l.flatMap (·.altModes64NoFma)
  tryModes := l.flatMap (·.tryModes)
  tryModesNoFma := l.flatMap (·.tryModesNoFma)
  trySplit := l.flatMap (·.trySplit)
  trySplitNoFma := l.flatMap (·.trySplitNoFma)
  tryDirs := l.flatMap (·.tryDirs)
  tryDirsNoFma := l.flatMap (·.tryDirsNoFma)
  tryDirSplit := l.flatMap (·.tryDirSplit)
  switchLanesNoFma := l.flatMap (·.switchLanesNoFma)
  altInsFma := l.flatMap (·.altInsFma)
  altInsOn := l.flatMap (·.altInsOn)
  tryInsFma := l.flatMap (·.tryInsFma)
  altIns := l.flatMap (·.altIns)
  altDirsFma := l.flatMap (·.altDirsFma)
  altModes64On := l.flatMap (·.altModes64On)
  tryModesOn := l.flatMap (·.tryModesOn)
  tryModesN := l.flatMap (·.tryModesN)
  tryModesNNoFma := l.flatMap (·.tryModesNNoFma)
  tryModesNOn := l.flatMap (·.tryModesNOn)

end Mathri.Registry
