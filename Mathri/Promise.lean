/-
The promises of a function family, ordered by strength, and the choice of the program behind each
public name.

Every family (`sinf`, `sin`, …) exports `mathri_<func>_cr` and `mathri_<func>_pN` for every `N` of
`grid`, whatever programs exist: each name runs the first program of the family's ladder whose
promise implies the name's (`pick`). The choice carries its proof (`Target`), from the program's own
theorem through `Family.weaken`, so `mathri-emit` can print a name only for a program that keeps its
promise.
-/
module

import Mathri.F32.EFT
public import Mathri.F64.EFT
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.IR.IntervalN
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri

open FloatLib.Floats Formats.BinaryInterchange

/-- The accuracy a function promises: correct rounding to nearest-even, or within `2^n` ulp. -/
inductive Acc where
  | cr
  | p (n : ℤ)
  deriving DecidableEq, Repr

namespace Acc

/-- `a.le b`: the promise `a` implies `b`. Correct rounding implies `2^n` ulp from `n = 0` on (a
value rounded to nearest is within one ulp: `F32.faithful`). -/
def le : Acc → Acc → Prop
  | .cr, .cr => True
  | .cr, .p n => 0 ≤ n
  | .p _, .cr => False
  | .p m, .p n => m ≤ n

instance (a b : Acc) : Decidable (a.le b) :=
  match a, b with
  | .cr, .cr => isTrue trivial
  | .cr, .p n => inferInstanceAs (Decidable (0 ≤ n))
  | .p _, .cr => isFalse id
  | .p m, .p n => inferInstanceAs (Decidable (m ≤ n))

/-- The C suffix: `cr` or `pN`. -/
def suffix : Acc → String
  | .cr => "cr"
  | .p n => s!"p{n}"

/-- `-1` for correct rounding, `n` for `2^n` ulp: the `acc` field of `mathri_impl`. -/
def code : Acc → ℤ
  | .cr => -1
  | .p n => n

/-- The accuracy as the π functions write it: `none` for correct rounding. -/
def opt : Acc → Option ℤ
  | .cr => none
  | .p n => some n

def ofOpt : Option ℤ → Acc
  | none => .cr
  | some n => .p n

theorem opt_ofOpt (p : Option ℤ) : (ofOpt p).opt = p := by cases p <;> rfl

end Acc

/-! ## From correct rounding to `2^n` ulp -/

/-- A binary32 value rounded to nearest is within `2^n` ulp for every `n ≥ 0`. -/
theorem F32.close_of_rn {y : Binary32} {v : ℝ}
    (h : F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v) {n : ℤ} (hn : 0 ≤ n) :
    F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ n * F32.ulp v := by
  refine ⟨h.1, ?_⟩
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  have hu : 0 ≤ F32.ulp v := hc ▸ (zpow_pos (by norm_num) c).le
  rw [h.2]
  calc |Model.roundAt F32.fmt v - v| ≤ F32.ulp v :=
        F32.faithful (by rw [sub_self, abs_zero]; linarith)
    _ = 1 * F32.ulp v := (one_mul _).symm
    _ ≤ 2 ^ n * F32.ulp v := mul_le_mul_of_nonneg_right (one_le_zpow₀ (by norm_num) hn) hu

/-- Within `2^m` binary32 ulp is within `2^n` ulp for `m ≤ n`. -/
theorem F32.close_mono {y : Binary32} {v : ℝ} {m n : ℤ}
    (h : F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ m * F32.ulp v) (hmn : m ≤ n) :
    F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ n * F32.ulp v := by
  refine ⟨h.1, h.2.trans ?_⟩
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  have hu : 0 ≤ F32.ulp v := hc ▸ (zpow_pos (by norm_num) c).le
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu

/-- A binary64 value rounded to nearest is within `2^n` ulp for every `n ≥ 0`. -/
theorem F64.close_of_rn {y : Binary64} {v : ℝ}
    (h : F64.Fin64 y ∧ F64.val y = Model.roundAt F64.fmt v) {n : ℤ} (hn : 0 ≤ n) :
    F64.Fin64 y ∧ |F64.val y - v| ≤ 2 ^ n * F64.ulp v := by
  refine ⟨h.1, ?_⟩
  obtain ⟨c, -, hc, -⟩ := F64.ulp_spec v
  have hu : 0 ≤ F64.ulp v := hc ▸ (zpow_pos (by norm_num) c).le
  rw [h.2]
  calc |Model.roundAt F64.fmt v - v| ≤ F64.ulp v :=
        F64.faithful (by rw [sub_self, abs_zero]; linarith)
    _ = 1 * F64.ulp v := (one_mul _).symm
    _ ≤ 2 ^ n * F64.ulp v := mul_le_mul_of_nonneg_right (one_le_zpow₀ (by norm_num) hn) hu

/-- Within `2^m` binary64 ulp is within `2^n` ulp for `m ≤ n`. -/
theorem F64.close_mono {y : Binary64} {v : ℝ} {m n : ℤ}
    (h : F64.Fin64 y ∧ |F64.val y - v| ≤ 2 ^ m * F64.ulp v) (hmn : m ≤ n) :
    F64.Fin64 y ∧ |F64.val y - v| ≤ 2 ^ n * F64.ulp v := by
  refine ⟨h.1, h.2.trans ?_⟩
  obtain ⟨c, -, hc, -⟩ := F64.ulp_spec v
  have hu : 0 ≤ F64.ulp v := hc ▸ (zpow_pos (by norm_num) c).le
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu

/-! ## Families and their programs -/

/-- The programs of a family: binary32 or binary64, of one argument, two, or one and an integer
(`f32n`, `f64n`: `pown`'s `int64_t`). -/
inductive Kind : Type → Type where
  | f32 : Kind IR.Fn1
  | f64 : Kind IR.Fn1D
  | f32x2 : Kind IR.Fn2
  | f64x2 : Kind IR.Fn2D
  | f32n : Kind IR.Fn2N
  | f64n : Kind IR.Fn2ND

namespace Kind

def name : {Fn : Type} → Kind Fn → Fn → String
  | _, .f32, f => f.name
  | _, .f64, f => f.name
  | _, .f32x2, f => f.name
  | _, .f64x2, f => f.name
  | _, .f32n, f => f.name
  | _, .f64n, f => f.name

def hasFma : {Fn : Type} → Kind Fn → Fn → Bool
  | _, .f32, f => f.body.hasFma
  | _, .f64, f => f.body.hasFma
  | _, .f32x2, f => f.body.hasFma
  | _, .f64x2, f => f.body.hasFma
  | _, .f32n, f => f.body.hasFma
  | _, .f64n, f => f.body.hasFma

def hasFail : {Fn : Type} → Kind Fn → Fn → Bool
  | _, .f32, f => f.body.hasFail
  | _, .f64, f => f.body.hasFail
  | _, .f32x2, f => f.body.hasFail
  | _, .f64x2, f => f.body.hasFail
  | _, .f32n, f => f.body.hasFail
  | _, .f64n, f => f.body.hasFail

/-- No run of the program fails (`IR.Exp.failsP`). -/
def NoFail : {Fn : Type} → Kind Fn → Fn → Prop
  | _, .f32, f => ∀ x, f.fails x = false
  | _, .f64, f => ∀ x, f.fails x = false
  | _, .f32x2, f => ∀ x y, f.fails x y = false
  | _, .f64x2, f => ∀ x y, f.fails x y = false
  | _, .f32n, f => ∀ x n, f.fails x n = false
  | _, .f64n, f => ∀ x n, f.fails x n = false

def is64 : {Fn : Type} → Kind Fn → Bool
  | _, .f32 | _, .f32x2 | _, .f32n => false
  | _, .f64 | _, .f64x2 | _, .f64n => true

/-- The number of arguments. -/
def arity : {Fn : Type} → Kind Fn → Nat
  | _, .f32 | _, .f64 => 1
  | _, .f32x2 | _, .f64x2 | _, .f32n | _, .f64n => 2

/-- Whether the second argument is an integer (`int64_t`). -/
def intArg : {Fn : Type} → Kind Fn → Bool
  | _, .f32n | _, .f64n => true
  | _, _ => false

def asFn1 : {Fn : Type} → Kind Fn → Fn → Option IR.Fn1
  | _, .f32, f => some f
  | _, _, _ => none

def asFn1D : {Fn : Type} → Kind Fn → Fn → Option IR.Fn1D
  | _, .f64, f => some f
  | _, _, _ => none

def asFn2 : {Fn : Type} → Kind Fn → Fn → Option IR.Fn2
  | _, .f32x2, f => some f
  | _, _, _ => none

def asFn2D : {Fn : Type} → Kind Fn → Fn → Option IR.Fn2D
  | _, .f64x2, f => some f
  | _, _, _ => none

def asFn2N : {Fn : Type} → Kind Fn → Fn → Option IR.Fn2N
  | _, .f32n, f => some f
  | _, _, _ => none

def asFn2ND : {Fn : Type} → Kind Fn → Fn → Option IR.Fn2ND
  | _, .f64n, f => some f
  | _, _, _ => none

end Kind

/-- A function family: its ISO C name, its programs, and its promise at each accuracy, weaker as the
accuracy is (`weaken`). -/
structure Family (Fn : Type) where
  /-- The ISO C name: `sinf`, `sin`. -/
  name : String
  progs : Kind Fn
  promise : Fn → Acc → Prop
  weaken : ∀ {f : Fn} {a b : Acc}, promise f a → a.le b → promise f b
  /-- The promise in words, for the C header: of `mathri_<name>_pN` and `mathri_<name>_cr`. -/
  doc : String
  /-- For a family whose promise says where a run may fail (binary64 `pown` for `|n| > 2^53`):
  those inputs, in words. The printer then accepts a program with a `fail` node without
  `Impl.noFail`. -/
  mayFail : Option String := none
  /-- For a family with no correctly rounded program (binary64 `rootn`, where no search of the
  hardest cases exists): why, in words. It then exports no `mathri_<name>_cr` (`Family.accs`). -/
  noCR : Option String := none

/-- A program of the family with its promise. -/
structure Impl {Fn : Type} (F : Family Fn) where
  fn : Fn
  acc : Acc
  /-- The name of the Lean theorem, and of the axiom it rests on, for the C file. -/
  theorem_ : String
  axiom_ : Option String := none
  sound : F.promise fn acc
  /-- For a program with a `fail` node: that no run fails (on the same axiom as `sound`). The
  printer refuses a program with a `fail` node without it. -/
  noFail : Option (PLift (F.progs.NoFail fn)) := none

/-- A program of the family under a function name: one of its own (`impl`), and its FMA-free
variant, run under the same name on targets without FMA (`Mathri.Registry.NoFma`). -/
structure Member {Fn : Type} (F : Family Fn) where
  impl : Impl F
  nofma : Option (Impl F) := none
  /-- The program the SPMD versions run, if not `impl`: one with the same name and promise, proved
  on its own, whose shape suits lanes that disagree (e.g. one core instead of a branch with a core
  in each arm, which SPMD code runs twice). -/
  spmd : Option (Impl F) := none
  /-- The program the SPMD versions run without FMA, if not `nofma`: as `spmd` for `nofma`. -/
  nofmaSpmd : Option (Impl F) := none

/-- The program a member runs with hardware FMA (`fma`) or without: without, the member itself when
it has no FMA, else its variant, if any. -/
def Member.run {Fn : Type} {F : Family Fn} (m : Member F) (fma : Bool) : Option (Impl F) :=
  if fma || !F.progs.hasFma m.impl.fn then some m.impl else m.nofma

/-- A program that keeps the promise `a`. -/
structure Target {Fn : Type} (F : Family Fn) (a : Acc) where
  impl : Impl F
  sound : F.promise impl.fn a

/-- The first program of `ladder` whose promise implies `a`. -/
def pick {Fn : Type} (F : Family Fn) : List (Impl F) → (a : Acc) → Option (Target F a)
  | [], _ => none
  | i :: is, a => if h : i.acc.le a then some ⟨i, F.weaken i.sound h⟩ else pick F is a

/-! ## Interval versions

`mathri_<func>_in` returns an enclosure `[lo, hi]` of the result, with no value of the format
strictly between `lo` and `hi` (`Mathri.F32.Encl`): the faithful result together with the side the
exact result lies on, so that a caller need not change the rounding mode. It neither implies nor
follows from correct rounding, so it is a separate program, with a promise of its own. -/

/-- The interval programs. -/
inductive InKind : Type → Type where
  | f32 : InKind IR.Fn1I
  | f32x2 : InKind IR.Fn2I
  | f64x2 : InKind IR.Fn2DI
  | f64 : InKind IR.Fn1DI
  | f32n : InKind IR.Fn2NI
  | f64n : InKind IR.Fn2NDI

namespace InKind

def name : {Fn : Type} → InKind Fn → Fn → String
  | _, .f32, f => f.name
  | _, .f32x2, f => f.name
  | _, .f64x2, f => f.name
  | _, .f64, f => f.name
  | _, .f32n, f => f.name
  | _, .f64n, f => f.name

def hasFma : {Fn : Type} → InKind Fn → Fn → Bool
  | _, .f32, f => f.body.hasFma
  | _, .f32x2, f => f.body.hasFma
  | _, .f64x2, f => f.body.hasFma
  | _, .f64, f => f.body.hasFma
  | _, .f32n, f => f.body.hasFma
  | _, .f64n, f => f.body.hasFma

def hasFail : {Fn : Type} → InKind Fn → Fn → Bool
  | _, .f32, f => f.body.hasFail
  | _, .f32x2, f => f.body.hasFail
  | _, .f64x2, f => f.body.hasFail
  | _, .f64, f => f.body.hasFail
  | _, .f32n, f => f.body.hasFail
  | _, .f64n, f => f.body.hasFail

def is64 : {Fn : Type} → InKind Fn → Bool
  | _, .f32 | _, .f32x2 | _, .f32n => false
  | _, .f64x2 => true
  | _, .f64 | _, .f64n => true

def arity : {Fn : Type} → InKind Fn → Nat
  | _, .f32 => 1
  | _, .f32x2 | _, .f64x2 | _, .f32n | _, .f64n => 2
  | _, .f64 => 1

/-- Whether the second argument is an integer (`int64_t`). -/
def intArg : {Fn : Type} → InKind Fn → Bool
  | _, .f32n | _, .f64n => true
  | _, _ => false

end InKind

/-- The interval version of a family: its ISO C name and the promise of `mathri_<name>_in`. -/
structure InFamily (Fn : Type) where
  name : String
  progs : InKind Fn
  promise : Fn → Prop
  /-- The promise in words, for the C header. -/
  doc : String
  /-- For an interval version whose promise says where a run may fail (binary64 `pown_in` for
  `|n| > 2^53`): those inputs, in words. The printer then accepts a program with a `fail` node. -/
  mayFail : Option String := none

/-- An FMA-free program of an interval version, with its promise. -/
structure InNf {Fn : Type} (F : InFamily Fn) where
  fn : Fn
  theorem_ : String
  sound : F.promise fn

/-- The program of an interval version, with its promise, and its FMA-free variant if it uses
FMA. -/
structure InImpl {Fn : Type} (F : InFamily Fn) where
  fn : Fn
  theorem_ : String
  axiom_ : Option String := none
  sound : F.promise fn
  nf : Option (InNf F) := none

/-! ## The directed roundings

For a family listed in `Mathri.Registry.dirs32` (`Mathri.Registry.dirs32Of2` for two arguments)
or `Mathri.Registry.dirs64` (binary64; `Mathri.Registry.dirs64Of2` for two arguments),
`mathri_<func>_cr` is correctly rounded in every rounding mode. Round-to-nearest runs the program of
the name; the directed modes (down, up, toward zero) take
a cold path that runs, in round-to-nearest, the interval version of a family whose promise implies a
strict enclosure (`Mathri.F32.EnclX`, `Mathri.F64.EnclX`) of the same function, and returns the end
the mode selects (`Mathri.F32.sel_spec`, `Mathri.F64.sel_spec`). A zero result is exact, and the
interval version returns it as both ends.

The exception flags of the directed modes come from the ends too, with no run of the
round-to-nearest program: the ends are equal exactly when the result is a binary value (`exact_iff`),
so `lo ≠ hi` is the inexact flag, with overflow and underflow from the end selected; invalid is a
NaN from arguments none of which is a NaN, divide-by-zero equal infinite ends from finite arguments.
The C states the flags (`mathri_rm_dir_flags_float` in c/internal.h), and the tests check them; Lean
does not model them. -/

/-- The directed roundings of a binary32 family of one argument: an interval family whose promise
implies a strict enclosure of `F`, the function of the family `func`, on the finite inputs of its
domain `dom` (elsewhere both programs give the same special values, NaN or an infinity). -/
structure Dir32 where
  /-- The family whose `mathri_<func>_cr` takes the directed modes from the interval version. -/
  func : String
  /-- The function (erased: it is not computed, only stated). -/
  F : Erased (ℝ → ℝ)
  dom : ℝ → Prop
  inF : InFamily IR.Fn1I
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ x : Binary32, F32.Fin32 x → dom (F32.val x) →
    F32.EnclX (f.run x).1 (f.run x).2 (F.out (F32.val x))

namespace Dir32

/-- **The directed roundings**: on a finite input with a nonzero result, the end that the mode
selects is the result rounded in that mode (`Mathri.F32.IsRound`). -/
theorem isRound (d : Dir32) {m : F32.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary32} (hx : F32.Fin32 x) (hd : d.dom (F32.val x)) (h0 : d.F.out (F32.val x) ≠ 0) :
    F32.IsRound m (d.F.out (F32.val x)) (F32.sel m (d.impl.fn.run x).1 (d.impl.fn.run x).2) :=
  F32.sel_spec hm (d.strict _ d.impl.sound x hx hd) h0

/-- The same for the FMA-free variant of the interval version. -/
private theorem isRound_nf (d : Dir32) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : F32.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary32} (hx : F32.Fin32 x)
    (hd : d.dom (F32.val x)) (h0 : d.F.out (F32.val x) ≠ 0) :
    F32.IsRound m (d.F.out (F32.val x)) (F32.sel m (v.fn.run x).1 (v.fn.run x).2) :=
  F32.sel_spec hm (d.strict _ v.sound x hx hd) h0

/-- **The inexact flag**: on a finite input of the domain, the ends of a program that keeps the
interval promise (the interval version or its FMA-free variant) are equal exactly when the result is
a binary32 value (`Mathri.F32.enclX_eq_iff`). -/
theorem exact_iff (d : Dir32) {f : IR.Fn1I} (hf : d.inF.promise f) {x : Binary32} (hx : F32.Fin32 x)
    (hd : d.dom (F32.val x)) :
    (f.run x).1 = (f.run x).2 ↔
      ∃ z : Binary32, F32.Fin32 z ∧ F32.val z = d.F.out (F32.val x) :=
  F32.enclX_eq_iff (d.strict f hf x hx hd)

end Dir32

/-- The directed roundings of a binary32 family of two arguments, as `Dir32` for one: an interval
family whose promise implies a strict enclosure of `F` on the pairs of finite inputs of `dom`. -/
structure Dir32Of2 where
  func : String
  F : Erased (ℝ → ℝ → ℝ)
  dom : ℝ → ℝ → Prop
  inF : InFamily IR.Fn2I
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y →
    dom (F32.val x) (F32.val y) → F32.EnclX (f.run x y).1 (f.run x y).2 (F.out (F32.val x) (F32.val y))

namespace Dir32Of2

/-- **The directed roundings** of a function of two arguments (`Dir32.isRound`). -/
theorem isRound (d : Dir32Of2) {m : F32.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hd : d.dom (F32.val x) (F32.val y))
    (h0 : d.F.out (F32.val x) (F32.val y) ≠ 0) :
    F32.IsRound m (d.F.out (F32.val x) (F32.val y))
      (F32.sel m (d.impl.fn.run x y).1 (d.impl.fn.run x y).2) :=
  F32.sel_spec hm (d.strict _ d.impl.sound x y hx hy hd) h0

/-- The same for the FMA-free variant of the interval version. -/
private theorem isRound_nf (d : Dir32Of2) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : F32.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x y : Binary32} (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) (hd : d.dom (F32.val x) (F32.val y)) (h0 : d.F.out (F32.val x) (F32.val y) ≠ 0) :
    F32.IsRound m (d.F.out (F32.val x) (F32.val y)) (F32.sel m (v.fn.run x y).1 (v.fn.run x y).2) :=
  F32.sel_spec hm (d.strict _ v.sound x y hx hy hd) h0

/-- **The inexact flag**: on a finite input of the domain, the ends of a program that keeps the
interval promise (the interval version or its FMA-free variant) are equal exactly when the result is
a binary32 value (`Mathri.F32.enclX_eq_iff`). -/
theorem exact_iff (d : Dir32Of2) {f : IR.Fn2I} (hf : d.inF.promise f) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hd : d.dom (F32.val x) (F32.val y)) :
    (f.run x y).1 = (f.run x y).2 ↔
      ∃ z : Binary32, F32.Fin32 z ∧ F32.val z = d.F.out (F32.val x) (F32.val y) :=
  F32.enclX_eq_iff (d.strict f hf x y hx hy hd)

end Dir32Of2

/-- The directed roundings of a binary32 family of a float and an integer (`pownf`), as
`Dir32Of2`: an interval family whose promise implies a strict enclosure of `F x n` on the finite
`x` and the integers `n` of `dom`. -/
structure Dir32N where
  func : String
  F : Erased (ℝ → ℤ → ℝ)
  dom : ℝ → ℤ → Prop
  inF : InFamily IR.Fn2NI
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ (x : Binary32) (n : BitVec 64), F32.Fin32 x →
    dom (F32.val x) n.toInt → F32.EnclX (f.run x n).1 (f.run x n).2 (F.out (F32.val x) n.toInt)

namespace Dir32N

/-- **The directed roundings** of a function of a float and an integer (`Dir32.isRound`). -/
theorem isRound (d : Dir32N) {m : F32.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary32} {n : BitVec 64} (hx : F32.Fin32 x) (hd : d.dom (F32.val x) n.toInt)
    (h0 : d.F.out (F32.val x) n.toInt ≠ 0) :
    F32.IsRound m (d.F.out (F32.val x) n.toInt)
      (F32.sel m (d.impl.fn.run x n).1 (d.impl.fn.run x n).2) :=
  F32.sel_spec hm (d.strict _ d.impl.sound x n hx hd) h0

/-- **The inexact flag**: on a finite input of the domain, the ends of a program that keeps the
interval promise (the interval version or its FMA-free variant) are equal exactly when the result is
a binary32 value (`Mathri.F32.enclX_eq_iff`). -/
theorem exact_iff (d : Dir32N) {f : IR.Fn2NI} (hf : d.inF.promise f) {x : Binary32} {n : BitVec 64}
    (hx : F32.Fin32 x)
    (hd : d.dom (F32.val x) n.toInt) :
    (f.run x n).1 = (f.run x n).2 ↔
      ∃ z : Binary32, F32.Fin32 z ∧ F32.val z = d.F.out (F32.val x) n.toInt :=
  F32.enclX_eq_iff (d.strict f hf x n hx hd)

end Dir32N

/-- The directed roundings of a binary64 family of one argument, as `Dir32`. -/
structure Dir64 where
  /-- The family whose `mathri_<func>_cr` takes the directed modes from the interval version. -/
  func : String
  /-- The function (erased: it is not computed, only stated). -/
  F : Erased (ℝ → ℝ)
  dom : ℝ → Prop
  inF : InFamily IR.Fn1DI
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ x : Binary64, F64.Fin64 x → dom (F64.val x) →
    F64.EnclX (f.run x).1 (f.run x).2 (F.out (F64.val x))

namespace Dir64

/-- **The directed roundings**: on a finite input with a nonzero result, the end that the mode
selects is the result rounded in that mode (`Mathri.F64.IsRound`). -/
theorem isRound (d : Dir64) {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : F64.Fin64 x) (hd : d.dom (F64.val x)) (h0 : d.F.out (F64.val x) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x)) (F64.sel m (d.impl.fn.run x).1 (d.impl.fn.run x).2) :=
  F64.sel_spec hm (d.strict _ d.impl.sound x hx hd) h0

/-- The same for the FMA-free variant of the interval version. -/
private theorem isRound_nf (d : Dir64) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : IR.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : F64.Fin64 x)
    (hd : d.dom (F64.val x)) (h0 : d.F.out (F64.val x) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x)) (F64.sel m (v.fn.run x).1 (v.fn.run x).2) :=
  F64.sel_spec hm (d.strict _ v.sound x hx hd) h0

/-- **The inexact flag**: on a finite input of the domain, the ends of a program that keeps the
interval promise (the interval version or its FMA-free variant) are equal exactly when the result is
a binary64 value (`Mathri.F64.enclX_eq_iff`). -/
theorem exact_iff (d : Dir64) {f : IR.Fn1DI} (hf : d.inF.promise f) {x : Binary64}
    (hx : F64.Fin64 x)
    (hd : d.dom (F64.val x)) :
    (f.run x).1 = (f.run x).2 ↔
      ∃ z : Binary64, F64.Fin64 z ∧ F64.val z = d.F.out (F64.val x) :=
  F64.enclX_eq_iff (d.strict f hf x hx hd)

end Dir64

/-- The directed roundings of a binary64 family of two arguments, as `Dir32Of2`. -/
structure Dir64Of2 where
  func : String
  F : Erased (ℝ → ℝ → ℝ)
  dom : ℝ → ℝ → Prop
  inF : InFamily IR.Fn2DI
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y →
    dom (F64.val x) (F64.val y) → F64.EnclX (f.run x y).1 (f.run x y).2 (F.out (F64.val x) (F64.val y))

namespace Dir64Of2

/-- **The directed roundings** of a function of two arguments (`Dir64.isRound`). -/
theorem isRound (d : Dir64Of2) {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) (hd : d.dom (F64.val x) (F64.val y))
    (h0 : d.F.out (F64.val x) (F64.val y) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) (F64.val y))
      (F64.sel m (d.impl.fn.run x y).1 (d.impl.fn.run x y).2) :=
  F64.sel_spec hm (d.strict _ d.impl.sound x y hx hy hd) h0

/-- The same for the FMA-free variant of the interval version. -/
private theorem isRound_nf (d : Dir64Of2) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : IR.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x y : Binary64} (hx : F64.Fin64 x)
    (hy : F64.Fin64 y) (hd : d.dom (F64.val x) (F64.val y)) (h0 : d.F.out (F64.val x) (F64.val y) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) (F64.val y)) (F64.sel m (v.fn.run x y).1 (v.fn.run x y).2) :=
  F64.sel_spec hm (d.strict _ v.sound x y hx hy hd) h0

/-- **The inexact flag**: on a finite input of the domain, the ends of a program that keeps the
interval promise (the interval version or its FMA-free variant) are equal exactly when the result is
a binary64 value (`Mathri.F64.enclX_eq_iff`). -/
theorem exact_iff (d : Dir64Of2) {f : IR.Fn2DI} (hf : d.inF.promise f) {x y : Binary64}
    (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (hd : d.dom (F64.val x) (F64.val y)) :
    (f.run x y).1 = (f.run x y).2 ↔
      ∃ z : Binary64, F64.Fin64 z ∧ F64.val z = d.F.out (F64.val x) (F64.val y) :=
  F64.enclX_eq_iff (d.strict f hf x y hx hy hd)

end Dir64Of2

/-- The directed roundings of a binary64 family of a float and an integer (`pown`), as `Dir32N`,
for an interval version that may fail (`InFamily.mayFail`): its promise implies a strict enclosure
of `F x n` on the finite `x` and the integers `n` of `dom` where a run does not fail. A failing run
stops in `mathri_fail` (c/internal.h) and returns nothing. -/
structure Dir64N where
  func : String
  F : Erased (ℝ → ℤ → ℝ)
  dom : ℝ → ℤ → Prop
  inF : InFamily IR.Fn2NDI
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ (x : Binary64) (n : BitVec 64), F64.Fin64 x →
    dom (F64.val x) n.toInt → f.fails x n = false →
    F64.EnclX (f.run x n).1 (f.run x n).2 (F.out (F64.val x) n.toInt)

namespace Dir64N

/-- **The directed roundings** of a function of a float and an integer, on a run that does not fail
(`Dir64.isRound`). -/
theorem isRound (d : Dir64N) {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} {n : BitVec 64} (hx : F64.Fin64 x) (hd : d.dom (F64.val x) n.toInt)
    (hf : d.impl.fn.fails x n = false) (h0 : d.F.out (F64.val x) n.toInt ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) n.toInt)
      (F64.sel m (d.impl.fn.run x n).1 (d.impl.fn.run x n).2) :=
  F64.sel_spec hm (d.strict _ d.impl.sound x n hx hd hf) h0

/-- The same for the FMA-free variant of the interval version. -/
private theorem isRound_nf (d : Dir64N) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : IR.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} {n : BitVec 64} (hx : F64.Fin64 x)
    (hd : d.dom (F64.val x) n.toInt) (hf : v.fn.fails x n = false)
    (h0 : d.F.out (F64.val x) n.toInt ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) n.toInt) (F64.sel m (v.fn.run x n).1 (v.fn.run x n).2) :=
  F64.sel_spec hm (d.strict _ v.sound x n hx hd hf) h0

/-- **The inexact flag**: on a finite input of the domain and a run that does not fail, the ends of
a program that keeps the interval promise are equal exactly when the result is a binary64 value
(`Mathri.F64.enclX_eq_iff`). -/
theorem exact_iff (d : Dir64N) {f : IR.Fn2NDI} (hf : d.inF.promise f) {x : Binary64} {n : BitVec 64}
    (hx : F64.Fin64 x) (hd : d.dom (F64.val x) n.toInt) (hnf : f.fails x n = false) :
    (f.run x n).1 = (f.run x n).2 ↔
      ∃ z : Binary64, F64.Fin64 z ∧ F64.val z = d.F.out (F64.val x) n.toInt :=
  F64.enclX_eq_iff (d.strict f hf x n hx hd hnf)

end Dir64N

/-- A correctly rounded binary32 program of one argument that rounds in every mode itself: in
round-to-nearest it keeps the family's promise `.cr` (`impl.sound`), and in the directed modes its
result is `F` rounded in that mode (`isRound`, as `Dir32.isRound` states of an interval version's
end). The C runs it without the rounding-mode guard and without a cold path
(`Mathri.Registry.crModes32`). -/
structure CRMode32 where
  F : Family IR.Fn1
  /-- The function (erased: it is not computed, only stated). -/
  f : Erased (ℝ → ℝ)
  dom : ℝ → Prop
  impl : Impl F
  cr : impl.acc = .cr
  isRound : ∀ {m : F32.Mode}, (m = .down ∨ m = .up ∨ m = .towardZero) →
    ∀ x : Binary32, F32.Fin32 x → dom (F32.val x) → f.out (F32.val x) ≠ 0 →
      F32.IsRound m (f.out (F32.val x)) (impl.fn.runM m x)
  /-- The theorem of `isRound`, for the C file. -/
  theorem_ : String

/-- The accuracies every family exports: `cr`, and `2^N` ulp while a relative error of `2^(N-p+1)`
(`p` the precision) leaves at least one correct bit, `N ≤ p - 2`. -/
def grid (is64 : Bool) : List Acc :=
  .cr :: (List.range (if is64 then 52 else 23)).map fun n => .p n

/-- The accuracies a family exports: `grid`, without `cr` for a family with no correctly rounded
program (`Family.noCR`). -/
def Family.accs {Fn : Type} (F : Family Fn) : List Acc :=
  if F.noCR.isSome then (grid F.progs.is64).filter (· != .cr) else grid F.progs.is64

/-! ## Programs for every rounding mode

The C runs a program behind a rounding-mode guard (`MATHRI_RM_RETRY`, `MATHRI_RM_ENTRY`): in any mode
but round-to-nearest it runs again in round-to-nearest, since the theorems are about `run`. A program
proved for every mode (`IR.Fn1.runM`) needs no guard: `mathri-emit` prints it without one. Its result
may differ from round-to-nearest's; its promise holds in each mode. -/

/-- A binary32 program of one argument that keeps its promise in every rounding mode. The family's
promise is a property of the function the program computes (`onRun`, `promise_iff`), which holds of
the program run in each mode. -/
structure AnyMode32 where
  F : Family IR.Fn1
  onRun : (Binary32 → Binary32) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  anyMode : ∀ m : IR.Mode, onRun (impl.fn.runM m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- A binary32 program of two arguments that keeps its promise in every rounding mode, as
`AnyMode32`. -/
structure AnyMode32Of2 where
  F : Family IR.Fn2
  onRun : (Binary32 → Binary32 → Binary32) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  anyMode : ∀ m : IR.Mode, onRun (impl.fn.runM m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- What a program does behind the C entry `MATHRI_RM_ALT(g)`: in round-to-nearest its own `run`,
in every other mode the program `g` run in that mode. -/
def IR.Fn1.runAlt (f g : IR.Fn1) (m : IR.Mode) (x : Binary32) : Binary32 :=
  if m = .nearest then f.run x else g.runM m x

theorem IR.Fn1.runAlt_nearest (f g : IR.Fn1) : f.runAlt g .nearest = f.run :=
  funext fun _ => ite_eq_left_iff.2 (fun h => absurd rfl h)

theorem IR.Fn1.runAlt_ne (f g : IR.Fn1) {m : IR.Mode} (h : m ≠ .nearest) :
    f.runAlt g m = g.runM m :=
  funext fun _ => ite_eq_right_iff.2 (fun h' => absurd h' h)

/-- A binary32 program of one argument that keeps its promise in every rounding mode by running,
outside round-to-nearest, a program of the same family that does in every mode (`alt`, an entry of
`Mathri.Registry.anyModes32`): for a program in binary32 arithmetic, whose last rounding is the
hardware's. -/
structure AltMode32 where
  F : Family IR.Fn1
  onRun : (Binary32 → Binary32) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  alt : AnyMode32
  anyMode : ∀ m : IR.Mode, onRun (impl.fn.runAlt alt.impl.fn m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- A program `impl` run in round-to-nearest and `a`'s elsewhere keeps `impl`'s promise in every
mode when `a`'s program promises the same accuracy in every mode. -/
theorem AnyMode32.alt_any (a : AnyMode32) (impl : Impl a.F) (hacc : a.impl.acc = impl.acc)
    (m : IR.Mode) : a.onRun (impl.fn.runAlt a.impl.fn m) impl.acc := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact (a.promise_iff _ _).1 impl.sound
  · rw [IR.Fn1.runAlt_ne _ _ h, ← hacc]; exact a.anyMode m

/-- `impl`, run as `a`'s program outside round-to-nearest, `thm` naming `AnyMode32.alt_any` for
the two (`Mathri.AltMode32`). -/
def AnyMode32.alt (a : AnyMode32) (impl : Impl a.F) (hacc : a.impl.acc = impl.acc) (thm : String) :
    AltMode32 :=
  ⟨a.F, a.onRun, a.promise_iff, impl, a, a.alt_any impl hacc, thm⟩

end Mathri
