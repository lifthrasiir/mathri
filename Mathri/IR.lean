/-
MathriIR: the fixed, small program language whose programs are proved in Lean and printed as C.

A program is a typed de Bruijn term. Its meaning (`Exp.eval`) is given by FloatLib's executable
IEEE 754 operations on `Binary32` and by `BitVec 32` for words, and `Mathri.Emit.C` prints the
same term as C99.

Every program depends on this file, so a change of `Exp` rebuilds everything. It has two nodes that
grow without one:

* `prim p args`: an operation given by its meaning (`Prim.sem`) and the C function that computes it
  (`Prim.name`). A new operation is a new `Prim` in a module of its own (`Mathri.IR.Prims`).
* `note n e`: `e`, with a remark (`Note`), which means nothing: a comment in the C (`Note.rem`), or a
  hint to the printer, by key.

An operation the C should perform in a particular way is a `Prim`, never a pattern the printer
recognizes: the printer writes each node as the C of its row below. `Mathri.Emit.Lower` rewrites
patterns to such nodes before printing, and is proved to keep the meaning.

Bindings, tables and parameters carry names (`let_`, `unpack`, `call`, `table`), for the C only. A
name taken already in the C function gets a suffix `_1`, `_2`, …; `""` leaves the choice to the
printer. A table's name is that of its contents in the whole library: `mathri-emit` refuses one name
for two contents, and two names for the same contents.

What the printer must keep in step with `eval` (the C side of each node):

| node      | meaning here                         | C99 (`-ffp-contract=off`, `FLT_EVAL_METHOD == 0`) |
|-----------|--------------------------------------|---------------------------------------------------|
| `f32 w`   | the binary32 word `w`                | hexadecimal float literal of the same value       |
| `add` …   | IEEE 754 operation, nearest-even     | `+ - *` on `float`                                |
| `div`     | IEEE 754 division, nearest-even      | `/` on `float`                                    |
| `fma`     | IEEE 754 fusedMultiplyAdd            | hardware FMA builtin (gated, see `Emit.C`)        |
| `neg`     | IEEE 754 negate (sign flip)          | unary `-`                                         |
| `abs`     | IEEE 754 abs (sign clear)            | `mathri_fabsf(a)`                                 |
| `bits`    | the binary32 word                    | union read as `uint32_t`                          |
| `ofBits`  | the word read as binary32            | union read as `float`                             |
| `word w`  | the constant `w : BitVec n`          | an unsigned literal                               |
| `xor` …   | `BitVec n` operations, modulo `2^n`  | the same operators on `uint{n}_t`                 |
| `umulhi`  | the high `n` bits of the `2n`-bit product | `(uint32_t)(((uint64_t)a * b) >> 32)`; for 64 bits `mathri_umulhi64` (`unsigned __int128`) |
| `shl` …   | shift by a constant below `n`        | `<<`, `>>` on `uint{n}_t`                         |
| `shlv` …  | shift by a word, modulo `n`          | `<<`, `>>` on `uint{n}_t`, the amount masked unless below `n` by its operations |
| `ult`     | unsigned `<` on `BitVec n`           | `<` on `uint{n}_t`                                |
| `eq`      | `=` on `BitVec n`                    | `==` on `uint{n}_t`                               |
| `bconst b`| the boolean `b`                      | `1` or `0`; a conditional on it prints only its arm |
| `isRn`    | true (in `evalM m`: whether `m` is round-to-nearest-even) | `mathri_is_rn()`, a test of the dynamic rounding mode (`1` under `-DMATHRI_RM_GUARD=0`, whose caller stays in round-to-nearest) |
| `expect c v` | `c`                               | `mathri_expect(c, v)`: a hint that `c` is usually `v` |
| `zext`    | `BitVec 32` to `BitVec 64`, zero-extended | a cast to `uint64_t`                         |
| `trunc`   | the low 32 bits of a `BitVec 64`     | a cast to `uint32_t`                              |
| `table`   | `ws[i mod #ws]`, `#ws` a power of two | a `static const` array indexed by `i & (#ws-1)` |
| `cvt`     | IEEE 754 convertFromInt, nearest-even, of the word read as a signed 64-bit integer | `(float)` of the `int64_t` with the same bits |
| `lt`      | IEEE 754 compareQuietLess            | `<` on `float`                                    |
| `ite`     | selection                            | `?:` (both arms are pure)                         |
| `let_`    | sharing                              | a `const` local                                   |
| `f64 w`   | the binary64 word `w`                | hexadecimal double literal of the same value      |
| `add64` … | IEEE 754 binary64 operation, nearest-even | `+ - *` on `double`                          |
| `div64`   | IEEE 754 binary64 division, nearest-even | `/` on `double`                               |
| `ext`     | binary32 to binary64 (exact)         | `(double)` of the `float`                         |
| `rnd`     | binary64 to binary32, nearest-even   | `(float)` of the `double`                         |
| `bits64`  | the binary64 word                    | union read as `uint64_t`                          |
| `ofBits64`| the word read as binary64            | union read as `double`                            |
| `cvt64`   | convertFromInt to binary64, nearest-even, of the word read as a signed 64-bit integer | `(double)` of the `int64_t` with the same bits |
| `fma64`   | IEEE 754 binary64 fusedMultiplyAdd   | hardware FMA builtin (gated, see `Emit.C`)        |
| `neg64`   | IEEE 754 binary64 negate (sign flip) | unary `-` on `double`                             |
| `sqrt`    | IEEE 754 squareRoot, nearest-even    | the square root instruction (see `Emit.C`)        |
| `sqrt64`  | IEEE 754 binary64 squareRoot, nearest-even | the same on `double`                        |
| `opq64`   | its argument                         | the argument through an empty `asm` (scalar C), so that the compiler does not pack independent scalar lines into vectors |
| `flag k a e` | `e`                                | a statement raising the exception flag `k` by an operation on `a` (scalar C; see `Flag`), then `e` |
| `prim p args` | `p.sem` of the arguments         | `mathri_<p.name>(args…, p.imms…)` (`c/prelude.h`), whose meaning must be `p.sem` |
| `note n e` | `e`                                 | `e`, printed as `n` asks                          |
| `tnil`, `tcons` | a tuple                        | its components, kept as separate values           |
| `unpack`  | binding a tuple's components         | a `const` local per component                     |
| `call`    | the body on the arguments            | a `static` function (a `struct` for a tuple result), printed once, with its inlining hint |
| `fail`    | a default value; the run *fails* (`failsP`) | a report of the public function and its arguments on `stderr`, then `exit(1)` (see `Emit.C`) |

`fail` is the one node with an effect. A program reaches it where it cannot decide its result (a
correctly rounded function whose rounding test fails beyond its proved error), and `failsP` says
whether a run reaches it: conditionals are lazy, everything else strict, as in the C. A program's
theorem then holds of every run that does not fail, and a separate theorem (on an axiom) says that
no run fails.

`flag` is the one node with an effect the meaning leaves out: FloatLib has no exception flags. A
program raises with it the flags C's Annex F asks of the function where its value is not computed
by the operation that would raise them (a constant NaN, infinity or zero, an input returned as it
is); the printed C raises the flag in the arm that reaches the node, and `tests/exhaustive32.c` checks
the flags of every input word. The SPMD versions leave their flags unspecified and print `e` only.

Tuples and functions organize the printed C: `call` means its body inlined, so a proof sees through
it, and the printer keeps every tuple as separate scalars, outside a function's result.
-/
module

public import FloatLib.Floats.ExecFloat.Backends.Kernel.Exact
public import FloatLib.Floats.ExecFloat.Backends.Kernel.Plumbing
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.RoundedDifference
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.CopySign
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Recommended.KernelPath
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through
public import FloatLib.Floats.Formats.BinaryInterchange.DType.Semantics
public import FloatLib.Numerics.Enclosure.Expression.ConstraintProof
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- Value types. The printer accepts words of 32 and 64 bits. -/
inductive Ty where
  | f32
  | f64
  | bv (n : Nat)
  | bool
  /-- A tuple: only for passing several values to and from a function (`call`, `unpack`). -/
  | tup (ts : List Ty)
  deriving Repr

mutual
/-- Decidable equality, by hand: `deriving` does not handle the nested `tup`. -/
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .f32, .f32 | .f64, .f64 | .bool, .bool => isTrue rfl
  | .bv n, .bv m => if h : n = m then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .tup ts, .tup us =>
      match Ty.decEqL ts us with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .f32, .f64 | .f32, .bv _ | .f32, .bool | .f32, .tup _
  | .f64, .f32 | .f64, .bv _ | .f64, .bool | .f64, .tup _
  | .bv _, .f32 | .bv _, .f64 | .bv _, .bool | .bv _, .tup _
  | .bool, .f32 | .bool, .f64 | .bool, .bv _ | .bool, .tup _
  | .tup _, .f32 | .tup _, .f64 | .tup _, .bv _ | .tup _, .bool => isFalse (by intro e; cases e)
def Ty.decEqL : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | t :: ts, u :: us =>
      match Ty.decEq t u, Ty.decEqL ts us with
      | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
end

instance : DecidableEq Ty := Ty.decEq

@[match_pattern] abbrev Ty.u32 : Ty := .bv 32
@[match_pattern] abbrev Ty.u64 : Ty := .bv 64

mutual
/-- The Lean meaning of a value type. -/
@[reducible] def Ty.denote : Ty → Type
  | .f32 => Binary32
  | .f64 => Binary64
  | .bv n => BitVec n
  | .bool => Bool
  | .tup ts => Ty.denoteL ts
/-- The Lean meaning of the components of a tuple: nested pairs ending in `Unit`. -/
@[reducible] def Ty.denoteL : List Ty → Type
  | [] => Unit
  | t :: ts => Ty.denote t × Ty.denoteL ts
end

mutual
/-- A value of every type: the meaning of `fail`. -/
def Ty.dflt : (t : Ty) → t.denote
  | .f32 => (ExecFloat.Binary.ofNatBits 0 : Binary32)
  | .f64 => (ExecFloat.Binary.ofNatBits 0 : Binary64)
  | .bv _ => 0
  | .bool => false
  | .tup ts => Ty.dfltL ts
def Ty.dfltL : (ts : List Ty) → Ty.denoteL ts
  | [] => ()
  | t :: ts => (Ty.dflt t, Ty.dfltL ts)
end

mutual
/-- The scalar types of a value, tuples flattened. -/
def Ty.leaves : Ty → List Ty
  | .tup ts => Ty.leavesL ts
  | t => [t]
def Ty.leavesL : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.leaves t ++ Ty.leavesL ts
end

/-- A typed de Bruijn index into a context. -/
inductive Var : List Ty → Ty → Type where
  | zero {Γ : List Ty} {t : Ty} : Var (t :: Γ) t
  | succ {Γ : List Ty} {s t : Ty} : Var Γ t → Var (s :: Γ) t

/-- An IEEE 754 exception flag (`flag`), and the operation on the node's argument `a` that raises it
in the C: `invalid` by `(a - a) · ∞` (on any `a` but a NaN: the input of a function, where it gives
a NaN), `divByZero` by `1 / a` (on a zero), `overflow` by
`a * a` (on a large `a`), `underflow` by `a · (1 - 2^-24)` (binary64: `1 - 2^-53`; on a nonzero
subnormal `a` and on `±2^-126`, an undeserved underflow that C's Annex F allows, and on no other).
Each raises nothing else but inexact, and on a quiet NaN nothing. -/
inductive Flag where
  | invalid
  | divByZero
  | overflow
  | underflow
  deriving Repr, DecidableEq

/-- How the printer should treat a function: inline it always (`hot`), never and as rarely run
(`cold`), or leave it to the C compiler (`dontCare`). Only the C differs. -/
inductive Inline where
  | hot
  | cold
  | dontCare
  deriving Repr, DecidableEq

/-- An operation outside `Exp`: `sem` is its meaning, on the tuple of its arguments, and the C
function `mathri_<name>`, called on the arguments and the constants `imms`, must compute it (the SPMD
versions call `mv_<name>_xL`). `sem` is of the arguments alone: an operation that rounds or that
needs hardware FMA is a node of `Exp`. `cheap` says that it costs no more than an operation or two on
registers: a choice may then compute it and not use it. -/
structure Prim (ps : List Ty) (t : Ty) where
  name : String
  imms : List Nat := []
  cheap : Bool := false
  sem : Ty.denoteL ps → t.denote

/-- A remark without a meaning. The printer refuses a key it does not know. -/
structure Note where
  key : String
  vals : List Nat := []
  text : String := ""
  deriving Repr, DecidableEq

/-- A comment: the C has it above the statement that computes the expression. An empty line of `s` is an
empty line of the C, outside any comment, to set sections apart. -/
def Note.rem (s : String) : Note := { key := "rem", text := s }

/-- Expressions of type `t` in context `Γ`. -/
inductive Exp : List Ty → Ty → Type where
  | var {Γ : List Ty} {t : Ty} : Var Γ t → Exp Γ t
  /-- A binary32 constant, given by its interchange word. -/
  | f32 {Γ : List Ty} (word : Nat) : Exp Γ .f32
  | word {Γ : List Ty} {n : Nat} (w : BitVec n) : Exp Γ (.bv n)
  | add {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  | sub {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  | mul {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  | div {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  /-- `fma a b c = a * b + c`, rounded once. -/
  | fma {Γ : List Ty} (a b c : Exp Γ .f32) : Exp Γ .f32
  | neg {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f32
  | abs {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f32
  | bits {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .u32
  | ofBits {Γ : List Ty} (a : Exp Γ .u32) : Exp Γ .f32
  | xor {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | and {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | or {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | iadd {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | isub {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | imul {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  /-- The high `n` bits of the product of `a` and `b` as `2n`-bit integers. -/
  | umulhi {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ (.bv n)
  /-- Shift left by a constant amount (the printer requires it below `n`). -/
  | shl {Γ : List Ty} {n : Nat} (a : Exp Γ (.bv n)) (s : Nat) : Exp Γ (.bv n)
  /-- Logical shift right by a constant amount (the printer requires it below `n`). -/
  | shr {Γ : List Ty} {n : Nat} (a : Exp Γ (.bv n)) (s : Nat) : Exp Γ (.bv n)
  /-- Shift left by the word `s`, modulo `n`. -/
  | shlv {Γ : List Ty} {n : Nat} (a s : Exp Γ (.bv n)) : Exp Γ (.bv n)
  /-- Logical shift right by the word `s`, modulo `n`. -/
  | shrv {Γ : List Ty} {n : Nat} (a s : Exp Γ (.bv n)) : Exp Γ (.bv n)
  | ult {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ .bool
  | eq {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ .bool
  /-- A boolean constant. -/
  | bconst {Γ : List Ty} (b : Bool) : Exp Γ .bool
  /-- Whether the dynamic rounding mode is round-to-nearest-even: true here, where every operation
  rounds to nearest; `Exp.evalM m` gives `m = .nearest`. -/
  | isRn {Γ : List Ty} : Exp Γ .bool
  /-- `c` itself, with the hint that it is usually `v` (the C's branch layout). -/
  | expect {Γ : List Ty} (c : Exp Γ .bool) (v : Bool) : Exp Γ .bool
  | zext {Γ : List Ty} (a : Exp Γ .u32) : Exp Γ .u64
  | trunc {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .u32
  /-- The constant table `name`, indexed modulo its length (the printer requires a power of two). Its
  C name is `mathri_tab_<name>`; one name is one content in the whole library, and the reverse. -/
  | table {Γ : List Ty} {n : Nat} (name : String) (ws : List (BitVec n)) (i : Exp Γ .u32) : Exp Γ (.bv n)
  /-- The word as a signed 64-bit integer, rounded to binary32. -/
  | cvt {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .f32
  | lt {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .bool
  /-- `a < b` in binary64: false if either is a NaN. -/
  | lt64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .bool
  | ite {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t
  /-- Bind `e` to the variable 0 of `body`, called `name` in the C. -/
  | let_ {Γ : List Ty} {s t : Ty} (name : String) (e : Exp Γ s) (body : Exp (s :: Γ) t) : Exp Γ t
  /-- A binary64 constant, given by its interchange word. -/
  | f64 {Γ : List Ty} (word : Nat) : Exp Γ .f64
  | add64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  | sub64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  | mul64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  | div64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  /-- binary32 to binary64. -/
  | ext {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f64
  /-- binary64 to binary32, nearest-even. -/
  | rnd {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32
  | bits64 {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u64
  | ofBits64 {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .f64
  /-- The word as a signed 64-bit integer, rounded to binary64. -/
  | cvt64 {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .f64
  /-- `fma64 a b c = a * b + c` in binary64, rounded once. -/
  | fma64 {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64
  | neg64 {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64
  /-- The square root, rounded once (NaN below `-0`). -/
  | sqrt {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f32
  /-- The binary64 square root, rounded once (NaN below `-0`). -/
  | sqrt64 {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64
  /-- `a` itself; in the scalar C an optimization barrier (`mathri_opq64`). Clang's SLP
  vectorizer packs independent lines of a scalar program (e.g. `α·M + β·m` for four pairs) into
  vectors, whose lane moves can double the latency. -/
  | opq64 {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64
  /-- `e`, raising the exception flag `k` in the C by an operation on `a` (binary32 or binary64;
  see `Flag`). -/
  | flag {Γ : List Ty} {s t : Ty} (k : Flag) (a : Exp Γ s) (e : Exp Γ t) : Exp Γ t
  /-- The empty tuple. -/
  | tnil {Γ : List Ty} : Exp Γ (.tup [])
  /-- A tuple from its first component and the rest. -/
  | tcons {Γ : List Ty} {t : Ty} {ts : List Ty} (a : Exp Γ t) (b : Exp Γ (.tup ts)) :
      Exp Γ (.tup (t :: ts))
  /-- Bind every component of a tuple, as consecutive `let_`s would: the last is `v# 0`. `names`: the
  C's names of the components, first to last. -/
  | unpack {Γ : List Ty} {ts : List Ty} {t : Ty} (e : Exp Γ (.tup ts))
      (body : Exp (ts.reverseAux Γ) t) (names : List String := []) : Exp Γ t
  /-- A function `name` with parameters `ps` (bound as by `unpack`), applied to the tuple `args`.
  It means its body on the arguments: the printer prints the body once, as a C function, whose
  parameters are called `params`, first to last. -/
  | call {Γ : List Ty} {ps : List Ty} {t : Ty} (name : String) (hint : Inline)
      (body : Exp (ps.reverseAux []) t)
      (args : Exp Γ (.tup ps)) (params : List String := []) : Exp Γ t
  /-- The operation `p` on the tuple `args`. -/
  | prim {Γ : List Ty} {ps : List Ty} {t : Ty} (p : Prim ps t) (args : Exp Γ (.tup ps)) : Exp Γ t
  /-- `e` itself, with a remark for the printer. -/
  | note {Γ : List Ty} {t : Ty} (n : Note) (e : Exp Γ t) : Exp Γ t
  /-- Failure: the program cannot decide its result. The run stops (`failsP`), reporting the
  arguments `args`, which are meant to be the arguments of the public function (binary32 or
  binary64); its value here is `Ty.dflt`. -/
  | fail {Γ : List Ty} {ps : List Ty} {t : Ty} (args : Exp Γ (.tup ps)) : Exp Γ t

/-- `v# n`: the variable `n` of the context (de Bruijn: `v# 0` is the innermost binding). -/
syntax "v# " num : term

macro_rules
  | `(v# $n) => do
    let mut t ← `(Mathri.IR.Var.zero)
    for _ in [0:n.getNat] do
      t ← `(Mathri.IR.Var.succ $t)
    `(Mathri.IR.Exp.var $t)

/-- Whether an expression has an FMA node, in a called function's body included: a program without
one is printed for targets without hardware FMA. -/
def Exp.hasFma {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .fma _ _ _ | .fma64 _ _ _ => true
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ | .isRn => false
  | .add a b | .sub a b | .mul a b | .div a b | .xor a b | .and a b | .or a b | .iadd a b | .isub a b
  | .imul a b | .umulhi a b | .shlv a b | .shrv a b | .ult a b | .eq a b | .lt a b | .lt64 a b
  | .add64 a b | .sub64 a b | .mul64 a b | .div64 a b | .tcons a b | .let_ _ a b | .unpack a b _
  | .call _ _ a b _ | .flag _ a b => a.hasFma || b.hasFma
  | .ite c a b => c.hasFma || a.hasFma || b.hasFma
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a | .table _ _ a
  | .cvt a | .ext a | .rnd a | .bits64 a | .ofBits64 a | .cvt64 a | .neg64 a | .sqrt a
  | .sqrt64 a | .opq64 a | .expect a _ | .prim _ a | .note _ a | .fail a => a.hasFma

/-- Whether an expression has a `fail` node, in a called function's body included. -/
def Exp.hasFail {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .fail _ => true
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ | .isRn => false
  | .add a b | .sub a b | .mul a b | .div a b | .xor a b | .and a b | .or a b | .iadd a b | .isub a b
  | .imul a b | .umulhi a b | .shlv a b | .shrv a b | .ult a b | .eq a b | .lt a b | .lt64 a b
  | .add64 a b | .sub64 a b | .mul64 a b | .div64 a b | .tcons a b | .let_ _ a b | .unpack a b _
  | .call _ _ a b _ | .flag _ a b => a.hasFail || b.hasFail
  | .fma a b c | .fma64 a b c | .ite a b c => a.hasFail || b.hasFail || c.hasFail
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a | .table _ _ a
  | .cvt a | .ext a | .rnd a | .bits64 a | .ofBits64 a | .cvt64 a | .neg64 a | .sqrt a
  | .sqrt64 a | .opq64 a | .expect a _ | .prim _ a | .note _ a => a.hasFail

/-- An environment: one value for each type of the context. -/
inductive Env : List Ty → Type where
  | nil : Env []
  | cons {Γ : List Ty} {t : Ty} : t.denote → Env Γ → Env (t :: Γ)

def Env.get : {Γ : List Ty} → {t : Ty} → Env Γ → Var Γ t → t.denote
  | _, _, .cons v _, .zero => v
  | _, _, .cons _ e, .succ i => e.get i

/-- Push the components of a tuple, first to last (as `unpack` binds them). -/
def Env.pushT {Γ : List Ty} : {ts : List Ty} → Ty.denoteL ts → Env Γ → Env (ts.reverseAux Γ)
  | [], _, ρ => ρ
  | _ :: ts, (v, vs), ρ => Env.pushT (ts := ts) vs (.cons v ρ)

/-- The meaning of an expression. Each case is one FloatLib or `BitVec` operation. -/
def Exp.evalP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} : Exp Γ t → Env Γ → t.denote
  | .var i, ρ => ρ.get i
  | .f32 w, _ => pool w
  | .word w, _ => w
  | .add a b, ρ => (a.evalP pool ρ : Binary32) + b.evalP pool ρ
  | .sub a b, ρ => (a.evalP pool ρ : Binary32) - b.evalP pool ρ
  | .mul a b, ρ => (a.evalP pool ρ : Binary32) * b.evalP pool ρ
  | .div a b, ρ => (a.evalP pool ρ : Binary32) / b.evalP pool ρ
  | .fma a b c, ρ => ExecFloat.Binary.fma (a.evalP pool ρ : Binary32) (b.evalP pool ρ) (c.evalP pool ρ)
  | .neg a, ρ => -(a.evalP pool ρ : Binary32)
  | .abs a, ρ => ExecFloat.Binary.abs (a.evalP pool ρ : Binary32)
  | .bits a, ρ => BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (a.evalP pool ρ : Binary32))
  | .ofBits a, ρ => (ExecFloat.Binary.ofNatBits (a.evalP pool ρ : BitVec 32).toNat : Binary32)
  | .xor a b, ρ => a.evalP pool ρ ^^^ b.evalP pool ρ
  | .and a b, ρ => a.evalP pool ρ &&& b.evalP pool ρ
  | .or a b, ρ => a.evalP pool ρ ||| b.evalP pool ρ
  | .iadd a b, ρ => a.evalP pool ρ + b.evalP pool ρ
  | .isub a b, ρ => a.evalP pool ρ - b.evalP pool ρ
  | .imul a b, ρ => a.evalP pool ρ * b.evalP pool ρ
  | @Exp.umulhi _ n a b, ρ =>
      BitVec.ofNat n
        ((a.evalP pool ρ : BitVec n).toNat * (b.evalP pool ρ : BitVec n).toNat / 2 ^ n)
  | .shl a s, ρ => a.evalP pool ρ <<< s
  | .shr a s, ρ => a.evalP pool ρ >>> s
  | @Exp.shlv _ n a s, ρ => a.evalP pool ρ <<< ((s.evalP pool ρ : BitVec n).toNat % n)
  | @Exp.shrv _ n a s, ρ => a.evalP pool ρ >>> ((s.evalP pool ρ : BitVec n).toNat % n)
  | .ult a b, ρ => decide ((a.evalP pool ρ).toNat < (b.evalP pool ρ).toNat)
  | .eq a b, ρ => decide (a.evalP pool ρ = b.evalP pool ρ)
  | .bconst b, _ => b
  | .isRn, _ => true
  | .expect c _, ρ => c.evalP pool ρ
  | .zext a, ρ => (a.evalP pool ρ : BitVec 32).setWidth 64
  | .trunc a, ρ => (a.evalP pool ρ : BitVec 64).setWidth 32
  | .table _ ws i, ρ => ws.getD ((i.evalP pool ρ : BitVec 32).toNat % ws.length) 0
  | .cvt a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.ExecDType.convertFromInt Formats.BinaryInterchange.FloatFormat.binary32
        (⟨a.evalP pool ρ⟩ : FloatLib.Numerics.Representations.FixedInt 64) .nearest)
  | .lt a b, ρ => decide ((a.evalP pool ρ : Binary32) < b.evalP pool ρ)
  | .lt64 a b, ρ => decide ((a.evalP pool ρ : Binary64) < b.evalP pool ρ)
  | .ite c a b, ρ => if c.evalP pool ρ then a.evalP pool ρ else b.evalP pool ρ
  | .let_ _ e body, ρ => body.evalP pool (.cons (e.evalP pool ρ) ρ)
  | .f64 w, _ => (ExecFloat.Binary.ofNatBits w : Binary64)
  | .add64 a b, ρ => (a.evalP pool ρ : Binary64) + b.evalP pool ρ
  | .sub64 a b, ρ => (a.evalP pool ρ : Binary64) - b.evalP pool ρ
  | .mul64 a b, ρ => (a.evalP pool ρ : Binary64) * b.evalP pool ρ
  | .div64 a b, ρ => (a.evalP pool ρ : Binary64) / b.evalP pool ρ
  | .ext a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.Model.cast Formats.BinaryInterchange.FloatFormat.binary32
        Formats.BinaryInterchange.FloatFormat.binary64
        (ExecFloat.Binary.toModel (a.evalP pool ρ : Binary32)))
  | .rnd a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.Model.cast Formats.BinaryInterchange.FloatFormat.binary64
        Formats.BinaryInterchange.FloatFormat.binary32
        (ExecFloat.Binary.toModel (a.evalP pool ρ : Binary64)))
  | .bits64 a, ρ => BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.evalP pool ρ : Binary64))
  | .ofBits64 a, ρ => (ExecFloat.Binary.ofNatBits (a.evalP pool ρ : BitVec 64).toNat : Binary64)
  | .cvt64 a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.ExecDType.convertFromInt Formats.BinaryInterchange.FloatFormat.binary64
        (⟨a.evalP pool ρ⟩ : FloatLib.Numerics.Representations.FixedInt 64) .nearest)
  | .fma64 a b c, ρ =>
      ExecFloat.Binary.fma (a.evalP pool ρ : Binary64) (b.evalP pool ρ) (c.evalP pool ρ)
  | .neg64 a, ρ => -(a.evalP pool ρ : Binary64)
  | .sqrt a, ρ => ExecFloat.Binary.sqrt (a.evalP pool ρ : Binary32)
  | .sqrt64 a, ρ => ExecFloat.Binary.sqrt (a.evalP pool ρ : Binary64)
  | .opq64 a, ρ => a.evalP pool ρ
  | .flag _ _ e, ρ => e.evalP pool ρ
  | .tnil, _ => ()
  | .tcons a b, ρ => (a.evalP pool ρ, b.evalP pool ρ)
  | .unpack e body _, ρ => body.evalP pool (Env.pushT (e.evalP pool ρ) ρ)
  | .call _ _ body args _, ρ => body.evalP pool (Env.pushT (args.evalP pool ρ) .nil)
  | .prim p args, ρ => p.sem (args.evalP pool ρ)
  | .note _ e, ρ => e.evalP pool ρ
  | @Exp.fail _ _ t _, _ => t.dflt

/-- Whether a run reaches a `fail` node: the arm a conditional takes, every other operand (a `let`'s
value, a call's arguments and its body on them). -/
def Exp.failsP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} : Exp Γ t → Env Γ → Bool
  | .fail _, _ => true
  | .var _, _ | .f32 _, _ | .word _, _ | .f64 _, _ | .tnil, _ | .bconst _, _ | .isRn, _ => false
  | .add a b, ρ | .sub a b, ρ | .mul a b, ρ | .div a b, ρ | .xor a b, ρ | .and a b, ρ | .or a b, ρ
  | .iadd a b, ρ | .isub a b, ρ | .imul a b, ρ | .umulhi a b, ρ | .shlv a b, ρ | .shrv a b, ρ
  | .ult a b, ρ | .eq a b, ρ | .lt a b, ρ | .lt64 a b, ρ | .add64 a b, ρ | .sub64 a b, ρ
  | .mul64 a b, ρ | .div64 a b, ρ | .tcons a b, ρ | .flag _ a b, ρ =>
      a.failsP pool ρ || b.failsP pool ρ
  | .fma a b c, ρ | .fma64 a b c, ρ => a.failsP pool ρ || b.failsP pool ρ || c.failsP pool ρ
  | .ite c a b, ρ => c.failsP pool ρ || (if c.evalP pool ρ then a.failsP pool ρ else b.failsP pool ρ)
  | .let_ _ e body, ρ => e.failsP pool ρ || body.failsP pool (.cons (e.evalP pool ρ) ρ)
  | .unpack e body _, ρ => e.failsP pool ρ || body.failsP pool (Env.pushT (e.evalP pool ρ) ρ)
  | .call _ _ body args _, ρ =>
      args.failsP pool ρ || body.failsP pool (Env.pushT (args.evalP pool ρ) .nil)
  | .neg a, ρ | .abs a, ρ | .bits a, ρ | .ofBits a, ρ | .shl a _, ρ | .shr a _, ρ | .zext a, ρ
  | .trunc a, ρ | .table _ _ a, ρ | .cvt a, ρ | .ext a, ρ | .rnd a, ρ | .bits64 a, ρ | .ofBits64 a, ρ
  | .cvt64 a, ρ | .neg64 a, ρ | .sqrt a, ρ | .sqrt64 a, ρ | .opq64 a, ρ | .expect a _, ρ
  | .prim _ a, ρ | .note _ a, ρ =>
      a.failsP pool ρ

/-- An expression without a `fail` node never fails. -/
theorem Exp.failsP_of_hasFail (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} :
    (e : Exp Γ t) → e.hasFail = false → ∀ ρ, e.failsP pool ρ = false := by
  intro e
  induction e with
  | fail => intro h; cases h
  | ite c a b ihc iha ihb =>
      intro h ρ
      simp only [hasFail, Bool.or_eq_false_iff] at h
      simp only [failsP, ihc h.1.1, iha h.1.2, ihb h.2, Bool.false_or, ite_self]
  | _ => intro h ρ; simp_all [hasFail, failsP]

/-- Generates the equation lemmas of `Exp.evalP` here, once, into this module's `.olean`. Lean
generates them on first use, so otherwise the first `simp [Exp.evalP]` of each module that imports
no theorem using them generates them again, about 9 s each time. (`failsP`'s come from the
theorem above.) -/
private theorem Exp.evalP_eqns : True := by
  have _h1 := @Exp.evalP.eq_1
  have _h2 := @Exp.evalP.eq_def
  trivial

/-- The meaning of an expression, with each constant word read as its binary32 value. Proofs work
with `evalP` at an abstract `pool`, since FloatLib's `roundoff` reads abstract constants but not
decoded words. -/
abbrev Exp.eval {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) : t.denote :=
  e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ

/-- A function of one binary32 argument returning binary32: the shape of a `sinf`. -/
structure Fn1 where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32] .f32

/-- Run a one-argument function. -/
def Fn1.run (f : Fn1) (x : Binary32) : Binary32 := f.body.eval (.cons x .nil)

/-- Whether a run of a one-argument function fails. -/
def Fn1.fails (f : Fn1) (x : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- A function of one binary64 argument returning binary64: the shape of a `sin`. -/
structure Fn1D where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64] .f64

/-- Run a one-argument binary64 function. -/
def Fn1D.run (f : Fn1D) (x : Binary64) : Binary64 := f.body.eval (.cons x .nil)

/-- Whether a run of a one-argument binary64 function fails. -/
def Fn1D.fails (f : Fn1D) (x : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- A function of two binary32 arguments returning binary32: the shape of a `hypotf`. The body
sees `y` as `v# 0` and `x` as `v# 1`, as a `call` binds its parameters. -/
structure Fn2 where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32, .f32] .f32

/-- Run a two-argument function. -/
def Fn2.run (f : Fn2) (x y : Binary32) : Binary32 := f.body.eval (.cons y (.cons x .nil))

/-- Whether a run of a two-argument function fails. -/
def Fn2.fails (f : Fn2) (x y : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

/-- A function of two binary64 arguments returning binary64: the shape of a `hypot`. -/
structure Fn2D where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64, .f64] .f64

/-- Run a two-argument binary64 function. -/
def Fn2D.run (f : Fn2D) (x y : Binary64) : Binary64 := f.body.eval (.cons y (.cons x .nil))

/-- Whether a run of a two-argument binary64 function fails. -/
def Fn2D.fails (f : Fn2D) (x y : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

/-- A function of a binary32 and a 64-bit integer returning binary32: the shape of a `pownf`. The
body sees the integer's word as `v# 0` and `x` as `v# 1`; C passes it as an `int64_t`. -/
structure Fn2N where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f32] .f32

/-- Run a function of a binary32 and an integer (its two's complement word). -/
def Fn2N.run (f : Fn2N) (x : Binary32) (n : BitVec 64) : Binary32 :=
  f.body.eval (.cons n (.cons x .nil))

/-- Whether a run of a function of a binary32 and an integer fails. -/
def Fn2N.fails (f : Fn2N) (x : Binary32) (n : BitVec 64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

/-- A function of a binary64 and a 64-bit integer returning binary64: the shape of a `pown`. -/
structure Fn2ND where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f64] .f64

/-- Run a function of a binary64 and an integer (its two's complement word). -/
def Fn2ND.run (f : Fn2ND) (x : Binary64) (n : BitVec 64) : Binary64 :=
  f.body.eval (.cons n (.cons x .nil))

/-- Whether a run of a function of a binary64 and an integer fails. -/
def Fn2ND.fails (f : Fn2ND) (x : Binary64) (n : BitVec 64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

/-- A function of one binary32 argument returning a pair of binary32, `(lo, hi)`: the shape of an
interval version such as `expf_in`. -/
structure Fn1I where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32] (.tup [.f32, .f32])

/-- Run a one-argument interval function: `(lo, hi)`. -/
def Fn1I.run (f : Fn1I) (x : Binary32) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons x .nil)
  (r.1, r.2.1)

/-- Whether a run of a one-argument interval function fails. -/
def Fn1I.fails (f : Fn1I) (x : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- A function of two binary32 arguments returning a pair of binary32, `(lo, hi)`: the shape of an
interval version such as `hypotf_in`. The body sees `y` as `v# 0` and `x` as `v# 1`, as for `Fn2`. -/
structure Fn2I where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32, .f32] (.tup [.f32, .f32])

/-- Run a two-argument interval function: `(lo, hi)`. -/
def Fn2I.run (f : Fn2I) (x y : Binary32) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons y (.cons x .nil))
  (r.1, r.2.1)

/-- Whether a run of a two-argument interval function fails. -/
def Fn2I.fails (f : Fn2I) (x y : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

/-- A one-argument binary64 interval function `x ↦ (lo, hi)`: the shape of an interval version
such as `exp2_in`. -/
structure Fn1DI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64] (.tup [.f64, .f64])

/-- Run a one-argument binary64 interval function: `(lo, hi)`. -/
def Fn1DI.run (f : Fn1DI) (x : Binary64) : Binary64 × Binary64 :=
  let r := f.body.eval (.cons x .nil)
  (r.1, r.2.1)

/-- Whether a run of a one-argument binary64 interval function fails. -/
def Fn1DI.fails (f : Fn1DI) (x : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- A two-argument binary64 interval function `(x, y) ↦ (lo, hi)`. -/
structure Fn2DI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64, .f64] (.tup [.f64, .f64])

/-- Run a two-argument binary64 interval function: `(lo, hi)`. -/
def Fn2DI.run (f : Fn2DI) (x y : Binary64) : Binary64 × Binary64 :=
  let r := f.body.eval (.cons y (.cons x .nil))
  (r.1, r.2.1)

/-- Whether a run of a two-argument binary64 interval function fails. -/
def Fn2DI.fails (f : Fn2DI) (x y : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

end Mathri.IR
