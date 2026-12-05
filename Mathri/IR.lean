/-
MathriIR: the fixed, small program language whose programs are proved in Lean and printed as C.

A program is a typed de Bruijn term. Its meaning (`Exp.eval`) is given by FloatLib's executable
IEEE 754 operations on `Binary32` and by `BitVec 32` for words, and `Mathri.Emit.C` prints the
same term as C99. The node set is meant to stay fixed: adding a function, a polynomial or a table
adds programs, not nodes, so the trusted printer does not grow with the library.

What the printer must keep in step with `eval` (the C side of each node):

| node      | meaning here                         | C99 (`-ffp-contract=off`, `FLT_EVAL_METHOD == 0`) |
|-----------|--------------------------------------|---------------------------------------------------|
| `f32 w`   | the binary32 word `w`                | hexadecimal float literal of the same value       |
| `add` …   | IEEE 754 operation, nearest-even     | `+ - *` on `float`                                |
| `fma`     | IEEE 754 fusedMultiplyAdd            | hardware FMA builtin (gated, see `Emit.C`)        |
| `neg`     | IEEE 754 negate (sign flip)          | unary `-`                                         |
| `abs`     | IEEE 754 abs (sign clear)            | sign bit cleared through a union                  |
| `bits`    | the binary32 word                    | union read as `uint32_t`                          |
| `ofBits`  | the word read as binary32            | union read as `float`                             |
| `word w`  | the constant `w : BitVec n`          | an unsigned literal                               |
| `xor` …   | `BitVec n` operations, modulo `2^n`  | the same operators on `uint{n}_t`                 |
| `shl` …   | shift by a constant below `n`        | `<<`, `>>` on `uint{n}_t`                         |
| `ult`     | unsigned `<` on `BitVec n`           | `<` on `uint{n}_t`                                |
| `zext`    | `BitVec 32` to `BitVec 64`, zero-extended | a cast to `uint64_t`                         |
| `trunc`   | the low 32 bits of a `BitVec 64`     | a cast to `uint32_t`                              |
| `table`   | `ws[i mod #ws]`, `#ws` a power of two | a `static const` array indexed by `i & (#ws-1)` |
| `cvt`     | IEEE 754 convertFromInt, nearest-even, of the word read as a signed 64-bit integer | `(float)` of the `int64_t` with the same bits |
| `lt`      | IEEE 754 compareQuietLess            | `<` on `float`                                    |
| `ite`     | selection                            | `?:` (both arms are pure)                         |
| `let_`    | sharing                              | a `const` local                                   |
| `f64 w`   | the binary64 word `w`                | hexadecimal double literal of the same value      |
| `add64` … | IEEE 754 binary64 operation, nearest-even | `+ - *` on `double`                          |
| `ext`     | binary32 to binary64 (exact)         | `(double)` of the `float`                         |
| `rnd`     | binary64 to binary32, nearest-even   | `(float)` of the `double`                         |
| `bits64`  | the binary64 word                    | union read as `uint64_t`                          |
| `ofBits64`| the word read as binary64            | union read as `double`                            |
| `cvt64`   | convertFromInt to binary64, nearest-even, of the word read as a signed 64-bit integer | `(double)` of the `int64_t` with the same bits |
| `fma64`   | IEEE 754 binary64 fusedMultiplyAdd   | hardware FMA builtin (gated, see `Emit.C`)        |
| `neg64`   | IEEE 754 binary64 negate (sign flip) | unary `-` on `double`                             |
-/
import FloatLib

namespace Mathri.IR

open FloatLib.Floats

/-- Value types. The printer accepts words of 32 and 64 bits. -/
inductive Ty where
  | f32
  | f64
  | bv (n : Nat)
  | bool
  deriving DecidableEq, Repr

@[match_pattern] abbrev Ty.u32 : Ty := .bv 32
@[match_pattern] abbrev Ty.u64 : Ty := .bv 64

/-- The Lean meaning of a value type. -/
abbrev Ty.denote : Ty → Type
  | .f32 => Binary32
  | .f64 => Binary64
  | .bv n => BitVec n
  | .bool => Bool

/-- A typed de Bruijn index into a context. -/
inductive Var : List Ty → Ty → Type where
  | zero {Γ : List Ty} {t : Ty} : Var (t :: Γ) t
  | succ {Γ : List Ty} {s t : Ty} : Var Γ t → Var (s :: Γ) t

/-- Expressions of type `t` in context `Γ`. -/
inductive Exp : List Ty → Ty → Type where
  | var {Γ : List Ty} {t : Ty} : Var Γ t → Exp Γ t
  /-- A binary32 constant, given by its interchange word. -/
  | f32 {Γ : List Ty} (word : Nat) : Exp Γ .f32
  | word {Γ : List Ty} {n : Nat} (w : BitVec n) : Exp Γ (.bv n)
  | add {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  | sub {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
  | mul {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .f32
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
  /-- Shift left by a constant amount (the printer requires it below `n`). -/
  | shl {Γ : List Ty} {n : Nat} (a : Exp Γ (.bv n)) (s : Nat) : Exp Γ (.bv n)
  /-- Logical shift right by a constant amount (the printer requires it below `n`). -/
  | shr {Γ : List Ty} {n : Nat} (a : Exp Γ (.bv n)) (s : Nat) : Exp Γ (.bv n)
  | ult {Γ : List Ty} {n : Nat} (a b : Exp Γ (.bv n)) : Exp Γ .bool
  | zext {Γ : List Ty} (a : Exp Γ .u32) : Exp Γ .u64
  | trunc {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .u32
  /-- A constant table, indexed modulo its length (the printer requires a power of two). -/
  | table {Γ : List Ty} {n : Nat} (ws : List (BitVec n)) (i : Exp Γ .u32) : Exp Γ (.bv n)
  /-- The word as a signed 64-bit integer, rounded to binary32. -/
  | cvt {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .f32
  | lt {Γ : List Ty} (a b : Exp Γ .f32) : Exp Γ .bool
  | ite {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t
  | let_ {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (body : Exp (s :: Γ) t) : Exp Γ t
  /-- A binary64 constant, given by its interchange word. -/
  | f64 {Γ : List Ty} (word : Nat) : Exp Γ .f64
  | add64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  | sub64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
  | mul64 {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64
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

/-- An environment: one value for each type of the context. -/
inductive Env : List Ty → Type where
  | nil : Env []
  | cons {Γ : List Ty} {t : Ty} : t.denote → Env Γ → Env (t :: Γ)

def Env.get : {Γ : List Ty} → {t : Ty} → Env Γ → Var Γ t → t.denote
  | _, _, .cons v _, .zero => v
  | _, _, .cons _ e, .succ i => e.get i

/-- The meaning of an expression. Each case is one FloatLib or `BitVec` operation. -/
def Exp.evalP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} : Exp Γ t → Env Γ → t.denote
  | .var i, ρ => ρ.get i
  | .f32 w, _ => pool w
  | .word w, _ => w
  | .add a b, ρ => (a.evalP pool ρ : Binary32) + b.evalP pool ρ
  | .sub a b, ρ => (a.evalP pool ρ : Binary32) - b.evalP pool ρ
  | .mul a b, ρ => (a.evalP pool ρ : Binary32) * b.evalP pool ρ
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
  | .shl a s, ρ => a.evalP pool ρ <<< s
  | .shr a s, ρ => a.evalP pool ρ >>> s
  | .ult a b, ρ => decide ((a.evalP pool ρ).toNat < (b.evalP pool ρ).toNat)
  | .zext a, ρ => (a.evalP pool ρ : BitVec 32).setWidth 64
  | .trunc a, ρ => (a.evalP pool ρ : BitVec 64).setWidth 32
  | .table ws i, ρ => ws.getD ((i.evalP pool ρ : BitVec 32).toNat % ws.length) 0
  | .cvt a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.ExecDType.convertFromInt Formats.BinaryInterchange.FloatFormat.binary32
        (⟨a.evalP pool ρ⟩ : FloatLib.Numerics.Representations.FixedInt 64) .nearest)
  | .lt a b, ρ => decide ((a.evalP pool ρ : Binary32) < b.evalP pool ρ)
  | .ite c a b, ρ => if c.evalP pool ρ then a.evalP pool ρ else b.evalP pool ρ
  | .let_ e body, ρ => body.evalP pool (.cons (e.evalP pool ρ) ρ)
  | .f64 w, _ => (ExecFloat.Binary.ofNatBits w : Binary64)
  | .add64 a b, ρ => (a.evalP pool ρ : Binary64) + b.evalP pool ρ
  | .sub64 a b, ρ => (a.evalP pool ρ : Binary64) - b.evalP pool ρ
  | .mul64 a b, ρ => (a.evalP pool ρ : Binary64) * b.evalP pool ρ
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

/-- A function of one binary64 argument returning binary64: the shape of a `sin`. -/
structure Fn1D where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64] .f64

/-- Run a one-argument binary64 function. -/
def Fn1D.run (f : Fn1D) (x : Binary64) : Binary64 := f.body.eval (.cons x .nil)

end Mathri.IR
