/-
Differential test of the C printer for the functions of two arguments: `Fn2.run` and `Fn2D.run`
(FloatLib's executable semantics) of every such certified function, binary32 then binary64, on a
deterministic sample of pairs, one `name x y output` line each. `tests/diff2.c` prints the same lines
from the generated C; the two outputs must be identical.

Usage: .lake/build/bin/diff-eval2 COUNT [nofma | all] [NAME...]
With `nofma`, the programs as a target without FMA has them (`Mathri.Registry.progs32x2`,
`progs64x2`); with names, only those programs. Each line names the program by its C name (`Mathri.Emit.implName`).
The interval versions (`Mathri.Registry.inFams`) come after the binary32 programs, their lines ending
with `lo` and `hi`. The programs of a float or double and a `long long` (`pown`,
`Mathri.Registry.progs32n`, `progs64n`) come last, on the pairs of `sampleN`.
-/
import Mathri.Registry
import Mathri.Emit.C

open FloatLib.Floats

/-- The sample of `k`-word pairs (`k = 1`: binary32, `k = 2`: binary64): every pair of special
words, then an LCG over pairs of words, `k` 32-bit steps each (high half first). -/
def sample (k n : Nat) (fixed : Array Nat) (exp : Nat) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for a in fixed do
    for b in fixed do
      out := out.push (a, b)
  let mut s : Nat := 12345
  let all := 2 ^ (32 * k) - 1
  for _ in [0:n] do
    let mut w := 0
    for _ in [0:k] do
      s := (s * 1103515245 + 12345) % 2 ^ 32
      w := w * 2 ^ 32 + s
    let mut v := 0
    for _ in [0:k] do
      s := (s * 1103515245 + 12345) % 2 ^ 32
      v := v * 2 ^ 32 + s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    -- half of the pairs with the same exponent
    out := out.push (w, if s % 2 = 0 then v else (w &&& exp) ||| (v &&& (all ^^^ exp)))
  return out

/-- The interval programs of two binary32 arguments. -/
def asFn2I : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn2I
  | _, .f32x2, f => some f
  | _, .f32, _ | _, .f64x2, _ => none
  | _, .f64, _ => none
  | _, .f32n, _ | _, .f64n, _ => none

/-- The interval programs of two binary64 arguments. -/
def asFn2DI : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn2DI
  | _, .f64x2, f => some f
  | _, .f32, _ | _, .f32x2, _ => none
  | _, .f64, _ => none
  | _, .f32n, _ | _, .f64n, _ => none

/-- The interval programs of a binary32 and an integer (`pownf_in`). -/
def asFn2NI : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn2NI
  | _, .f32n, f => some f
  | _, .f32, _ | _, .f32x2, _ | _, .f64, _ | _, .f64x2, _ | _, .f64n, _ => none

/-- The interval programs of a binary64 and an integer (`pown_in`). -/
def asFn2NDI : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn2NDI
  | _, .f64n, f => some f
  | _, .f32, _ | _, .f32x2, _ | _, .f64, _ | _, .f64x2, _ | _, .f32n, _ => none

/-- The program of an interval version: with FMA, or its FMA-free variant if it has one. -/
def inProg (fma : Bool) (φ : Mathri.Registry.InFam) : φ.Fn :=
  if fma then φ.impl.fn else (φ.impl.nf.map (·.fn)).getD φ.impl.fn

/-- The integers paired with every special word in `sampleN`, as words. -/
def fixedN : Array Nat := #[0, 1, 2 ^ 64 - 1, 2, 2 ^ 64 - 2, 3, 2 ^ 64 - 3, 0x1000001,
  0x20000000000001, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000]

/-- The pairs of `k`-word `x` and 64-bit `n` as `tests/diff2.c` makes them with `MATHRI_TEST_INT`:
every special word with every integer of `fixedN`, then `x` from the LCG and `n` of 64 random bits,
of 32 (sign-extended), or in `[-300, 300]`. -/
def sampleN (k n : Nat) (fixed : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for a in fixed do
    for b in fixedN do
      out := out.push (a, b)
  let mut s : Nat := 12345
  for _ in [0:n] do
    let mut w := 0
    for _ in [0:k] do
      s := (s * 1103515245 + 12345) % 2 ^ 32
      w := w * 2 ^ 32 + s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let hi := s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let lo := s
    let v := hi * 2 ^ 32 + lo
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let v := match s % 4 with
      | 0 => v
      | 1 => if lo < 2 ^ 31 then lo else 2 ^ 64 - 2 ^ 32 + lo
      | _ => (v % 601 + 2 ^ 64 - 300) % 2 ^ 64
    out := out.push (w, v)
  return out

def hex (d n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (d - s.length) ++ s

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let names := args.drop 2
  let fma := args[1]? != some "nofma"
  let s32 := sample 1 n #[0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x007FFFFF, 0x3F800000, 0x7F7FFFFF] 0x7F800000
  for (f, _) in Mathri.Registry.progs32x2 fma do
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in s32 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits v)
      IO.println
        s!"{Mathri.Emit.implName f.name} {hex 8 w} {hex 8 v} {hex 8 (ExecFloat.Binary.toNatBits z)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn2I φ.F.progs (inProg fma φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in s32 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits v)
      IO.println s!"{Mathri.Emit.implName f.name} {hex 8 w} {hex 8 v} {hex 8 (ExecFloat.Binary.toNatBits z.1)} {hex 8 (ExecFloat.Binary.toNatBits z.2)}"
  let s64 := sample 2 n #[0x0000000000000000, 0x8000000000000000, 0x7FF0000000000000,
    0xFFF0000000000000, 0x7FF8000000000000, 0x0000000000000001, 0x000FFFFFFFFFFFFF,
    0x3FF0000000000000, 0x7FEFFFFFFFFFFFFF] 0x7FF0000000000000
  for (f, _) in Mathri.Registry.progs64x2 fma do
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in s64 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits v)
      IO.println
        s!"{Mathri.Emit.implName f.name} {hex 16 w} {hex 16 v} {hex 16 (ExecFloat.Binary.toNatBits z)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn2DI φ.F.progs (inProg fma φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in s64 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits v)
      IO.println s!"{Mathri.Emit.implName f.name} {hex 16 w} {hex 16 v} {hex 16 (ExecFloat.Binary.toNatBits z.1)} {hex 16 (ExecFloat.Binary.toNatBits z.2)}"
  let fx32 : Array Nat := #[0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x007FFFFF, 0x3F800000, 0x7F7FFFFF]
  for (f, _) in Mathri.Registry.progs32n fma do
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in sampleN 1 n fx32 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 v)
      IO.println
        s!"{Mathri.Emit.implName f.name} {hex 8 w} {hex 16 v} {hex 8 (ExecFloat.Binary.toNatBits z)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn2NI φ.F.progs (inProg fma φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in sampleN 1 n fx32 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 v)
      IO.println s!"{Mathri.Emit.implName f.name} {hex 8 w} {hex 16 v} {hex 8 (ExecFloat.Binary.toNatBits z.1)} {hex 8 (ExecFloat.Binary.toNatBits z.2)}"
  let fx64 : Array Nat := #[0x0000000000000000, 0x8000000000000000, 0x7FF0000000000000,
    0xFFF0000000000000, 0x7FF8000000000000, 0x0000000000000001, 0x000FFFFFFFFFFFFF,
    0x3FF0000000000000, 0x7FEFFFFFFFFFFFFF]
  for (f, _) in Mathri.Registry.progs64n fma do
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in sampleN 2 n fx64 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 v)
      IO.println
        s!"{Mathri.Emit.implName f.name} {hex 16 w} {hex 16 v} {hex 16 (ExecFloat.Binary.toNatBits z)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn2NDI φ.F.progs (inProg fma φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in sampleN 2 n fx64 do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 v)
      IO.println s!"{Mathri.Emit.implName f.name} {hex 16 w} {hex 16 v} {hex 16 (ExecFloat.Binary.toNatBits z.1)} {hex 16 (ExecFloat.Binary.toNatBits z.2)}"
