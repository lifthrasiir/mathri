/-
Differential test of the C printer, binary64: `Fn1D.run` (FloatLib's executable binary64 semantics)
of every certified binary64 function on a deterministic sample of words, one `name input output`
line each. `tests/diff_sin64.c` prints the same lines from the generated C; the two outputs must be
identical.

Usage: .lake/build/bin/diff-eval64 COUNT [COUNT_CR [nofma | all] [NAME...]]

The correctly rounded functions take `COUNT_CR` words (default `COUNT`): their accurate path is
thousands of word operations, slow in FloatLib's semantics. With `nofma`, the functions as a target
without FMA has them (`Mathri.Registry.progs64`). With names, only those functions.

The interval versions of one binary64 argument (`Mathri.Registry.inFams`) come last, with
`COUNT_CR` words, their lines ending with `lo` and `hi`; `tests/diff_sin64.c` prints them with
`-DMATHRI_TEST_IN`.
-/
import Mathri.Registry
import Mathri.Emit.C

open FloatLib.Floats

/-- The special words: zeros, infinities, a NaN, the smallest subnormal, the largest double, the
branch borders, π/2 and π. -/
def fixed : Array Nat := #[0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000,
  0xfff0000000000000, 0x7ff8000000000000, 0x0000000000000001, 0x7fefffffffffffff,
  0x3e4fffffffffffff, 0x3e50000000000000, 0x41cfffffffffffff, 0x41d0000000000000,
  0x3ff921fb54442d18, 0x400921fb54442d18, 0x7506ac5b262ca1ff]

/-- The sample: the special words, then a 64-bit LCG; a third of the words as they are, a third
with `|x|` in `[2^-30, 2^30)`, a third in `[2^-3, 4)`. -/
def sample (n : Nat) : Array Nat := Id.run do
  let mut out := fixed
  let mut s : Nat := 12345
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let w := s
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let m := w &&& 0x800fffffffffffff
    let e := w >>> 52 &&& 0x7ff
    out := out.push <| match s >>> 32 % 3 with
      | 0 => w
      | 1 => m ||| (993 + e % 60) <<< 52
      | _ => m ||| (1020 + e % 5) <<< 52
  return out

/-- The interval programs of one binary64 argument. -/
def asFn1DI : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn1DI
  | _, .f64, f => some f
  | _, .f32, _ | _, .f32x2, _ | _, .f64x2, _ => none
  | _, .f32n, _ | _, .f64n, _ => none

/-- The program of an interval version: with FMA, or its FMA-free variant if it has one. -/
def inProg (fma : Bool) (φ : Mathri.Registry.InFam) : φ.Fn :=
  if fma then φ.impl.fn else (φ.impl.nf.map (·.fn)).getD φ.impl.fn

def hex16 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (16 - s.length) ++ s

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let ncr := (args[1]? >>= String.toNat?).getD n
  let fs := (Mathri.Registry.progs64 (args[2]? != some "nofma")).map fun (f, a) =>
    (f, if a == Mathri.Acc.cr then ncr else n)
  let names := args.drop 3
  for (f, k) in fs do
    if !names.isEmpty && !names.contains f.name then continue
    for w in sample k do
      let y := f.run (ExecFloat.Binary.ofNatBits w)
      IO.println s!"{Mathri.Emit.implName f.name} {hex16 w} {hex16 (ExecFloat.Binary.toNatBits y)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn1DI φ.F.progs (inProg (args[2]? != some "nofma") φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for w in sample ncr do
      let y := f.run (ExecFloat.Binary.ofNatBits w)
      IO.println s!"{Mathri.Emit.implName f.name} {hex16 w} {hex16 (ExecFloat.Binary.toNatBits y.1)} {hex16 (ExecFloat.Binary.toNatBits y.2)}"
