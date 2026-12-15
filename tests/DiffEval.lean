/-
Differential test of the C printer: `Fn1.run` (FloatLib's executable binary32 semantics) of every
certified function on a deterministic sample of words, one `name input output` line each. `tests/diff_sinf.c` prints
the same lines from the generated C; the two outputs must be identical.

The interval versions of one argument (`Mathri.Registry.inFams`) come last, their lines ending with
`lo` and `hi`.

Usage: .lake/build/bin/diff-eval COUNT [nofma | all] [NAME...]
With `nofma`, the programs as a target without FMA has them (`Mathri.Registry.progs32`); with names,
only those programs. Each line names the program by its C name (`Mathri.Emit.implName`).
-/
import Mathri.Registry
import Mathri.Emit.C

open FloatLib.Floats

/-- The sample: special words, then an LCG over all 32-bit words. -/
def sample (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x39800000, 0x397FFFFF, 0x43800000, 0x43800001, 0x40490FDB, 0x3FC90FDB, 0x4B400000]
  let mut s : Nat := 12345
  for _ in [0:n] do
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let w := s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    -- half of the sample inside |x| <= 256
    out := out.push (if s % 2 = 0 then w else w % 0x43800001 ||| (w &&& 0x80000000))
  return out

/-- The interval programs of one binary32 argument. -/
def asFn1I : {Fn : Type} → Mathri.InKind Fn → Fn → Option Mathri.IR.Fn1I
  | _, .f32, f => some f
  | _, .f32x2, _ | _, .f64x2, _ => none
  | _, .f64, _ => none
  | _, .f32n, _ | _, .f64n, _ => none

/-- The program of an interval version: with FMA, or its FMA-free variant if it has one. -/
def inProg (fma : Bool) (φ : Mathri.Registry.InFam) : φ.Fn :=
  if fma then φ.impl.fn else (φ.impl.nf.map (·.fn)).getD φ.impl.fn

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let names := args.drop 2
  for (f, _) in Mathri.Registry.progs32 (args[1]? != some "nofma") do
    if !names.isEmpty && !names.contains f.name then continue
    for w in sample n do
      let y := f.run (ExecFloat.Binary.ofNatBits w)
      IO.println s!"{Mathri.Emit.implName f.name} {hex8 w} {hex8 (ExecFloat.Binary.toNatBits y)}"
  for φ in Mathri.Registry.inFams do
    let some f := asFn1I φ.F.progs (inProg (args[1]? != some "nofma") φ) | continue
    if !names.isEmpty && !names.contains f.name then continue
    for w in sample n do
      let y := f.run (ExecFloat.Binary.ofNatBits w)
      IO.println s!"{Mathri.Emit.implName f.name} {hex8 w} {hex8 (ExecFloat.Binary.toNatBits y.1)} {hex8 (ExecFloat.Binary.toNatBits y.2)}"
