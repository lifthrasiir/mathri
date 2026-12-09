/-
Differential test of the C printer for the functions of two binary32 arguments: `Fn2.run`
(FloatLib's executable semantics) of every such certified function on a deterministic sample of
pairs, one `name x y output` line each. `tests/diff2.c` prints the same lines from the generated C;
the two outputs must be identical.

Usage: lake env lean --run tests/DiffEval2.lean COUNT [nofma | all] [NAME...]
With `nofma`, the programs as a target without FMA has them (`Mathri.Registry.progs32x2`); with
names, only those programs. Each line names the program by its C name (`Mathri.Emit.implName`).
-/
import Mathri.Registry
import Mathri.Emit.C

open FloatLib.Floats

/-- The sample: every pair of special words, then an LCG over pairs of 32-bit words. -/
def sample (n : Nat) : Array (Nat × Nat) := Id.run do
  let fixed : Array Nat := #[0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x007FFFFF, 0x3F800000, 0x7F7FFFFF]
  let mut out : Array (Nat × Nat) := #[]
  for a in fixed do
    for b in fixed do
      out := out.push (a, b)
  let mut s : Nat := 12345
  for _ in [0:n] do
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let w := s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    let v := s
    s := (s * 1103515245 + 12345) % 2 ^ 32
    -- half of the pairs with the same exponent
    out := out.push (w, if s % 2 = 0 then v else (w &&& 0x7F800000) ||| (v &&& 0x807FFFFF))
  return out

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let names := args.drop 2
  for (f, _) in Mathri.Registry.progs32x2 (args[1]? != some "nofma") do
    if !names.isEmpty && !names.contains f.name then continue
    for (w, v) in sample n do
      let z := f.run (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits v)
      IO.println
        s!"{Mathri.Emit.implName f.name} {hex8 w} {hex8 v} {hex8 (ExecFloat.Binary.toNatBits z)}"
