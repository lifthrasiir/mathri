/-
Differential test of the C printer, binary64: `Fn1D.run` (FloatLib's executable binary64 semantics)
of every certified binary64 function on a deterministic sample of words, one `name input output`
line each. `tests/diff_sin64.c` prints the same lines from the generated C; the two outputs must be
identical.

Usage: lake env lean --run tests/DiffEval64.lean COUNT [COUNT_CR [nofma | all] [NAME...]]

The correctly rounded functions take `COUNT_CR` words (default `COUNT`): their accurate path is
thousands of word operations, slow in the interpreter. With `nofma`, the functions as a target
without FMA has them (`Mathri.NoFma`). With names, only those functions.
-/
import Mathri.Registry
import Mathri.Registry.NoFma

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

def hex16 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (16 - s.length) ++ s

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let ncr := (args[1]? >>= String.toNat?).getD n
  let fs := if args[2]? == some "nofma" then
      Mathri.Registry.all64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forSin64 c)
          (·.fn.body.hasFma)).map (·.fn, n)) ++
        Mathri.Registry.allCR64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forSin64CR c)
          (·.fn.body.hasFma)).map (·.fn, ncr)) ++
        Mathri.Registry.allCos64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forCos64 c)
          (·.fn.body.hasFma)).map (·.fn, n)) ++
        Mathri.Registry.allCosCR64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forCos64CR c)
          (·.fn.body.hasFma)).map (·.fn, ncr)) ++
        Mathri.Registry.allTan64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forTan64 c)
          (·.fn.body.hasFma)).map (·.fn, n)) ++
        Mathri.Registry.allTanCR64.filterMap (fun c => (Mathri.NoFma.pick c (Mathri.NoFma.forTan64CR c)
          (·.fn.body.hasFma)).map (·.fn, ncr))
    else Mathri.Registry.all64.map (fun c => (c.fn, n)) ++ Mathri.Registry.allCR64.map (fun c => (c.fn, ncr)) ++
      Mathri.Registry.allCos64.map (fun c => (c.fn, n)) ++ Mathri.Registry.allCosCR64.map (fun c => (c.fn, ncr)) ++
      Mathri.Registry.allTan64.map (fun c => (c.fn, n)) ++ Mathri.Registry.allTanCR64.map (fun c => (c.fn, ncr)) ++
      Mathri.Registry.allPi64.map (fun c => (c.fn, if c.p.isNone then ncr else n)) ++
      Mathri.Registry.allExp2.map (fun c => (c.fn, n)) ++ Mathri.Registry.allExp2CR.map (fun c => (c.fn, ncr)) ++
      Mathri.Registry.allExp.map (fun c => (c.fn, n)) ++ Mathri.Registry.allExpCR.map (fun c => (c.fn, ncr)) ++
      Mathri.Registry.allLog2.map (fun c => (c.fn, n)) ++ Mathri.Registry.allLog2CR.map (fun c => (c.fn, ncr))
  let names := args.drop 3
  for (f, k) in fs do
    if !names.isEmpty && !names.contains f.name then continue
    for w in sample k do
      let y := f.run (ExecFloat.Binary.ofNatBits w)
      IO.println s!"{f.name} {hex16 w} {hex16 (ExecFloat.Binary.toNatBits y)}"
