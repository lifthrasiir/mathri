/-
The binary32 natural logarithm as a MathriIR program, and its Lean model.

It is the binary32 `log2` (`Mathri.Log2.F32.Fn`) with one binary64 multiplication more: the kernel
`y2 ≈ log2 x` of `log2f`, then

    y = y2·LN2                                      LN2 = RN(log 2), the binary64 nearest

rounded once to binary32, inside the same shell (`Mathri.Log2.l2Shell`): `±0` give `-∞`, `+∞` gives
`+∞`, the rest NaN. It uses no FMA, and it is the same program on every target.
-/
module

public import Mathri.Log2.F32.Fn

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The word of `RN(log 2)`. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef

/-- The binary64 kernel: `log2f`'s, times `RN(log 2)`. -/
def lfKerF (W : L2Words) (x : Binary32) : Binary64 := l2KerF W x * f64w wLn2

/-- The kernel, in the context `[ux, x]`. -/
def lfKerIR (W : L2Words) : Exp [.u32, .f32] .f64 := .mul64 (l2KerIR W) (.f64 wLn2)

theorem lfKerIR_eval (W : L2Words) (ux : BitVec 32) (x : Binary32) :
    (lfKerIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lfKerF W x := by
  simp only [lfKerIR, lfKerF, Exp.evalP, l2KerIR_eval]

/-- The whole function, with the exceptions `ex`. -/
abbrev lfF (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  l2Shell (lfKerF W) ex

/-- The function an instance names. -/
def lfFn (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, l2ShellIR (lfKerIR W) ex H⟩

theorem lfFn_run (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (lfFn W ex name H).run x = lfF W ex x :=
  l2ShellIR_run (lfKerIR_eval W) ex H x

end Mathri.Log
