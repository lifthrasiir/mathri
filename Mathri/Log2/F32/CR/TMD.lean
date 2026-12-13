/-
The one axiom of the correctly rounded binary32 `log2`: the table-maker's dilemma, decided for every
positive finite binary32 input by `tools/tmd_log2f.c` with MPFR.

For a finite binary32 `x > 0`, either `x` is listed in `log2fHard` together with the word of
`RN(log2 x)`, or every real within `b(x) = c·2^-53·|log2 x|` of `log2 x` rounds the same way, with
`c = 8` when `|x - 1| < 1/32` and `c = 2` otherwise (`b` bounds the error of the binary64 kernel,
`Mathri.Log2.l2Ker_spec`). The other inputs give `-∞`, `+∞` or NaN and need no axiom. With these
margins no input is hard: the list is empty.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_log2f tools/tmd_log2f.c -lmpfr -lgmp -lpthread
    ./tmd_log2f | diff - <(sed -n '/^-- BEGIN log2fHard/,/^-- END log2fHard/p' Mathri/Log2/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `log2 x` lies too close to a rounding boundary, with the word of
`RN(log2 x)`. -/
def log2fHard : List (Nat × Nat) := [
-- BEGIN log2fHard
-- END log2fHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def log2fB (x : ℝ) : ℝ :=
  (if |x - 1| < 1 / 32 then 8 else 2) / 2 ^ 53 * |Real.logb 2 x|

/-- The statement of the axiom, for a list of hard cases. The positive finite binary32 values are
exactly the words the tool enumerates. -/
def Log2fTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.logb 2 (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.logb 2 (val x) - log2fB (val x)) =
        Model.roundAt fmt (Real.logb 2 (val x) + log2fB (val x))

/-- **The axiom**, decided by `tools/tmd_log2f.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.log2f_tmd_proved` (`Mathri.Log2.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom log2f_tmd : Log2fTMD log2fHard

end Mathri.TMD
