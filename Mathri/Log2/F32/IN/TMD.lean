/-
The one axiom of `mathri_log2f_in`: the punctured table-maker's dilemma, decided for every binary32
input by `tools/tmd_log2f.c in` with MPFR (`tools/tmd_in.h`).

For a finite binary32 `x > 0`, either `x` is listed in `log2fInHard` together with the words of
`RD(log2 x)` and `RU(log2 x)`, or no binary32 other than `log2 x` itself lies within b(x) = c·2^-53·|log2 x| (c = 8 near 1, else 2) of
`log2 x` (`b` is the error bound of the binary64 kernel, as for `mathri_log2f_cr`,
`Mathri.TMD.log2f_tmd`). The list is empty.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_log2f tools/tmd_log2f.c -lmpfr -lgmp -lpthread
    ./tmd_log2f in | diff - <(sed -n '/^-- BEGIN log2fInHard/,/^-- END log2fInHard/p' Mathri/Log2/F32/IN/TMD.lean)
-/
import Mathri.Log2.F32.CR.TMD
import Mathri.F32.Interval

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs with a binary32 other than `log2 x` within `b` of `log2 x`, with the words of the ends. -/
def log2fInHard : List (Nat × Nat × Nat) := [
-- BEGIN log2fInHard
-- END log2fInHard
]

/-- The statement of the axiom, for a list of hard cases. -/
def Log2fInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.logb 2 (val x))
    | none => ∀ y : Binary32, Fin32 y → |val y - Real.logb 2 (val x)| ≤ log2fB (val x) → val y = Real.logb 2 (val x)

/-- **The axiom**, decided by `tools/tmd_log2f.c in`. Its statement is also proved, in the kernel, by
`Mathri.TMD.log2f_in_tmd_proved` (`Mathri.Log2.F32.IN.TMDProof`, in the optional target `MathriTMD`). -/
axiom log2f_in_tmd : Log2fInTMD log2fInHard

end Mathri.TMD
