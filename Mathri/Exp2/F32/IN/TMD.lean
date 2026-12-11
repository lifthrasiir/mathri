/-
The one axiom of `mathri_exp2f_in`: the punctured table-maker's dilemma, decided for every binary32
input by `tools/tmd_exp2f.c in` with MPFR (`tools/tmd_in.h`).

For a finite binary32 `x` with `-150 < x < 128` and `|x| ≥ 2^-24`, either `x` is listed in
`exp2fInHard` together with the words of `RD(2^x)` and `RU(2^x)`, or no binary32 other than `2^x`
itself lies within `b(x) = 3·2^-53·2^x` of `2^x` (`b` is the error bound of the binary64 kernel, as for
`mathri_exp2f_cr`, `Mathri.TMD.exp2f_tmd`). Below `2^-24`, `2^x` lies within `b` of `1` and the
program takes its own path; outside the range the result is beyond the finite binary32 values.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp2f tools/tmd_exp2f.c -lmpfr -lgmp -lpthread
    ./tmd_exp2f in | diff - <(sed -n '/^-- BEGIN exp2fInHard/,/^-- END exp2fInHard/p' Mathri/Exp2/F32/IN/TMD.lean)
-/
import Mathri.Exp2.F32.CR.TMD
import Mathri.F32.Interval

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs with a binary32 other than `2^x` within `b` of `2^x`, with the words of the ends. -/
def exp2fInHard : List (Nat × Nat × Nat) := [
-- BEGIN exp2fInHard
  (0xb50a7fae, 0x3f7ffff9, 0x3f7ffffa),
  (0xb6a477af, 0x3f7fffc7, 0x3f7fffc8)
-- END exp2fInHard
]

/-- The statement of the axiom, for a list of hard cases. -/
def Exp2fInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 < val x → val x < 128 → 2 ^ (-24 : ℤ) ≤ |val x| →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) ((2 : ℝ) ^ val x)
    | none => ∀ y : Binary32, Fin32 y → |val y - (2 : ℝ) ^ val x| ≤ exp2fB (val x) → val y = (2 : ℝ) ^ val x

/-- **The axiom**, decided by `tools/tmd_exp2f.c in`. Its statement is also proved, in the kernel, by
`Mathri.TMD.exp2f_in_tmd_proved` (`Mathri.Exp2.F32.IN.TMDProof`, in the optional target `MathriTMD`). -/
axiom exp2f_in_tmd : Exp2fInTMD exp2fInHard

end Mathri.TMD
