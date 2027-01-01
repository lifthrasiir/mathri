/-
The one axiom of `mathri_logf_in`: the strict table-maker's dilemma, decided for every binary32
input by `tools/tmd/tmd_logf.c in` with MPFR (`tools/tmd/tmd_in.h`).

For a finite binary32 `x > 0`, either `x` is listed in `logfInHard` together with the words of
`RD(log x)` and `RU(log x)`, which differ only when `log x` is no binary32, or no binary32 at all
lies within b(x) = c·2^-53·|log x| (c = 9 near 1, else 4) of `log x` (`b` is the error bound of the
binary64 kernel, `logfB`). The list is 18 long: 17 inputs
near a binary32, and `1`, where `log x = 0`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_logf tools/tmd/tmd_logf.c -lmpfr -lgmp -lpthread
    ./tmd_logf in | diff - <(sed -n '/^-- BEGIN logfInHard/,/^-- END logfInHard/p' Mathri/Log/F32/IN/TMD.lean)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The error bound of the binary64 kernel (`Mathri.Log.F32.Spec`), the half-width `b(x)` of the
axiom. -/
noncomputable def logfB (x : ℝ) : ℝ :=
  (if |x - 1| < 1 / 32 then 9 else 4) / 2 ^ 53 * |Real.log x|

/-- The inputs with a binary32 other than `log x` within `b` of `log x`, with the words of the ends. -/
def logfInHard : List (Nat × Nat × Nat) := [
-- BEGIN logfInHard
  (0x01d5abc5, 0xc2aae02d, 0xc2aae02c),
  (0x0212e5b3, 0xc2aa3d22, 0xc2aa3d21),
  (0x13cfa209, 0xc2720d87, 0xc2720d86),
  (0x166e30c7, 0xc263a406, 0xc263a405),
  (0x1b7679ff, 0xc247c72d, 0xc247c72c),
  (0x1e88452d, 0xc236bd8c, 0xc236bd8b),
  (0x22c096e2, 0xc21f2d10, 0xc21f2d0f),
  (0x277a8e47, 0xc2052b95, 0xc2052b94),
  (0x2a1bdf74, 0xc1ecddd6, 0xc1ecddd5),
  (0x3f800000, 0x00000000, 0x00000000),
  (0x4d003f2c, 0x4195bc35, 0x4195bc36),
  (0x500ffb03, 0x41b7ee9a, 0x41b7ee9b),
  (0x58f19e31, 0x420d2bb5, 0x420d2bb6),
  (0x5cd69e88, 0x4222e0a3, 0x4222e0a4),
  (0x6377a05a, 0x42477e4d, 0x42477e4e),
  (0x665e7ca6, 0x4257b360, 0x4257b361),
  (0x68318803, 0x4261e35d, 0x4261e35e),
  (0x7a17f30a, 0x42a28a1b, 0x42a28a1c)
-- END logfInHard
]

/-- The statement of the axiom, for a list of hard cases. -/
def LogfInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.log (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ Real.log (val x))
    | none => ∀ y : Binary32, Fin32 y → logfB (val x) < |val y - Real.log (val x)|

/-- **The axiom**, decided by `tools/tmd/tmd_logf.c in`. Its statement is also proved, in the kernel, by
`Mathri.TMD.logf_in_tmd_proved` (`Mathri.Log.F32.IN.TMDProof`, in the optional target `MathriTMD`). -/
axiom logf_in_tmd : LogfInTMD logfInHard

end Mathri.TMD
