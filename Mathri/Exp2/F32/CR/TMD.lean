/-
The one axiom of the correctly rounded binary32 `exp2`: the table-maker's dilemma, decided for every
binary32 input by `tools/tmd_exp2f.c` with MPFR.

For a finite binary32 `x` with `-150 < x < 128`, either `x` is listed in `exp2fHard` together with
the word of `RN(2^x)`, or every real within `b(x) = 3·2^-53·2^x` of `2^x` rounds the same way
(`b` is the error bound of the binary64 kernel, `Mathri.Exp2.e2Ker_spec`). Outside that range the
result is `+∞` or `+0` and needs no axiom.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp2f tools/tmd_exp2f.c -lmpfr -lgmp -lpthread
    ./tmd_exp2f | diff - <(sed -n '/^-- BEGIN exp2fHard/,/^-- END exp2fHard/p' Mathri/Exp2/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `2^x` lies too close to a rounding boundary, with the word of `RN(2^x)`. -/
def exp2fHard : List (Nat × Nat) := [
-- BEGIN exp2fHard
  (0x3a07857c, 0x3f800bbe),
  (0x3b429d37, 0x3f804385),
  (0xb52d1f9a, 0x3f7ffff8),
  (0xb8d3d026, 0x3f7ffb69),
  (0xbaec2b40, 0x3f7fae34),
  (0xbcf3a937, 0x3f7ac6b1)
-- END exp2fHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def exp2fB (x : ℝ) : ℝ := 3 / 2 ^ 53 * (2 : ℝ) ^ x

/-- The statement of the axiom, for a list of hard cases. The finite binary32 values in
`(-150, 128)` are exactly the words the tool enumerates. -/
def Exp2fTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 < val x → val x < 128 →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt ((2 : ℝ) ^ val x) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt ((2 : ℝ) ^ val x - exp2fB (val x)) =
        Model.roundAt fmt ((2 : ℝ) ^ val x + exp2fB (val x))

/-- **The axiom**, decided by `tools/tmd_exp2f.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.exp2f_tmd_proved` (`Mathri.Exp2.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom exp2f_tmd : Exp2fTMD exp2fHard

end Mathri.TMD
