/-
The one axiom of the correctly rounded binary32 `exp`: the table-maker's dilemma, decided for every
binary32 input by `tools/tmd_expf.c` with MPFR.

For a finite binary32 `x` with `-150·log 2 < x < 128·log 2`, either `x` is listed in `expfHard`
together with the word of `RN(e^x)`, or every real within `b(x) = 13·2^-55·e^x` of `e^x` rounds the
same way (`b` bounds the error of the binary64 kernel, `Mathri.Exp.efKer_spec`). Outside that range
the result is `+∞` or `+0` and needs no axiom.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_expf tools/tmd_expf.c -lmpfr -lgmp -lpthread
    ./tmd_expf | diff - <(sed -n '/^-- BEGIN expfHard/,/^-- END expfHard/p' Mathri/Exp/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `e^x` lies too close to a rounding boundary, with the word of `RN(e^x)`. -/
def expfHard : List (Nat × Nat) := [
-- BEGIN expfHard
  (0xbbf0edf1, 0x3f7e1fe9),
  (0xc16912cd, 0x34fd331b)
-- END expfHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def expfB (x : ℝ) : ℝ := 13 / 2 ^ 55 * Real.exp x

/-- The statement of the axiom, for a list of hard cases. The finite binary32 values in
`(-150·log 2, 128·log 2)` are exactly the words the tool enumerates. -/
def ExpfTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 * Real.log 2 < val x → val x < 128 * Real.log 2 →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.exp (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.exp (val x) - expfB (val x)) =
        Model.roundAt fmt (Real.exp (val x) + expfB (val x))

/-- **The axiom**, decided by `tools/tmd_expf.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.expf_tmd_proved` (`Mathri.Exp.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom expf_tmd : ExpfTMD expfHard

end Mathri.TMD
