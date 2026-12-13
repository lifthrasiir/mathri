/-
The one axiom of the correctly rounded binary32 `log`: the table-maker's dilemma, decided for every
positive finite binary32 input by `tools/tmd_logf.c` with MPFR.

For a finite binary32 `x > 0`, either `x` is listed in `logfHard` together with the word of
`RN(log x)`, or every real within `b(x) = c·2^-53·|log x|` of `log x` rounds the same way, with
`c = 9` when `|x - 1| < 1/32` and `c = 4` otherwise (`b` bounds the error of the binary64 kernel,
`Mathri.Log.lfMain`). The other inputs give `-∞`, `+∞` or NaN and need no axiom. With these
margins 27 inputs are hard.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_logf tools/tmd_logf.c -lmpfr -lgmp -lpthread
    ./tmd_logf | diff - <(sed -n '/^-- BEGIN logfHard/,/^-- END logfHard/p' Mathri/Log/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `log x` lies too close to a rounding boundary, with the word of `RN(log x)`. -/
def logfHard : List (Nat × Nat) := [
-- BEGIN logfHard
  (0x0dc8bba4, 0xc289bac4),
  (0x111c87f8, 0xc28085df),
  (0x1a8446cb, 0xc24d0a45),
  (0x1f116ab8, 0xc233b53e),
  (0x28e3fa26, 0xc1fa75e0),
  (0x29e6126b, 0xc1ef4c02),
  (0x29fd22f8, 0xc1ee8859),
  (0x2c4c24b7, 0xc1d48710),
  (0x2e492984, 0xc1be76ee),
  (0x38dcbe38, 0xc1128ba4),
  (0x3bf86ef0, 0xc09c399e),
  (0x3c413d3a, 0xc08e158f),
  (0x41178feb, 0x400fe5e7),
  (0x464d5b2b, 0x4117bcf1),
  (0x4665a9a6, 0x41198725),
  (0x4c5d65a5, 0x418f034b),
  (0x4d604ebe, 0x419a352c),
  (0x4e85f412, 0x41a6b811),
  (0x54af989d, 0x41eb6d3c),
  (0x5ee8984e, 0x422e4a21),
  (0x62b467ba, 0x42437434),
  (0x65d890d3, 0x4254d1f9),
  (0x66a8c860, 0x42595e46),
  (0x66abbd63, 0x4259700e),
  (0x6d1f23eb, 0x427d2d35),
  (0x6f31a8ec, 0x42845a89),
  (0x79e7ec37, 0x42a1ffb7)
-- END logfHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def logfB (x : ℝ) : ℝ :=
  (if |x - 1| < 1 / 32 then 9 else 4) / 2 ^ 53 * |Real.log x|

/-- The statement of the axiom, for a list of hard cases. The positive finite binary32 values are
exactly the words the tool enumerates. -/
def LogfTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.log (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.log (val x) - logfB (val x)) =
        Model.roundAt fmt (Real.log (val x) + logfB (val x))

/-- **The axiom**, decided by `tools/tmd_logf.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.logf_tmd_proved` (`Mathri.Log.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom logf_tmd : LogfTMD logfHard

end Mathri.TMD
