/-
The axioms of the correctly rounded binary32 `sinh`, `cosh` and `tanh`: the table-maker's dilemma,
decided for every binary32 input the programs round by `tools/tmd/tmd_sinhf.c` with MPFR.

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the word
of `RN(F)`, or every real within `b(F) = c·2^-53·|F|` of `F` rounds the same way, where `c` bounds
the error of the binary64 kernel (`Mathri.Sinh.sinhKer_spec`, `coshKer_spec`, `tanhKer_spec`):
`28` for `sinh`, `6` for `cosh`, `36` for `tanh`. The enumerated words are those of `x ≥ +0` (the
programs work on `|x|`):
- `sinh`, `cosh`: `0 … 0x42b2d4fc`, below the overflow threshold;
- `tanh`: `0 … 0x411fffff`, below `10`.

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_sinhf tools/tmd/tmd_sinhf.c -lmpfr -lgmp -lpthread
    for f in sinh cosh tanh; do
      ./tmd_sinhf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
        Mathri/Sinh/F32/CR/TMD.lean)
    done
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of an axiom, for a margin `c·2^-53·|F|`, a function `g`, the enumerated words
`dom` and a list of hard cases. -/
def HypTMD (c : ℝ) (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (g (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (g (val x) - c / 2 ^ 53 * |g (val x)|) =
        Model.roundAt fmt (g (val x) + c / 2 ^ 53 * |g (val x)|)

/-- The inputs whose `sinh x` lies too close to a rounding boundary, with the word of
`RN(sinh x)`. -/
def sinhfHard : List (Nat × Nat) := [
-- BEGIN sinhfHard
  (0x39e89768, 0x39e89768),
  (0x3a1285ff, 0x3a1285ff),
  (0x3b36aa1f, 0x3b36aa2f),
  (0x3c46f746, 0x3c46f887),
  (0x3d09c4d8, 0x3d09cb7f),
  (0x3d7304b4, 0x3d732935),
  (0x3e9eafac, 0x3ea13d2e),
  (0x3f7df258, 0x3f94d8aa),
  (0x3f99144c, 0x3fc04512),
  (0x3fcb2f73, 0x4015f7b0),
  (0x411a649f, 0x45f26c32),
  (0x41cbf87b, 0x515c50be),
  (0x4288942b, 0x7037a4c5)
-- END sinhfHard
]

/-- The inputs whose `cosh x` lies too close to a rounding boundary. -/
def coshfHard : List (Nat × Nat) := [
-- BEGIN coshfHard
  (0x3a6f7750, 0x3f800004),
  (0x3a87c3b6, 0x3f800004),
  (0x3d609528, 0x3f803145)
-- END coshfHard
]

/-- The inputs whose `tanh x` lies too close to a rounding boundary. -/
def tanhfHard : List (Nat × Nat) := [
-- BEGIN tanhfHard
  (0x3ac37de2, 0x3ac37dd9),
  (0x3bc8b605, 0x3bc8b561),
  (0x3c96ae2e, 0x3c96a9d5),
  (0x3cd41b91, 0x3cd40f70),
  (0x3d7c3055, 0x3d7bdee1),
  (0x3eee0566, 0x3ede3cbe),
  (0x3ef6afee, 0x3ee537fe),
  (0x3f97fbc7, 0x3f546b44),
  (0x3ff8bc7e, 0x3f75b4df),
  (0x4013cd84, 0x3f7affb3),
  (0x40a6ef82, 0x3f7ffc25),
  (0x40acb4d0, 0x3f7ffd50),
  (0x40c5e8ca, 0x3f7fff71)
-- END tanhfHard
]

/-- **The axiom of `sinhf`**, decided by `tools/tmd/tmd_sinhf.c sinh`: the words `0 … 0x42b2d4fc`. Its
statement is also proved, in the kernel, by `Mathri.TMD.sinhf_tmd_proved`
(`Mathri.Sinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom sinhf_tmd : HypTMD 28 Real.sinh (· < 0x42b2d4fd) sinhfHard

/-- **The axiom of `coshf`**, decided by `tools/tmd/tmd_sinhf.c cosh`: the words `0 … 0x42b2d4fc`. Its
statement is also proved, in the kernel, by `Mathri.TMD.coshf_tmd_proved`
(`Mathri.Sinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom coshf_tmd : HypTMD 6 Real.cosh (· < 0x42b2d4fd) coshfHard

/-- **The axiom of `tanhf`**, decided by `tools/tmd/tmd_sinhf.c tanh`: the words `0 … 0x411fffff`. Its
statement is also proved, in the kernel, by `Mathri.TMD.tanhf_tmd_proved`
(`Mathri.Sinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom tanhf_tmd : HypTMD 36 Real.tanh (· < 0x41200000) tanhfHard

end Mathri.TMD
