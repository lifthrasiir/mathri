/-
The axioms of the correctly rounded binary32 `atan`, `asin` and `acos`: the table-maker's dilemma,
decided for every binary32 input of their domains by `tools/tmd_atanf.c` with MPFR.

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the word
of `RN(F)`, or every real within `b(F) = 12·2^-53·|F|` of `F` rounds the same way (`b` is the error
bound of the binary64 kernels, `Mathri.Atan.atB`). The enumerated words:
- `atan`: the finite `x` with the sign bit clear (the program works on `|x|`);
- `asin`: the same, up to `1`;
- `acos`: every finite `x` with `|x| ≤ 1`.

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_atanf tools/tmd_atanf.c -lmpfr -lgmp -lpthread
    for f in atan asin acos; do
      ./tmd_atanf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
        Mathri/Atan/F32/CR/TMD.lean)
    done
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axioms say rounds one way. -/
noncomputable def atanfB (F : ℝ) : ℝ := 12 / 2 ^ 53 * |F|

/-- The statement of an axiom, for a function `g`, the enumerated words `dom` and a list of hard
cases. -/
def ArcTMD (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (g (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (g (val x) - atanfB (g (val x))) =
        Model.roundAt fmt (g (val x) + atanfB (g (val x)))

/-- The inputs whose `arctan x` lies too close to a rounding boundary, with the word of
`RN(arctan x)`. -/
def atanfHard : List (Nat × Nat) := [
-- BEGIN atanfHard
  (0x3a27ba3b, 0x3a27ba3a),
  (0x3aac434b, 0x3aac4344),
  (0x3ad637fa, 0x3ad637ee),
  (0x3b7c1bc9, 0x3b7c1b78),
  (0x3d8d6b23, 0x3d8d31c3),
  (0x3ee06db1, 0x3ed38381),
  (0x40357f1d, 0x3f9dab29),
  (0x424dd4a2, 0x3fc69324),
  (0x426bef73, 0x3fc6e45e),
  (0x48b90f72, 0x3fc90fc4),
  (0x4a2367a3, 0x3fc90fd7),
  (0x4ae1e272, 0x3fc90fd9),
  (0x4c700516, 0x3fc90fda),
  (0x4c700517, 0x3fc90fda),
  (0x4c700518, 0x3fc90fdb),
  (0x4c700519, 0x3fc90fdb)
-- END atanfHard
]

/-- The inputs whose `arcsin x` lies too close to a rounding boundary. -/
def asinfHard : List (Nat × Nat) := [
-- BEGIN asinfHard
  (0x39e89768, 0x39e89769),
  (0x3d07959c, 0x3d079bf3),
  (0x3d09bf86, 0x3d09c62d),
  (0x3d17817c, 0x3d178a55),
  (0x3de5fa1e, 0x3de6768e),
  (0x3eb7f139, 0x3ebc25fa),
  (0x3f083a1a, 0x3f0fa5b2)
-- END asinfHard
]

/-- The inputs whose `arccos x` lies too close to a rounding boundary. -/
def acosfHard : List (Nat × Nat) := [
-- BEGIN acosfHard
  (0x328885a2, 0x3fc90fdb),
  (0x328885a3, 0x3fc90fdb),
  (0x328885a4, 0x3fc90fda),
  (0x39826222, 0x3fc907b5),
  (0x3a6a490f, 0x3fc8f292),
  (0x3b7d281b, 0x3fc89147),
  (0x3bc1dfd8, 0x3fc84dfa),
  (0x3c8a2f9b, 0x3fc6e716),
  (0xb3ddde97, 0x3fc90fdb),
  (0xba66deed, 0x3fc92cb6),
  (0xba9d5f75, 0x3fc93733),
  (0xbc406ccd, 0x3fca90b6),
  (0xbe668cd1, 0x3fe62141),
  (0xbe6dff37, 0x3fe7160b)
-- END acosfHard
]

/-- **The axiom of `atanf`**, decided by `tools/tmd_atanf.c atan`: the words `0 … 0x7f7fffff`
(every finite one has a clear sign bit there).
Its statement is also proved, in the kernel, by `Mathri.TMD.atanf_tmd_proved`
(`Mathri.Atan.F32.CR.TMDAtan`, in the optional target `MathriTMD`). -/
axiom atanf_tmd : ArcTMD Real.arctan (· < 2 ^ 31) atanfHard

/-- **The axiom of `asinf`**, decided by `tools/tmd_atanf.c asin`: the words `0 … 0x3f800000`.
Its statement is also proved, in the kernel, by `Mathri.TMD.asinf_tmd_proved`
(`Mathri.Atan.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom asinf_tmd : ArcTMD Real.arcsin (· < 0x3f800001) asinfHard

/-- **The axiom of `acosf`**, decided by `tools/tmd_atanf.c acos`: the words `0 … 0x3f800000` and
`0x80000000 … 0xbf800000`. Its statement is also proved, in the kernel, by
`Mathri.TMD.acosf_tmd_proved` (`Mathri.Atan.F32.CR.TMDAcos`, in the optional target `MathriTMD`). -/
axiom acosf_tmd : ArcTMD Real.arccos (fun w => w % 2 ^ 31 < 0x3f800001) acosfHard

end Mathri.TMD
