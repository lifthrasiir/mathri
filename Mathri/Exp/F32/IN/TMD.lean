/-
The one axiom of `mathri_expf_in`: the strict table-maker's dilemma, decided for every binary32
input by `tools/tmd/tmd_expf.c in` with MPFR (`tools/tmd/tmd_in.h`).

For a finite binary32 `x` with `-150·log 2 < x < 128·log 2` and `|x| ≥ 2^-24`, either `x` is
listed in `expfInHard` together with the words of `RD(e^x)` and `RU(e^x)`, which differ only when
`e^x` is no binary32, or no binary32 at all lies within `b(x) = 13·2^-55·e^x` of `e^x` (`expfB`,
the error bound of the binary64 kernel, `Mathri.Exp.efKer_spec`). Below `2^-24`, `e^x` lies within
`b` of `1` and the program takes its own path; outside the range the result is beyond the finite
binary32 values.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_expf tools/tmd/tmd_expf.c -lmpfr -lgmp -lpthread
    ./tmd_expf in | diff - <(sed -n '/^-- BEGIN expfInHard/,/^-- END expfInHard/p' Mathri/Exp/F32/IN/TMD.lean)
-/
module

public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says holds no binary32: the error bound of the
binary64 kernel. -/
noncomputable def expfB (x : ℝ) : ℝ := 13 / 2 ^ 55 * Real.exp x

/-- The inputs with a binary32 within `b` of `e^x`, with the words of the ends. -/
def expfInHard : List (Nat × Nat × Nat) := [
-- BEGIN expfInHard
  (0x33ffffff, 0x3f800000, 0x3f800001),
  (0x347ffffe, 0x3f800001, 0x3f800002),
  (0x34fffffc, 0x3f800003, 0x3f800004),
  (0x357ffff8, 0x3f800007, 0x3f800008),
  (0x35bffff7, 0x3f80000b, 0x3f80000c),
  (0x35fffff0, 0x3f80000f, 0x3f800010),
  (0x363fffee, 0x3f800017, 0x3f800018),
  (0x367fffe0, 0x3f80001f, 0x3f800020),
  (0x369fffe7, 0x3f800027, 0x3f800028),
  (0x36bfffdc, 0x3f80002f, 0x3f800030),
  (0x36dfffcf, 0x3f800037, 0x3f800038),
  (0x36ffffc0, 0x3f80003f, 0x3f800040),
  (0x371fffce, 0x3f80004f, 0x3f800050),
  (0x3ab13d4f, 0x3f802c57, 0x3f802c58),
  (0xb4800001, 0x3f7ffffc, 0x3f7ffffd),
  (0xb5000002, 0x3f7ffff8, 0x3f7ffff9),
  (0xb5800004, 0x3f7ffff0, 0x3f7ffff1),
  (0xb5c00009, 0x3f7fffe8, 0x3f7fffe9),
  (0xb6000008, 0x3f7fffe0, 0x3f7fffe1),
  (0xb6400012, 0x3f7fffd0, 0x3f7fffd1),
  (0xb6800010, 0x3f7fffc0, 0x3f7fffc1),
  (0xb6a00019, 0x3f7fffb0, 0x3f7fffb1),
  (0xb6c00024, 0x3f7fffa0, 0x3f7fffa1),
  (0xb6e00031, 0x3f7fff90, 0x3f7fff91),
  (0xb7000020, 0x3f7fff80, 0x3f7fff81),
  (0xb7200032, 0x3f7fff60, 0x3f7fff61),
  (0xbb32cf64, 0x3f7f4d6e, 0x3f7f4d6f)
-- END expfInHard
]

/-- The statement of the axiom, for a list of hard cases. -/
def ExpfInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 * Real.log 2 < val x → val x < 128 * Real.log 2 → 2 ^ (-24 : ℤ) ≤ |val x| →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.exp (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ Real.exp (val x))
    | none => ∀ y : Binary32, Fin32 y → expfB (val x) < |val y - Real.exp (val x)|

/-- **The axiom**, decided by `tools/tmd/tmd_expf.c in`. Its statement is also proved, in the kernel, by
`Mathri.TMD.expf_in_tmd_proved` (`Mathri.Exp.F32.IN.TMDProof`, in the optional target `MathriTMD`). -/
axiom expf_in_tmd : ExpfInTMD expfInHard

end Mathri.TMD
