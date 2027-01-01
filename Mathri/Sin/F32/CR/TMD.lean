/-
The one axiom of the correctly rounded binary32 `sin`: the table-maker's dilemma, decided for every
binary32 input by `tools/tmd/tmd_sinf.c` with MPFR.

For a positive finite binary32 `x ≥ 2^-12`, either `x` is listed in `sinfHard` together with the
word of `RN(sin x)`, or every real within `b(x) = 25·2^-54·|sin x| + h(x)` of `sin x` rounds the
same way (`h(x) = 2^-80·x` below `2^20`, `2^-90` from `2^20` on). Negative inputs follow by
oddness, and inputs below `2^-12` need no axiom (`roundAt_sin_tiny`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_sinf tools/tmd/tmd_sinf.c -lmpfr -lgmp -lpthread
    ./tmd_sinf | diff - <(sed -n '/^-- BEGIN sinfHard/,/^-- END sinfHard/p' Mathri/Sin/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `sin` lies too close to a rounding boundary, with the word of `RN(sin x)`. -/
def sinfHard : List (Nat × Nat) := [
-- BEGIN sinfHard
  (0x3dcf5597, 0x3dcefaf9),
  (0x3ef32001, 0x3eea1732),
  (0x3ef3830f, 0x3eea6f45),
  (0x42d44528, 0xbf20c9a7),
  (0x4371ade3, 0x3e62da56),
  (0x45a8abb3, 0x3e51ade2),
  (0x46199998, 0xbeb1fa5d),
  (0x4967cb9b, 0x3ec9df85),
  (0x4a987933, 0xbf70f319),
  (0x4aa5a796, 0x3f7ff108),
  (0x4df947f3, 0xbf1f1f91),
  (0x4ecd11c7, 0x3f37516c),
  (0x4f45dcab, 0x3f3539dd),
  (0x4fb56937, 0xbf7ffcb7),
  (0x509b1e93, 0xbedfccf9),
  (0x521945ed, 0xbd933a00),
  (0x545bb734, 0xbc6fce9e),
  (0x55cafb2a, 0xbf7e7a17),
  (0x55da572e, 0x3d9ed773),
  (0x58dfb085, 0xbf5585ae),
  (0x5a935f4c, 0x3f5f0fa8),
  (0x5b258da4, 0xbf67de0e),
  (0x5cdaa4f7, 0x3f7108db),
  (0x5dadd689, 0xbf74fc9e),
  (0x5de78921, 0xbe4a4b3a),
  (0x5f208d82, 0x3f2c7688),
  (0x616d8730, 0x3f67ef01),
  (0x61dfc847, 0xbf0094df),
  (0x62e31fd9, 0x3eed33b2),
  (0x6446cec0, 0xbf6995bd),
  (0x64e5a461, 0xbe9d4f71),
  (0x6504cef1, 0xbf141a50),
  (0x653cee8f, 0x3f30df39),
  (0x67051b8d, 0xbe7ccf49),
  (0x67a9242b, 0xbf7fab81),
  (0x6a3f60ff, 0xbf79ee5f),
  (0x6d734599, 0xbf5b5135),
  (0x6dcea82e, 0x3f40f5e1),
  (0x6e649053, 0xbedf21a7),
  (0x73243f06, 0x3e943a84),
  (0x73263d14, 0x3f7c42ce),
  (0x742c68ce, 0xbf787516),
  (0x7970a79d, 0x3f4207c3),
  (0x79d1f6d3, 0xbf7a88ee),
  (0x7a5aacdb, 0x3eda83bb),
  (0x7a817b08, 0x3e1b493e),
  (0x7c2e964a, 0xbef4a5ec),
  (0x7c5d6b82, 0x3ea0ddcf),
  (0x7f2a2ca7, 0x3efdc03d)
-- END sinfHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def sinfB (x : ℝ) : ℝ :=
  25 / 2 ^ 54 * |Real.sin x| + if x < 2 ^ 20 then x / 2 ^ 80 else 1 / 2 ^ 90

/-- The statement of the axiom, for a list of hard cases. The finite binary32 values `x ≥ 2^-12`
are exactly the words `0x39800000 ≤ w < 0x7f800000` that the tool enumerates. -/
def SinfTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.sin (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.sin (val x) - sinfB (val x)) =
        Model.roundAt fmt (Real.sin (val x) + sinfB (val x))

/-- **The axiom**, decided by `tools/tmd/tmd_sinf.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.sinf_tmd_proved` (`Mathri.Sin.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom sinf_tmd : SinfTMD sinfHard

end Mathri.TMD
