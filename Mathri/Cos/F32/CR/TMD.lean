/-
The one axiom of the correctly rounded binary32 `cos`: the table-maker's dilemma, decided for every
binary32 input by `tools/tmd/tmd_cosf.c` with MPFR, as `Mathri.Sin.F32.CR.TMD` for `sin`.

For a positive finite binary32 `x ≥ 2^-12`, either `x` is listed in `cosfHard` together with the
word of `RN(cos x)`, or every real within `b(x) = 25·2^-54·|cos x| + h(x)` of `cos x` rounds the
same way (`h(x) = 2^-80·x` below `2^20`, `2^-90` from `2^20` on). Negative inputs follow by
evenness, and inputs below `2^-12` need no axiom (`Mathri.Cos.roundAt_cos_tiny`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_cosf tools/tmd/tmd_cosf.c -lmpfr -lgmp -lpthread
    ./tmd_cosf | diff - <(sed -n '/^-- BEGIN cosfHard/,/^-- END cosfHard/p' Mathri/Cos/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `cos` lies too close to a rounding boundary, with the word of `RN(cos x)`. -/
def cosfHard : List (Nat × Nat) := [
-- BEGIN cosfHard
  (0x39800000, 0x3f800000),
  (0x3a0f1bbd, 0x3f7ffffd),
  (0x3a544395, 0x3f7ffffb),
  (0x3c107fe6, 0x3f7ffd74),
  (0x3e5fa70e, 0x3f79eb10),
  (0x3faa2672, 0x3e74e5b3),
  (0x42378db8, 0xbea87a07),
  (0x424790ce, 0x3f6e4c01),
  (0x46f85a22, 0xbf4232b9),
  (0x47a0e238, 0x3f7e19dd),
  (0x47d7c67e, 0x3f773488),
  (0x4986afee, 0x3f090d16),
  (0x4a01dca4, 0x3f30b318),
  (0x4dd46702, 0x3f7932b8),
  (0x4e5b65ff, 0xbf62075d),
  (0x4ea2216b, 0xbf7fe8c2),
  (0x504be581, 0x3df8dc9c),
  (0x51abf5aa, 0xbcc6b7a4),
  (0x52d9d3fe, 0xbf5e187b),
  (0x52f88494, 0x3f5c5971),
  (0x543f6e04, 0x3f0f0187),
  (0x55e5235d, 0xbe83c11a),
  (0x5922aa80, 0x3f08aebf),
  (0x59443c0a, 0x3f425f62),
  (0x5956c49c, 0x3e77bfd8),
  (0x5a1a3626, 0xbf5fdc79),
  (0x5a8c921b, 0x3f5ea913),
  (0x5d173a7d, 0xbf7ff3bf),
  (0x5da7ab87, 0xbf73e8cb),
  (0x5f18b878, 0x3f7f14bb),
  (0x6115cb11, 0x3f78142f),
  (0x61703976, 0x3edacc56),
  (0x647a941f, 0x3f60eed7),
  (0x64933b14, 0x3d4bf754),
  (0x650247d7, 0x3f25bdc8),
  (0x6978e912, 0xbd769ca5),
  (0x6bdb1cfc, 0xbee04440),
  (0x71510edb, 0xbf7e37e8),
  (0x72cfc61d, 0x3eec0d38),
  (0x744fd5d8, 0x3f6cb54a),
  (0x75da4c95, 0x3f7aeabb),
  (0x76d7173f, 0x3f266b3e),
  (0x77f7b624, 0x3f67741e),
  (0x77fb4fbf, 0xbf63b128),
  (0x7908cd73, 0x3f798bb5),
  (0x797cef4f, 0x3f7de018),
  (0x7a38ab34, 0x3f7b3195),
  (0x7a4b1a27, 0x3f7c54da),
  (0x7c64841e, 0xbf7fc6f8),
  (0x7c69ae1e, 0xbf7ff9fe),
  (0x7c75f2a4, 0xbe61ec6f),
  (0x7db91687, 0x3edfe26d)
-- END cosfHard
]

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def cosfB (x : ℝ) : ℝ :=
  25 / 2 ^ 54 * |Real.cos x| + if x < 2 ^ 20 then x / 2 ^ 80 else 1 / 2 ^ 90

/-- The statement of the axiom, for a list of hard cases. The finite binary32 values `x ≥ 2^-12`
are exactly the words `0x39800000 ≤ w < 0x7f800000` that the tool enumerates. -/
def CosfTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.cos (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.cos (val x) - cosfB (val x)) =
        Model.roundAt fmt (Real.cos (val x) + cosfB (val x))

/-- **The axiom**, decided by `tools/tmd/tmd_cosf.c`. Its statement is also proved, in the kernel, by
`Mathri.TMD.cosf_tmd_proved` (`Mathri.Cos.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom cosf_tmd : CosfTMD cosfHard

end Mathri.TMD
