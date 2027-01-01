/-
The one axiom of the correctly rounded binary32 `tan`: the table-maker's dilemma, decided for every
binary32 input by `tools/tmd/tmd_tanf.c` with MPFR.

For a positive finite binary32 `x ≥ 2^-12`, either `x` is listed in `tanfHard` together with the
word of `RN(tan x)`, or every real within `b(x) = 2^-48·|tan x| + 2·h(x)·(1 + |tan x|)/|cos x|` of
`tan x` rounds the same way (`h(x) = 2^-80·x` below `2^20`, `2^-90` from `2^20` on: the error
bound of the reductions of `sinf`). Negative inputs follow by oddness, and inputs below `2^-12`
need no axiom (`Mathri.Tan.roundAt_tan_tiny32`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_tanf tools/tmd/tmd_tanf.c -lmpfr -lgmp -lpthread
    ./tmd_tanf | diff - <(sed -n '/^-- BEGIN tanfHard/,/^-- END tanfHard/p' Mathri/Tan/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `tan` lies too close to a rounding boundary, with the word of `RN(tan x)`. -/
def tanfHard : List (Nat × Nat) := [
-- BEGIN tanfHard
  (0x39b89ba2, 0x39b89ba2),
  (0x3a5e7737, 0x3a5e773a),
  (0x3d7f15c0, 0x3d7f6a4e),
  (0x3e19205e, 0x3e1a4733),
  (0x3ea2fef4, 0x3ea8bc2f),
  (0x4017205b, 0xbf7d5fbd),
  (0x408174dd, 0x3fa29b31),
  (0x40e67f59, 0x3fa80c88),
  (0x410b96a9, 0xbf57d7c4),
  (0x41de6e08, 0xbf023c2c),
  (0x43b055d2, 0x3f8705f6),
  (0x43bf198b, 0xbfec8514),
  (0x451e0885, 0xbef714d6),
  (0x453c5846, 0x3f64fa0e),
  (0x457b890f, 0x3e40a998),
  (0x48632aa3, 0xbf4f824b),
  (0x48652066, 0xc001908a),
  (0x4872b9fa, 0xc12f32dd),
  (0x490b32df, 0xbe97e86c),
  (0x49ced458, 0x404682c8),
  (0x4c0a82a3, 0xbffd2655),
  (0x4cbf0722, 0x3eb8116c),
  (0x4d0deed5, 0xbfd35758),
  (0x4dfecc4d, 0x3e7b9176),
  (0x4ece8446, 0xbfbd4d2f),
  (0x4f9f4275, 0x408f769b),
  (0x4ff70099, 0xc0c5dfec),
  (0x505b24ec, 0xbf8fd6df),
  (0x520b67a9, 0xbfaa3e32),
  (0x536b7a05, 0xbcfde1da),
  (0x53ebc27a, 0x3e6aeb2b),
  (0x5586a33a, 0xbff3e188),
  (0x5668f95e, 0x3fa62e82),
  (0x56947c41, 0x3e62ee0f),
  (0x56b773f2, 0xc14a83ce),
  (0x575852f8, 0xbfc0e1da),
  (0x594f900c, 0xbdb9d37f),
  (0x59fdb9c4, 0xbf7c22ee),
  (0x5a848ab9, 0xc0ea3967),
  (0x5be68bcd, 0xbff16157),
  (0x5c136919, 0x40aa6cf4),
  (0x5d5873ae, 0x3ea6bfed),
  (0x5d608c2d, 0x3e68f763),
  (0x5db845eb, 0xc156b52c),
  (0x5dc574a6, 0x3f2e6c11),
  (0x5de62a6d, 0x3ee9c638),
  (0x5ef23c3f, 0x3ffd27c1),
  (0x5ffd33a4, 0x3fd06c8c),
  (0x601ff374, 0x3dcc72d0),
  (0x611bc894, 0xc16605b6),
  (0x613d28d9, 0x3ec05657),
  (0x6187688a, 0x3db012f5),
  (0x61f0c8e2, 0xbcc32ad4),
  (0x61fe289f, 0xbcb3073d),
  (0x624684ef, 0x3fb4f1df),
  (0x648ddbbb, 0x3dce8e3c),
  (0x64e8e6f3, 0x3fad828b),
  (0x6694993e, 0xbff43895),
  (0x670d6012, 0xc05d70d7),
  (0x673657c5, 0xbd33ef08),
  (0x67a2943d, 0xbfcd73cb),
  (0x68058f5d, 0x3e9076c9),
  (0x6982f214, 0xbdceedde),
  (0x6a70270c, 0xc18c93aa),
  (0x75bb16de, 0x3e1a706c),
  (0x75cf0823, 0x40b654e6),
  (0x7602e9da, 0xbf942454),
  (0x764f3941, 0x3f425e14),
  (0x76eb0bdc, 0x4019eb75),
  (0x7714b423, 0x3fe83698),
  (0x77b68a9f, 0x3f1716e5),
  (0x77cda26b, 0x3f882b34),
  (0x787693c5, 0x3ff17dc2),
  (0x79c42c65, 0x3fa2e336),
  (0x7a98d2c2, 0x3f4aef73),
  (0x7b97b9ec, 0x3e2e5b04),
  (0x7c924a11, 0x3ee5f778),
  (0x7dae7426, 0x3f4ac6db),
  (0x7e4f5c9c, 0x400411b4)
-- END tanfHard
]

/-- The error bound of the reductions of `sinf` at `x ≥ 0`. -/
noncomputable def tanfH (x : ℝ) : ℝ := if x < 2 ^ 20 then x / 2 ^ 80 else 1 / 2 ^ 90

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def tanfB (x : ℝ) : ℝ :=
  1 / 2 ^ 48 * |Real.tan x| + 2 * (tanfH x * (1 + |Real.tan x|) / |Real.cos x|)

/-- The statement of the axiom, for a list of hard cases. The finite binary32 values `x ≥ 2^-12`
are exactly the words `0x39800000 ≤ w < 0x7f800000` that the tool enumerates. -/
def TanfTMD (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.tan (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (Real.tan (val x) - tanfB (val x)) =
        Model.roundAt fmt (Real.tan (val x) + tanfB (val x))

/-- **The axiom**, decided by `tools/tmd/tmd_tanf.c`. -/
axiom tanf_tmd : TanfTMD tanfHard

end Mathri.TMD
