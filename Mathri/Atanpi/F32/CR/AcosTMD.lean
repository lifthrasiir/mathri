/-
The axiom of `mathri_acospif_cr` (docs/acospif.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided with MPFR by
`tools/tmd/tmd_atanpif.c acospif 1 48`.

For a finite binary32 `x` with `2^-25 ≤ |x| < 1`, either the word of `x` is listed in
`acospifCellNear` with the cell `n` that holds `acospi x = arccos(x)/π`, or the cell of
`acospi x` holds every real within `b(x) = 2^-48·acospi x` of it. A real in the cell of
`acospi x` rounds like `acospi x` in every mode (`Mathri.F32.roundAt_cell`). `acospi` is not
odd: both signs are enumerated. Below `2^-25`, `acospi x` lies within `2^-25/π` of `1/2`, in
one of the two cells next to `1/2`, where the program needs no axiom; `acospi(±1)` is `0` or `1`.

Audit: the list between the markers is the tool's output, byte for byte,

    CM=../core-math/src/binary64
    cc -O2 -o tmd_atanpif tools/tmd/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif acospif 1 48 | diff - <(sed -n '/^-- BEGIN acospifCellNear$/,/^-- END acospifCellNear$/p' Mathri/Atanpi/F32/CR/AcosTMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `acospi x` lies within `acospifCellB` of the 25-bit grid, with the cell of
`acospi x`. -/
def acospifCellNear : List (Nat × Nat) := [
-- BEGIN acospifCellNear
  (0x33490fda, 2113929215),
  (0x33490fdb, 2113929214),
  (0x33490fdc, 2113929214),
  (0x33c90fda, 2113929214),
  (0x33c90fdb, 2113929213),
  (0x3416cbe4, 2113929212),
  (0x34490fdb, 2113929211),
  (0x347b53d1, 2113929211),
  (0x3496cbe4, 2113929209),
  (0x34e231d6, 2113929206),
  (0x3516cbe4, 2113929203),
  (0x353c7edd, 2113929200),
  (0x356231d6, 2113929197),
  (0x3596cbe4, 2113929191),
  (0x35bc7edd, 2113929185),
  (0x35e231d6, 2113929179),
  (0x36b17fff, 2113929103),
  (0x36d732f8, 2113929079),
  (0x36fce5f1, 2113929054),
  (0x37114c75, 2113929030),
  (0x375732f8, 2113928942),
  (0x377ce5f1, 2113928893),
  (0x37c71933, 2113928708),
  (0x37fce5f1, 2113928571),
  (0x383c4c99, 2113928257),
  (0x385732f8, 2113928119),
  (0x38d719d6, 2113927024),
  (0x3976b694, 2113924190),
  (0x39b84c70, 2113921706),
  (0x3ad51373, 2113894490),
  (0x3aead3ea, 2113890945),
  (0x3b0ab30a, 2113884006),
  (0x3b4cbcad, 2113862481),
  (0x3b58e144, 2113858523),
  (0x3b6b03ba, 2113852612),
  (0x3b8634c1, 2113841727),
  (0x3bc88fe8, 2113798469),
  (0x3bf5d81d, 2113768949),
  (0x3c0e9fea, 2113743260),
  (0x3cc9ba90, 2113403135),
  (0x3cdbf248, 2113355616),
  (0x3d26ec93, 2113058434),
  (0x3e2baad5, 2110331115),
  (0x3e2bbd45, 2110329591),
  (0x3e5d17a0, 2109280456),
  (0x3e90c3f0, 2107805868),
  (0x3e9ed65e, 2107191096),
  (0x3ec06e23, 2105698591),
  (0x3f00abd4, 2102679677),
  (0xb3c90fda, 2113929216),
  (0xb3c90fdb, 2113929217),
  (0xb4490fdb, 2113929218),
  (0xb496cbe4, 2113929219),
  (0xb516cbe4, 2113929222),
  (0xb56231d6, 2113929225),
  (0xb596cbe4, 2113929228),
  (0xb5bc7edd, 2113929231),
  (0xb5e231d6, 2113929234),
  (0xb75732f8, 2113929352),
  (0xb77ce5f1, 2113929377),
  (0xb7fce5f1, 2113929538),
  (0xb85732f8, 2113929764),
  (0xb976b694, 2113931728),
  (0xbad51373, 2113946578),
  (0xbb4cbcad, 2113962583),
  (0xbb58e144, 2113964562),
  (0xbc0e9fea, 2114022193),
  (0xbcc9ba90, 2114192256),
  (0xbcdbf248, 2114216015),
  (0xbd26ec93, 2114364606),
  (0xbe2baad5, 2115728266),
  (0xbe2bbd45, 2115729028),
  (0xbe5d17a0, 2116253595),
  (0xbe7a9774, 2116569799),
  (0xbe9ed65e, 2117298275),
  (0xbeb7cdd5, 2117851043)
-- END acospifCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def acospifCellB (x : ℝ) : ℝ := 1 / 2 ^ 48 * (Real.arccos x / Real.pi)

/-- The statement of the axiom, for a list of near inputs: the finite binary32 values with
`2^-25 ≤ |x| < 1`, which the tool enumerates. -/
def AcospifCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 25 ≤ |val x| → |val x| < 1 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arccos (val x) / Real.pi ∧ Real.arccos (val x) / Real.pi < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arccos (val x) / Real.pi - acospifCellB (val x) ∧
        Real.arccos (val x) / Real.pi + acospifCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_atanpif.c acospif 1 48`. -/
axiom acospif_cell : AcospifCell acospifCellNear

end Mathri.TMD
