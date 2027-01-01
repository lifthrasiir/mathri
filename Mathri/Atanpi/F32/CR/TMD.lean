/-
The axiom of `mathri_atanpif_cr` (docs/atanpif.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided with MPFR by
`tools/tmd/tmd_atanpif.c atanpif 1 49`.

For a finite binary32 `x` with `0 < x < 2^25` and `x ≠ 1`, either `x` is listed in
`atanpifCellNear` with the cell `n` that holds `atanpi x = arctan(x)/π`, or the cell of
`atanpi x` holds every real within `b(x) = 2^-49·atanpi x` of it. A real in the cell of
`atanpi x` rounds like `atanpi x` in every mode (`Mathri.F32.roundAt_cell`). `atanpi` is odd,
so the negative inputs need no list of their own; `atanpi 1 = 1/4` is a binary32, and from
`2^25` on `atanpi x` lies within `2^-26` below `1/2`, where the program needs no axiom.

Audit: the list between the markers is the tool's output, byte for byte,

    CM=../core-math/src/binary64
    cc -O2 -o tmd_atanpif tools/tmd/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif atanpif 1 49 | diff - <(sed -n '/^-- BEGIN atanpifCellNear$/,/^-- END atanpifCellNear$/p' Mathri/Atanpi/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `atanpi x` lies within `atanpifCellB` of the 25-bit grid, with the cell of
`atanpi x`. -/
def atanpifCellNear : List (Nat × Nat) := [
-- BEGIN atanpifCellNear
  (0x01a332e9, 27235615),
  (0x022332e9, 44012831),
  (0x02a332e9, 60790047),
  (0x032332e9, 77567263),
  (0x03a332e9, 94344479),
  (0x042332e9, 111121695),
  (0x04a332e9, 127898911),
  (0x052332e9, 144676127),
  (0x05a332e9, 161453343),
  (0x062332e9, 178230559),
  (0x06a332e9, 195007775),
  (0x072332e9, 211784991),
  (0x07a332e9, 228562207),
  (0x082332e9, 245339423),
  (0x08a332e9, 262116639),
  (0x092332e9, 278893855),
  (0x09a332e9, 295671071),
  (0x0a2332e9, 312448287),
  (0x0aa332e9, 329225503),
  (0x0b2332e9, 346002719),
  (0x0ba332e9, 362779935),
  (0x0c2332e9, 379557151),
  (0x0ca332e9, 396334367),
  (0x0d2332e9, 413111583),
  (0x0da332e9, 429888799),
  (0x0e2332e9, 446666015),
  (0x0ea332e9, 463443231),
  (0x0f2332e9, 480220447),
  (0x0fa332e9, 496997663),
  (0x102332e9, 513774879),
  (0x10a332e9, 530552095),
  (0x112332e9, 547329311),
  (0x11a332e9, 564106527),
  (0x122332e9, 580883743),
  (0x12a332e9, 597660959),
  (0x132332e9, 614438175),
  (0x13a332e9, 631215391),
  (0x142332e9, 647992607),
  (0x14a332e9, 664769823),
  (0x152332e9, 681547039),
  (0x15a332e9, 698324255),
  (0x162332e9, 715101471),
  (0x16a332e9, 731878687),
  (0x172332e9, 748655903),
  (0x17a332e9, 765433119),
  (0x182332e9, 782210335),
  (0x18a332e9, 798987551),
  (0x192332e9, 815764767),
  (0x19a332e9, 832541983),
  (0x1a2332e9, 849319199),
  (0x1aa332e9, 866096415),
  (0x1b2332e9, 882873631),
  (0x1ba332e9, 899650847),
  (0x1c2332e9, 916428063),
  (0x1ca332e9, 933205279),
  (0x1d2332e9, 949982495),
  (0x1da332e9, 966759711),
  (0x1e2332e9, 983536927),
  (0x1ea332e9, 1000314143),
  (0x1f2332e9, 1017091359),
  (0x1fa332e9, 1033868575),
  (0x202332e9, 1050645791),
  (0x20a332e9, 1067423007),
  (0x212332e9, 1084200223),
  (0x21a332e9, 1100977439),
  (0x222332e9, 1117754655),
  (0x22a332e9, 1134531871),
  (0x232332e9, 1151309087),
  (0x23a332e9, 1168086303),
  (0x242332e9, 1184863519),
  (0x24a332e9, 1201640735),
  (0x252332e9, 1218417951),
  (0x25a332e9, 1235195167),
  (0x262332e9, 1251972383),
  (0x26a332e9, 1268749599),
  (0x272332e9, 1285526815),
  (0x27a332e9, 1302304031),
  (0x282332e9, 1319081247),
  (0x28a332e9, 1335858463),
  (0x292332e9, 1352635679),
  (0x29a332e9, 1369412895),
  (0x2a2332e9, 1386190111),
  (0x2aa332e9, 1402967327),
  (0x2b2332e9, 1419744543),
  (0x2ba332e9, 1436521759),
  (0x2c2332e9, 1453298975),
  (0x2ca332e9, 1470076191),
  (0x2d2332e9, 1486853407),
  (0x2da332e9, 1503630623),
  (0x2e2332e9, 1520407839),
  (0x2ea332e9, 1537185055),
  (0x2f2332e9, 1553962271),
  (0x2fa332e9, 1570739487),
  (0x302332e9, 1587516703),
  (0x30a332e9, 1604293919),
  (0x312332e9, 1621071135),
  (0x31a332e9, 1637848351),
  (0x322332e9, 1654625567),
  (0x32a332e9, 1671402783),
  (0x332332e9, 1688179998),
  (0x33a332e9, 1704957214),
  (0x342562ae, 1722099343),
  (0x35a62e7c, 1772563852),
  (0x35ed58d1, 1781412626),
  (0x3788e779, 1834786727),
  (0x37ae3a62, 1841015561),
  (0x38a27423, 1872605009),
  (0x39048d93, 1884392227),
  (0x39050b0d, 1884474024),
  (0x39be6182, 1910820105),
  (0x3ad96aca, 1947521767),
  (0x3b428c44, 1961847078),
  (0x3b712c86, 1966281247),
  (0x3bbd690c, 1977766648),
  (0x3c04c410, 1985090558),
  (0x3cb29a7f, 2009513200),
  (0x3d96840b, 2038339826),
  (0x3eb11e2c, 2075277802),
  (0x3f0bb00e, 2084937676),
  (0x3f5beb2c, 2093919189),
  (0x3f693531, 2095162978),
  (0x3fa267dd, 2099671043),
  (0x40015b13, 2104114789),
  (0x41493591, 2112234139),
  (0x43aa50db, 2113866504),
  (0x43b6f2a9, 2113870835),
  (0x444552b3, 2113902152),
  (0x44474fbb, 2113902422),
  (0x444ee2d8, 2113903403),
  (0x44b539ba, 2113914481),
  (0x4547a781, 2113922528),
  (0x455fdb9e, 2113923251),
  (0x46a565c1, 2113928206),
  (0x46c28182, 2113928358),
  (0x46c79fdd, 2113928380),
  (0x46cf0dfe, 2113928409),
  (0x46e137a4, 2113928474),
  (0x4771dd25, 2113928871),
  (0x4a826136, 2113929211),
  (0x4ad94caf, 2113929212),
  (0x4ba2f983, 2113929214),
  (0x4ba2f984, 2113929215)
-- END atanpifCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def atanpifCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * (Real.arctan x / Real.pi)

/-- The statement of the axiom, for a list of near inputs: the finite binary32 values in
`(0, 2^25)` but `1`, which the tool enumerates. -/
def AtanpifCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 ^ 25 → ExecFloat.Binary.toNatBits x ≠ 0x3f800000 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arctan (val x) / Real.pi ∧ Real.arctan (val x) / Real.pi < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arctan (val x) / Real.pi - atanpifCellB (val x) ∧
        Real.arctan (val x) / Real.pi + atanpifCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_atanpif.c atanpif 1 49`. -/
axiom atanpif_cell : AtanpifCell atanpifCellNear

end Mathri.TMD
