/-
The axiom of `mathri_ndtrf_cr` and `mathri_ndtrf_in` (docs/ndtr.md): the table-maker's dilemma on the
25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32
`-0x1.c76074p3 < x < 0x1.64p2` with `|x| ≥ 2^-26` by `tools/tmd/tmd_ndtrf_cell.c ndtrf 48` with MPFR.

For such an `x`, either `x` is listed in `ndtrfCellNear` (by its word) with the cell `n` that holds
`Φ(x)`, or the cell of that value holds every real within `2^-48` of it, relatively
(`Mathri.Special.Ndtr.NearCell`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_ndtrf_cell tools/tmd/tmd_ndtrf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_ndtrf_cell ndtrf 48 | diff - <(sed -n '/^-- BEGIN ndtrfCellNear/,/^-- END ndtrfCellNear/p' Mathri/Special/Ndtr/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Ndtr.F32.Near
public import Mathri.Special.Ndtr.Real

@[expose] public section

namespace Mathri.TMD

open Mathri.Special.Ndtr

/-- The inputs whose value lies within `2^-48` of the 25-bit grid, relatively, with its cell. -/
def ndtrfCellNear : List (Nat × Nat) := [
-- BEGIN ndtrfCellNear
  (0x33a06c99, 2113929217),
  (0x34206c99, 2113929218),
  (0x34a06c99, 2113929220),
  (0x35206c99, 2113929224),
  (0x35a06c99, 2113929232),
  (0x36206c99, 2113929248),
  (0x36a06c99, 2113929280),
  (0x37206c99, 2113929344),
  (0x37a06c99, 2113929472),
  (0x383baf0d, 2113929814),
  (0x3856f181, 2113929901),
  (0x387233f5, 2113929988),
  (0x38b12ff2, 2113930347),
  (0x395eb2c1, 2113932058),
  (0x39932fa3, 2113932973),
  (0x39e2432b, 2113934993),
  (0x3b16fc3e, 2113960056),
  (0x3b323370, 2113965615),
  (0x3b762c8b, 2113979498),
  (0x3c64ab81, 2114116040),
  (0x3cfe6022, 2114344816),
  (0x3d2c15f2, 2114491450),
  (0x3da8215c, 2115026927),
  (0x3e1f87b8, 2116006274),
  (0x3f2fecc1, 2122452834),
  (0x3f8115a1, 2125451343),
  (0x3fc4e442, 2128626126),
  (0x3fd8705d, 2129182215),
  (0x40026070, 2130007888),
  (0x40704df4, 2130703521),
  (0xb3206c98, 2113929215),
  (0xb3206c99, 2113929214),
  (0xb3206c9a, 2113929214),
  (0xb3a06c99, 2113929213),
  (0xb3f0a2e5, 2113929213),
  (0xb3f0a2e6, 2113929212),
  (0xb4206c99, 2113929211),
  (0xb44887bf, 2113929211),
  (0xb48c5f06, 2113929208),
  (0xb4a06c99, 2113929207),
  (0xb4b47a2c, 2113929207),
  (0xb5206c99, 2113929199),
  (0xb5669c1c, 2113929192),
  (0xb57aa9af, 2113929191),
  (0xb5a06c99, 2113929183),
  (0xb5cd8b24, 2113929175),
  (0xb6206c99, 2113929151),
  (0xb65a13a0, 2113929128),
  (0xb6a06c99, 2113929087),
  (0xb6d3cf62, 2113929047),
  (0xb7206c99, 2113928959),
  (0xb7852a25, 2113928791),
  (0xb7a06c99, 2113928703),
  (0xb7bbaf0d, 2113928616),
  (0xb82e0dd3, 2113928105),
  (0xb83baf0d, 2113928018),
  (0xb8495047, 2113927931),
  (0xb856f181, 2113927844),
  (0xb86492bb, 2113927757),
  (0xb87233f5, 2113927670),
  (0xb8b12ff2, 2113926953),
  (0xb8e4065c, 2113926304),
  (0xb9212b1a, 2113925101),
  (0xb95eb2c1, 2113923530),
  (0xb9932fa3, 2113921700),
  (0xb9e2432b, 2113917661),
  (0xba35a477, 2113910664),
  (0xbb16fc3e, 2113867535),
  (0xbb323370, 2113856417),
  (0xbb762c8b, 2113828650),
  (0xbb7fd5fa, 2113824703),
  (0xbba4720f, 2113794858),
  (0xbc48f2c9, 2113600860),
  (0xbc64ab81, 2113555566),
  (0xbce04b61, 2113196283),
  (0xbcfe6022, 2113098015),
  (0xbd2c15f2, 2112804747),
  (0xbd6cb5e3, 2112382873),
  (0xbda8215c, 2111733792),
  (0xbe7cd341, 2107385628),
  (0xbf2fecc1, 2096611956),
  (0xc03af989, 1976081997),
  (0xc03f04b1, 1970543230),
  (0xc054ec9b, 1942772152),
  (0xc0bdcb61, 1637720342),
  (0xc12d571c, 628710908),
  (0xc14ab6ec, 103308366)
-- END ndtrfCellNear
]

/-- The range of the axiom. -/
def ndtrfDom (x : ℝ) : Prop := 1 / 2 ^ 26 ≤ |x| ∧ -(14921786 / 2 ^ 20) < x ∧ x < 89 / 16

/-- **The axiom**, decided by `tools/tmd/tmd_ndtrf_cell.c ndtrf 48`. -/
axiom ndtrf_cell : NearCell Mathri.Special.Ndtr.ndtr ndtrfDom 48 ndtrfCellNear

end Mathri.TMD
