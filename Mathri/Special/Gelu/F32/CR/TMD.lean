/-
The table-maker's-dilemma axiom behind `mathri_geluf_cr` and `mathri_geluf_in`, `gelu x = x·Φ(x)`.

`geluf_cell` lists the binary32 inputs `x` with `2^-26 ≤ |x|, -14.375 < x < 6` whose `|gelu x|` lies within
`2^-48·|gelu x|` of a point of the 25-bit grid (the binary32 values and their midpoints), each with
the cell `n` of the grid that holds `|gelu x|`: `|gelu x|` lies strictly between the grid points `n`
and `n + 1` (`Mathri.F32.g25`), which decides its rounding in every mode. Elsewhere theorems give
the cell (`Mathri.Special.Silu.gate_side`).

It is decided by `tools/tmd/tmd_gatef_cell.c`, which encloses `gelu x` with MPFR for each of the
489029632 inputs: 96 are listed, 1395 s on 2 threads of a cloud x86 machine.
-/
module

public import Mathri.Special.Silu.F32.Cell
public import Mathri.Special.Gelu.Spec

@[expose] public section

namespace Mathri.TMD

/-- The inputs whose `|gelu x|` lies within `2^-48·|gelu x|` of the 25-bit grid, with the cell of
`|gelu x|`. -/
def gelufCellNear : List (Nat × Nat) := [
-- BEGIN gelufCellNear
  (0x334aa765, 1704283850),
  (0x33caa765, 1721061067),
  (0x33f83306, 1727030799),
  (0x344aa765, 1737838285),
  (0x34783306, 1743808018),
  (0x34bd90bb, 1752899965),
  (0x35a42b1d, 1783125583),
  (0x36242b1d, 1799902820),
  (0x3666c879, 1808634180),
  (0x366c4759, 1809354504),
  (0x36d32ea6, 1822842326),
  (0x36ec4759, 1826131807),
  (0x37b0a46f, 1851869794),
  (0x37f5c377, 1860930014),
  (0x38028e89, 1862606522),
  (0x38679055, 1875846627),
  (0x386f259a, 1876840645),
  (0x38ca1be2, 1888763832),
  (0x3916772b, 1898772263),
  (0x395b5b3e, 1907804475),
  (0x39f17bbc, 1927488744),
  (0x3a0985d4, 1930635552),
  (0x3a5aeee7, 1941317759),
  (0x3a5fb94e, 1941946524),
  (0x3ad07184, 1956735603),
  (0x3ad81c27, 1957743069),
  (0x3af0e56e, 1961000889),
  (0x3c2df329, 2002704581),
  (0x3c419978, 2005326197),
  (0x3c70b2ce, 2011630110),
  (0x3c7c14b2, 2013157823),
  (0x3ca716f5, 2018745875),
  (0x3cbdc3a5, 2021821155),
  (0x3cbe36a9, 2021882223),
  (0x3cd2bcd8, 2024677398),
  (0x3d4330fb, 2039822442),
  (0x3d64d678, 2044596491),
  (0x3e25b6a5, 2071333117),
  (0x3e3b1d21, 2074901634),
  (0x3e493cc6, 2077306346),
  (0x3e60b687, 2080882366),
  (0x3eada244, 2092398203),
  (0x3f61e401, 2121170426),
  (0x3f9f5c2d, 2132590949),
  (0x4032ad26, 2154064526),
  (0x407a7cf4, 2163536916),
  (0xb34aa765, 1704283849),
  (0xb3caa765, 1721061064),
  (0xb3f83306, 1727030792),
  (0xb44aa765, 1737838278),
  (0xb4783306, 1743808005),
  (0xb4bd90bb, 1752899950),
  (0xb5a42b1d, 1783125540),
  (0xb6242b1d, 1799902735),
  (0xb666c879, 1808634015),
  (0xb66c4759, 1809354331),
  (0xb6d32ea6, 1822842049),
  (0xb6ec4759, 1826131460),
  (0xb7b0a46f, 1851869017),
  (0xb7f5c377, 1860928509),
  (0xb8028e89, 1862605673),
  (0xb8679055, 1875843952),
  (0xb86f259a, 1876837794),
  (0xb8ca1be2, 1888759759),
  (0xb916772b, 1898767748),
  (0xb95b5b3e, 1907794876),
  (0xb9f17bbc, 1927465479),
  (0xba0985d4, 1930620463),
  (0xba5aeee7, 1941279516),
  (0xba5fb94e, 1941906587),
  (0xbad07184, 1956666268),
  (0xbad81c27, 1957668542),
  (0xbaf0e56e, 1960908286),
  (0xbc2df329, 2002318302),
  (0xbc419978, 2004847722),
  (0xbc70b2ce, 2010890521),
  (0xbc7c14b2, 2012346632),
  (0xbca716f5, 2018033088),
  (0xbcbdc3a5, 2020901808),
  (0xbcbe36a9, 2020958516),
  (0xbcd2bcd8, 2023543625),
  (0xbd64d678, 2041923796),
  (0xbe25b6a5, 2065748374),
  (0xbe3b1d21, 2067789825),
  (0xbe493cc6, 2069087533),
  (0xbe60b687, 2071157918),
  (0xbe8e7062, 2075977218),
  (0xbe9f431c, 2078372869),
  (0xbeada244, 2080253225),
  (0xbf84ad16, 2084462512),
  (0xbfeff58d, 2060657994),
  (0xc060f422, 1955944552),
  (0xc0925885, 1852857356),
  (0xc09f7c81, 1805696654),
  (0xc0d76985, 1559278776),
  (0xc13ced3a, 420495983)
-- END gelufCellNear
]

/-- **The axiom**, decided by `tools/tmd/tmd_gatef_cell.c gelu 48`: for every binary32 `x` with
`2^-26 ≤ |x|, -14.375 < x < 6`, either `x` is listed with the cell of `|gelu x|`, or `|gelu x|` lies in a
cell with the margin `2^-48·|gelu x|` on both sides (`Mathri.Special.Silu.ActCell`). -/
axiom geluf_cell : Mathri.Special.Silu.ActCell Mathri.Special.Gelu.gelu (-(115 / 8)) (6) gelufCellNear

end Mathri.TMD
