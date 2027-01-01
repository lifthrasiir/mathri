/-
The axiom of the CellPoly `expm1f` (docs/expm1f.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 input by
`tools/tmd/gen_expm1f_cell.c 1 48` with MPFR.

The program uses the cell of `|e^x - 1|`, so the axiom covers the words of `x` from `2^-25` up
(`0x33000000`; below, the program has its own path) to the overflow threshold `0x42b17218`, and
from `-2^-25` (`0xb3000000`) down to `-18` (`0xc1900000`), exclusive. For each, either `x` is
listed with the cell `n` that holds `|e^x - 1|`, or that cell holds every real within
`2^-48·|e^x - 1|` of it (`Mathri.TMD.HypCell`). A real of the sign of `e^x - 1` in the cell rounds
like `e^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o gen_expm1f_cell tools/tmd/gen_expm1f_cell.c -lmpfr -lgmp -lpthread
    ./gen_expm1f_cell 1 48 | diff - <(sed -n "/^-- BEGIN expm1fCellNear/,/^-- END expm1fCellNear/p" \
      Mathri/Expm1/F32/CR/TMD.lean)
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.TMD

@[expose] public section

namespace Mathri.TMD

/-- The inputs whose `|e^x - 1|` lies within `2^-48·|e^x - 1|` of the 25-bit grid, with its cell
(words of both signs). -/
def expm1fCellNear : List (Nat × Nat) := [
-- BEGIN expm1fCellNear
  (0x337fffff, 1728053246),
  (0x33b504f3, 1735002598),
  (0x34000000, 1744830465),
  (0x343504f3, 1751779816),
  (0x345db3d7, 1757112241),
  (0x34ca62c1, 1771357574),
  (0x350f1bbc, 1780365180),
  (0x3566c158, 1791853245),
  (0x3577def3, 1794096628),
  (0x35a953fb, 1800579076),
  (0x35bffffd, 1803550731),
  (0x35c542de, 1804240335),
  (0x36322b1b, 1818515028),
  (0x363ffffa, 1820327959),
  (0x3699776c, 1832054533),
  (0x36bffff4, 1837105199),
  (0x373fffe8, 1853882463),
  (0x378fffe5, 1864368235),
  (0x37b61385, 1869359117),
  (0x37bfffd0, 1870659775),
  (0x37deda6d, 1874703966),
  (0x37efffb5, 1876951339),
  (0x380fffca, 1881145559),
  (0x383fffa0, 1887437183),
  (0x3846e012, 1888338573),
  (0x387588a4, 1894454517),
  (0x3a254e7a, 1951053733),
  (0x3a85f83f, 1963725711),
  (0x3ae8f114, 1976716338),
  (0x3b234e53, 1984365800),
  (0x3b2401fd, 1984458019),
  (0x3b643f1b, 1992903155),
  (0x3bf20591, 2011551200),
  (0x3c6cfec2, 2027777885),
  (0x3ca04fc0, 2034485217),
  (0x3cbc3c2a, 2038223902),
  (0x3cca0bea, 2040077848),
  (0x3dc252dd, 2073538262),
  (0x3dcaae2a, 2074745064),
  (0x3e17cdfe, 2085045429),
  (0x3e35bec5, 2089664099),
  (0x3f0923fe, 2120930454),
  (0x3fe67199, 2168672076),
  (0x3ffe02ee, 2173803533),
  (0x4001b249, 2175113768),
  (0x4025c4e1, 2190122225),
  (0x40315b33, 2195671289),
  (0x4034d02b, 2197530946),
  (0x4071a3d1, 2220162915),
  (0x40dd70cb, 2298063712),
  (0x4178966e, 2505393245),
  (0x41ccf7a2, 2750617582),
  (0x4283070f, 3714985583),
  (0x4288942b, 3782166922),
  (0x42a28a1b, 4096779795),
  (0xb3800000, 1728053247),
  (0xb3b504f3, 1735002597),
  (0xb4000000, 1744830462),
  (0xb45db3d8, 1757112236),
  (0xb577def8, 1794096609),
  (0xb5c00003, 1803550708),
  (0xb6400006, 1820327912),
  (0xb675cbfc, 1827379133),
  (0xb6c0000c, 1837105104),
  (0xb7400018, 1853882272),
  (0xb75edace, 1857926361),
  (0xb790001b, 1864368020),
  (0xb7c00030, 1870659392),
  (0xb7f0004b, 1876950740),
  (0xb8100036, 1881145128),
  (0xb8400060, 1887436416),
  (0xb846e0e0, 1888337750),
  (0xb85edb2f, 1891480406),
  (0xb87589de, 1894453262),
  (0xb8c1a998, 1904430748),
  (0xb9649aa1, 1925785727),
  (0xbab7049b, 1970128849),
  (0xbacb1bed, 1972758354),
  (0xbb01fe32, 1979955820),
  (0xbb101e67, 1981803451),
  (0xbb64aec5, 1992855935),
  (0xbb7b3b6c, 1995800731),
  (0xbc6ca2b1, 2027282083),
  (0xbc744e25, 2028272723),
  (0xbcd475d0, 2040755491),
  (0xbcde0d30, 2041979740),
  (0xbce43ec3, 2042769546),
  (0xbcf17532, 2044452409),
  (0xbd203889, 2050638174),
  (0xbd3d44be, 2054286505),
  (0xbdb4065d, 2069409215),
  (0xbdc1c6cb, 2071054467),
  (0xbe376672, 2085606477),
  (0xbe4841f9, 2087438585),
  (0xbea82076, 2099158915),
  (0xbecbb365, 2102402547),
  (0xbed67f95, 2103343311),
  (0xbf4677b7, 2115251861),
  (0xbfbd612e, 2123064573),
  (0xc0171d89, 2127541944),
  (0xc049440b, 2129261025),
  (0xc0539ef1, 2129476950),
  (0xc0d10e3f, 2130657621),
  (0xc0d7e8ee, 2130667032),
  (0xc0ddf434, 2130673814),
  (0xc0e16ec4, 2130677173),
  (0xc167034f, 2130706414),
  (0xc169ee19, 2130706416),
  (0xc1851592, 2130706430)
-- END expm1fCellNear
]

/-- **The axiom of `expm1f`**, decided by `tools/tmd/gen_expm1f_cell.c 1 48`: the positive inputs, then
the negative ones. -/
axiom expm1f_cell :
    HypCell (fun v => |Real.exp v - 1|) 0x33000000 0x42b17218 expm1fCellNear ∧
      HypCell (fun v => |Real.exp v - 1|) 0xb3000000 0xc1900000 expm1fCellNear

end Mathri.TMD
