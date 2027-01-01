/-
The axioms of `i0f` and `i1f`, `_cr` and `_in` (docs/besseli.md): the table-maker's dilemma on the 25-bit
grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 from `2^-12`
to the overflow threshold by `tools/tmd/tmd_besseli_cell.c` with MPFR.

For such an `x` and the function `F`, either `x` is listed with the cell `n` that holds `F x`, or the
cell of `F x` holds every real within `m·F x` of it, `m = 2^-47` for `x < 8` and `2^-45` from there on: the
error of the kernels (`Mathri.Special.BesselI.besK_err`). `I₀` is even and `I₁` is odd: the negative inputs use the
cell of `|x|`. Below `2^-12` the cell is proved (`Mathri.Special.BesselI.F32.CR.Kernel`).

Audit: each list between its markers is the tool's output, byte for byte, e.g.

    cc -O2 -o tmd_besseli_cell tools/tmd/tmd_besseli_cell.c -lmpfr -lgmp -lm -lpthread
    ./tmd_besseli_cell i0 | diff - <(sed -n '/^-- BEGIN i0fCellNear/,/^-- END i0fCellNear/p' Mathri/Special/BesselI/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.BesselI.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Special.BesselI FloatLib.Floats

/-- The relative margin of the axioms at `x`. -/
noncomputable def besMargin (v : ℝ) : ℝ := if v < 8 then 1 / 2 ^ 47 else 1 / 2 ^ 45

/-- The statement of the axioms, for a function `F`, positive on `[2^-12, hi)`, and a list of near
inputs. The finite binary32 values in `[2^-12, hi)` are exactly the words the tool enumerates. -/
def BesCell (F : ℝ → ℝ) (hi : ℝ) (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x → val x < hi →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < F (val x) ∧ F (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < F (val x) - besMargin (val x) * F (val x) ∧
        F (val x) + besMargin (val x) * F (val x) < g25 (n + 1)

/-- The inputs whose `I₀ x` lies within the margin of the 25-bit grid, with its cell. -/
def i0fCellNear : List (Nat × Nat) := [
-- BEGIN i0fCellNear
  (0x39ffffff, 2130706432),
  (0x3a000000, 2130706433),
  (0x3a3504f3, 2130706433),
  (0x3a5db3d7, 2130706435),
  (0x3addb3d6, 2130706444),
  (0x3afffffe, 2130706447),
  (0x3b2953fb, 2130706460),
  (0x3b2f456c, 2130706461),
  (0x3b5908d4, 2130706477),
  (0x3b68f6a3, 2130706485),
  (0x3b6f774a, 2130706488),
  (0x3b7ffff8, 2130706495),
  (0x3bce2534, 2130706598),
  (0x3bea0f38, 2130706646),
  (0x3bed5166, 2130706652),
  (0x3bffffe0, 2130706687),
  (0x3c1793f5, 2130706791),
  (0x3c3fffca, 2130707007),
  (0x3c8c7482, 2130707664),
  (0x3c9aeae8, 2130707931),
  (0x3cc5dd73, 2130708878),
  (0x3d34222d, 2130714545),
  (0x3d3d7df0, 2130715410),
  (0x3d547675, 2130717718),
  (0x3e833c01, 2130983124),
  (0x3ef172b0, 2131652231),
  (0x3f2b69bb, 2132640260),
  (0x3f3ba169, 2133036351),
  (0x3f5f5bdd, 2134054502),
  (0x3f5fa1fd, 2134063109),
  (0x3f726fc7, 2134684241),
  (0x3f89672b, 2135899035),
  (0x3f91f2f7, 2136618957),
  (0x3fa08672, 2137980605),
  (0x3fcc932c, 2143257038),
  (0x40519be3, 2173132919),
  (0x40747377, 2184555905),
  (0x4077e937, 2185518720),
  (0x40dc19a4, 2251112229),
  (0x40ddaca2, 2252030763),
  (0x4102b5dd, 2280982005),
  (0x41281a87, 2333914793),
  (0x412f81d4, 2344245519),
  (0x4132a754, 2349518007),
  (0x4144e1f9, 2374802363),
  (0x41581289, 2402925137),
  (0x415914c6, 2404211178),
  (0x416129c7, 2416909669),
  (0x41644391, 2420559511),
  (0x416a6d06, 2430197165),
  (0x4174e2c0, 2445118427),
  (0x417f5f51, 2460221063),
  (0x4181b315, 2467034129),
  (0x418c5272, 2498078629),
  (0x41a16f50, 2559299510),
  (0x41abbf4d, 2589723886),
  (0x41afaba3, 2602103469),
  (0x41ba8ce4, 2634642964),
  (0x41cef6c8, 2694049737),
  (0x41d4154d, 2709146511),
  (0x41f01fc5, 2792462001),
  (0x42069115, 2878974381),
  (0x42120fb9, 2947737684),
  (0x421a6790, 2997459591),
  (0x421c5ae6, 3008912159),
  (0x421d941c, 3016867049),
  (0x422bedca, 3103228941),
  (0x423270c6, 3141181660),
  (0x423f9deb, 3221183452),
  (0x4246b7f8, 3262281968),
  (0x4255e5ba, 3354400059),
  (0x4269a01a, 3472952349),
  (0x42767d62, 3548766868),
  (0x427c91be, 3585618118),
  (0x4289f34c, 3726162744),
  (0x428db6e6, 3771118129),
  (0x4290c116, 3808499629),
  (0x42989d6e, 3901648312),
  (0x42ae9b86, 4166187501),
  (0x42b2adec, 4215328914)
-- END i0fCellNear
]

/-- The inputs whose `I₁ x` lies within the margin of the 25-bit grid, with its cell. -/
def i1fCellNear : List (Nat × Nat) := [
-- BEGIN i1fCellNear
  (0x39ffffff, 1929379838),
  (0x3a214518, 1933740593),
  (0x3a4b2ff5, 1939234795),
  (0x3a689768, 1943088850),
  (0x3a800000, 1946157058),
  (0x3a9285ff, 1948584961),
  (0x3ab89ba2, 1953576778),
  (0x3af4daed, 1961473511),
  (0x3b0e55b0, 1964813163),
  (0x3b6d56e7, 1977265665),
  (0x3bbffffa, 1988100191),
  (0x3c024abc, 1996789246),
  (0x3c1bd6d7, 2000137876),
  (0x3c337ff8, 2003239249),
  (0x3c3d9972, 2004563076),
  (0x3c3fffe8, 2004877695),
  (0x3c6eb03e, 2010997690),
  (0x3c8ddc5e, 2015083381),
  (0x3c94978f, 2015965759),
  (0x3cec6340, 2027475737),
  (0x3d1b0f38, 2033593513),
  (0x3d5f8c36, 2042577675),
  (0x3da3d91d, 2051536220),
  (0x3dc4790d, 2055824863),
  (0x3dc65922, 2056071521),
  (0x3df67832, 2062406908),
  (0x3e1b8366, 2067262610),
  (0x3e1e6dc5, 2067648124),
  (0x3e327138, 2070298027),
  (0x3e5f1470, 2076233676),
  (0x3e6c9756, 2078038215),
  (0x3e9bcd58, 2084256151),
  (0x3ea70d92, 2085786204),
  (0x3eee5bff, 2095693886),
  (0x3efb554b, 2097347295),
  (0x3efe9551, 2097580124),
  (0x3f197131, 2101403555),
  (0x3f1c8c4a, 2101868047),
  (0x3fdd5474, 2134574474),
  (0x400a9aa5, 2145044525),
  (0x4026ae1b, 2153911993),
  (0x4090477e, 2196792796),
  (0x40a01e3d, 2206642592),
  (0x40b5c789, 2221727363),
  (0x40c88188, 2235185733),
  (0x4103f14b, 2281224083),
  (0x4106986e, 2284271840),
  (0x410db658, 2294417417),
  (0x4112d571, 2301687261),
  (0x411818d4, 2309030732),
  (0x4122d7fa, 2324404868),
  (0x412a4918, 2335475803),
  (0x4131026e, 2345491902),
  (0x4135406e, 2351526083),
  (0x413bef16, 2361137444),
  (0x41519d0d, 2392392280),
  (0x41527a6d, 2393826276),
  (0x4154512f, 2397136618),
  (0x41772396, 2448276040),
  (0x4190ebd9, 2510068275),
  (0x419c9fd8, 2544709356),
  (0x41a1509c, 2558280987),
  (0x41a2e9f5, 2563650987),
  (0x41ba657e, 2633873317),
  (0x41ca56af, 2680239073),
  (0x41f6aa95, 2811642180),
  (0x41f7c819, 2815557882),
  (0x41ffd9c7, 2839181699),
  (0x4200fd20, 2845349848),
  (0x4211b048, 2944875206),
  (0x42264176, 3068786033),
  (0x423541ea, 3157795749),
  (0x424ac198, 3287428570),
  (0x425854e2, 3368094804),
  (0x425b15a7, 3384546303),
  (0x4264509b, 3440464145),
  (0x427a4d9d, 3572619458),
  (0x42825a20, 3634015943),
  (0x429a4d99, 3922316041),
  (0x42b1a642, 4202583051),
  (0x42b58167, 4249165802)
-- END i1fCellNear
]

/-- The table-maker's dilemma of `i0f`, up to the word `0x42b7cd32`, the first with `I₀ x ≥ 2^128`. -/
axiom i0f_cell : BesCell i0R (12045618 / 131072) i0fCellNear

/-- The table-maker's dilemma of `i1f`, up to the word `0x42b7d002`, the first with `I₁ x ≥ 2^128`. -/
axiom i1f_cell : BesCell i1R (12046338 / 131072) i1fCellNear

end Mathri.TMD
