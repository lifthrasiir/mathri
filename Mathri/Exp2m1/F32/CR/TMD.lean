/-
The axiom of `mathri_exp2m1f_cr` (docs/cellpoly.md, docs/exp2m1f.md): the table-maker's dilemma on
the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every
binary32 input by `tools/tmd/tmd_exp2m1f_cell.c 51 47` with MPFR.

For a finite binary32 `x` with `-25 < x < 128`, `x ≠ 0`, that is no integer at or below `53`,
either `x` is listed in `exp2m1fCellNear` with the cell `n` that holds `|2^x - 1|`, or the cell
of `|2^x - 1|` holds every real within `b(x)` of it, `b(x) = 2^-51·|2^x - 1|` when `|x| < 2^-7`
and `2^-47·|2^x - 1|` otherwise. A real of the sign of `2^x - 1` (that of `x`) whose magnitude
lies in that cell rounds like `2^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`), and
the program's result lies within `b(x)` of `2^x - 1` for the inputs that are not listed. The
integers from `54` to `127` are always listed: `2^x - 1` lies within `2^-x` relatively of the grid
point `2^x`. The
other inputs need no axiom: at an integer from `-25` to `53` the program computes `2^x - 1`
exactly, and below `-25` and from `128` up it returns constants in the cell of `2^x - 1` or
beyond the range.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp2m1f_cell tools/tmd/tmd_exp2m1f_cell.c -lmpfr -lgmp -lpthread
    ./tmd_exp2m1f_cell 51 47 | diff - <(sed -n '/^-- BEGIN exp2m1fCellNear/,/^-- END exp2m1fCellNear/p' Mathri/Exp2m1/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `|2^x - 1|` lies within `exp2m1fCellB` of the 25-bit grid, with the cell of
`|2^x - 1|`. -/
def exp2m1fCellNear : List (Nat × Nat) := [
-- BEGIN exp2m1fCellNear
  (0x284ff562, 1344293551),
  (0x2c96a291, 1486988835),
  (0x2d9b6e47, 1521414674),
  (0x2ece94ff, 1562272300),
  (0x3338428d, 1711202442),
  (0x35e8b690, 1799527405),
  (0x360a69b8, 1803535155),
  (0x388bca4f, 1887672065),
  (0x3af7c704, 1968682930),
  (0x3c1bcfb8, 2008116618),
  (0x3c33dff6, 2012520211),
  (0x3c3c6ddc, 2013676319),
  (0x3c47cddd, 2014718286),
  (0x3c9ecb0e, 2025536826),
  (0x3d1837c5, 2041283878),
  (0x3d2fc50a, 2045683780),
  (0x3d9f3de8, 2059772002),
  (0x3da73947, 2061304733),
  (0x3dc4bfec, 2065304078),
  (0x3dc4c0fe, 2065304485),
  (0x3ddea75d, 2067830630),
  (0x3df32bb7, 2069847535),
  (0x3e0f8967, 2074210684),
  (0x3e41dd49, 2082418477),
  (0x3e72d4fe, 2087576141),
  (0x3ea7097a, 2097403336),
  (0x3eaa8007, 2097798727),
  (0x3ed56eb6, 2102857529),
  (0x3ef47161, 2106698832),
  (0x3f0b54b9, 2111129010),
  (0x3f4746f3, 2121152106),
  (0x3fa7015e, 2138597991),
  (0x3fe69390, 2151556572),
  (0x401380af, 2163763815),
  (0x403349c8, 2172528092),
  (0x407349c8, 2191402460),
  (0x4099a4e4, 2209228252),
  (0x40b9a4e4, 2226529756),
  (0x40d9a4e4, 2243569116),
  (0x40f9a4e4, 2260477404),
  (0x410cd272, 2277320156),
  (0x411cd272, 2294130140),
  (0x412cd272, 2310923740),
  (0x413cd272, 2327709148),
  (0x414cd272, 2344490460),
  (0x415cd272, 2361269724),
  (0x416cd272, 2378047964),
  (0x417cd272, 2394825692),
  (0x41866939, 2411603164),
  (0x418e6939, 2428380508),
  (0x41966939, 2445157788),
  (0x419e6939, 2461935036),
  (0x41a66939, 2478712268),
  (0x41ae6939, 2495489492),
  (0x41b66939, 2512266712),
  (0x41be6939, 2529043930),
  (0x41c66939, 2545821147),
  (0x41f2d599, 2638693040),
  (0x421723a2, 2763590845),
  (0x42580000, 3036676095),
  (0x425c0000, 3053453311),
  (0x42600000, 3070230527),
  (0x42640000, 3087007743),
  (0x42680000, 3103784959),
  (0x426c0000, 3120562175),
  (0x42700000, 3137339391),
  (0x42740000, 3154116607),
  (0x42780000, 3170893823),
  (0x427c0000, 3187671039),
  (0x42800000, 3204448255),
  (0x42820000, 3221225471),
  (0x42840000, 3238002687),
  (0x42860000, 3254779903),
  (0x42880000, 3271557119),
  (0x428a0000, 3288334335),
  (0x428c0000, 3305111551),
  (0x428e0000, 3321888767),
  (0x42900000, 3338665983),
  (0x42920000, 3355443199),
  (0x42940000, 3372220415),
  (0x42960000, 3388997631),
  (0x42980000, 3405774847),
  (0x429a0000, 3422552063),
  (0x429c0000, 3439329279),
  (0x429e0000, 3456106495),
  (0x42a00000, 3472883711),
  (0x42a20000, 3489660927),
  (0x42a40000, 3506438143),
  (0x42a60000, 3523215359),
  (0x42a80000, 3539992575),
  (0x42aa0000, 3556769791),
  (0x42ac0000, 3573547007),
  (0x42ae0000, 3590324223),
  (0x42b00000, 3607101439),
  (0x42b20000, 3623878655),
  (0x42b40000, 3640655871),
  (0x42b60000, 3657433087),
  (0x42b80000, 3674210303),
  (0x42ba0000, 3690987519),
  (0x42bc0000, 3707764735),
  (0x42be0000, 3724541951),
  (0x42c00000, 3741319167),
  (0x42c20000, 3758096383),
  (0x42c40000, 3774873599),
  (0x42c60000, 3791650815),
  (0x42c80000, 3808428031),
  (0x42ca0000, 3825205247),
  (0x42cc0000, 3841982463),
  (0x42ce0000, 3858759679),
  (0x42d00000, 3875536895),
  (0x42d20000, 3892314111),
  (0x42d40000, 3909091327),
  (0x42d60000, 3925868543),
  (0x42d80000, 3942645759),
  (0x42da0000, 3959422975),
  (0x42dc0000, 3976200191),
  (0x42de0000, 3992977407),
  (0x42e00000, 4009754623),
  (0x42e20000, 4026531839),
  (0x42e40000, 4043309055),
  (0x42e60000, 4060086271),
  (0x42e80000, 4076863487),
  (0x42ea0000, 4093640703),
  (0x42ec0000, 4110417919),
  (0x42ee0000, 4127195135),
  (0x42f00000, 4143972351),
  (0x42f20000, 4160749567),
  (0x42f40000, 4177526783),
  (0x42f60000, 4194303999),
  (0x42f80000, 4211081215),
  (0x42fa0000, 4227858431),
  (0x42fc0000, 4244635647),
  (0x42fe0000, 4261412863),
  (0xaad03d26, 1428205100),
  (0xacce1f0f, 1495121580),
  (0xae9abff7, 1554845383),
  (0xb3d85005, 1730928502),
  (0xbb114155, 1972530298),
  (0xbc167951, 2006966407),
  (0xbcb152bc, 2028468591),
  (0xbcdb119c, 2032985472),
  (0xbcf2d535, 2035102709),
  (0xbcf3a937, 2035176415),
  (0xbd373b48, 2046049010),
  (0xbd4f8956, 2048571020),
  (0xbd6c8ab5, 2051109043),
  (0xbd6f3dce, 2051344629),
  (0xbd9dcc49, 2057963515),
  (0xbe1f29de, 2074237607),
  (0xbe83a38a, 2085506714),
  (0xbec2bf89, 2094703621),
  (0xbed3f2ae, 2097076850),
  (0xbf2c7b43, 2105414939),
  (0xbf31fd44, 2106037656),
  (0xbf649805, 2111344595),
  (0xbfed9f43, 2121440033),
  (0xc0001716, 2122326013),
  (0xc010daa4, 2123717428),
  (0xc0344cf0, 2125945527),
  (0xc0440844, 2126691356),
  (0xc0744cf0, 2128325979),
  (0xc08b9617, 2129074749),
  (0xc09a2678, 2129516205),
  (0xc0a3da58, 2129741814),
  (0xc0ab9617, 2129890590),
  (0xc0ba2678, 2130111318),
  (0xc0dc2cb2, 2130421641)
-- END exp2m1fCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def exp2m1fCellB (x : ℝ) : ℝ :=
  (if |x| < 1 / 128 then 1 / 2 ^ 51 else 1 / 2 ^ 47) * |(2 : ℝ) ^ x - 1|

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(-25, 128)` other than `0` and the integers up to `53` are exactly the words the tool
enumerates. -/
def Exp2m1fCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -25 < val x → val x < 128 → val x ≠ 0 →
    (∀ k : ℤ, k ≤ 53 → val x ≠ k) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |(2 : ℝ) ^ val x - 1| ∧ |(2 : ℝ) ^ val x - 1| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |(2 : ℝ) ^ val x - 1| - exp2m1fCellB (val x) ∧
        |(2 : ℝ) ^ val x - 1| + exp2m1fCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_exp2m1f_cell.c 51 47`. -/
axiom exp2m1f_cell : Exp2m1fCell exp2m1fCellNear

end Mathri.TMD
