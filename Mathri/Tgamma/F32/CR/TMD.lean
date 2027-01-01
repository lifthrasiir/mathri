/-
The axiom of `mathri_tgammaf_cr` (docs/tgamma.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 of the
kernel's domain by `tools/tmd/tmd_tgammaf_cell.c 50 48 46` with MPFR.

For a finite binary32 `x` with `2^-128 < |x|`, `-42.5 ≤ x < 0x1.18522p5`, not a negative integer,
none of the integers `1 … 14` and none of the powers of two `±2^-k`, `k ≥ 41`: either `x` is
listed in `tgammafCellNear` with the cell `n` that holds `|Γ(x)|`, or the cell of `|Γ(x)|` holds
every real within `b(x)·|Γ(x)|` of it, where `b(x)` (`tgB`) is `2^-50` for `|x| < 2^-18`, `2^-48`
for `-2.5 ≤ x < 6.5` and `2^-46` elsewhere: the relative accuracies of the kernel's three paths.
A real of the sign of `Γ(x)` whose magnitude lies in that cell rounds like `Γ(x)` in every mode
(`Mathri.F32.isRound_of_cell_signed`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_tgammaf_cell tools/tmd/tmd_tgammaf_cell.c -lmpfr -lgmp -lpthread
    ./tmd_tgammaf_cell 50 48 46 | diff - <(sed -n '/^-- BEGIN tgammafCellNear/,/^-- END tgammafCellNear/p' Mathri/Tgamma/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `|Γ(x)|` lies within `b(x)·|Γ(x)|` of the 25-bit grid, with the cell of
`|Γ(x)|`. -/
def tgammafCellNear : List (Nat × Nat) := [
-- BEGIN tgammafCellNear
  (0x27ab8be1, 2927495135),
  (0x27ad1367, 2927273897),
  (0x27b84a93, 2925763685),
  (0x27c23dc3, 2924569877),
  (0x27d0ac19, 2923040727),
  (0x27d0dd0d, 2923021883),
  (0x27d25d25, 2922875219),
  (0x27d43d43, 2922694805),
  (0x27dc23dd, 2921968523),
  (0x27de86a9, 2921759334),
  (0x27e05475, 2921604130),
  (0x27e1368b, 2921529052),
  (0x27e25473, 2921434948),
  (0x27ec7ec7, 2920619272),
  (0x27ee4bc5, 2920482034),
  (0x27f00ff1, 2920349422),
  (0x27f02a3b, 2920341772),
  (0x27f0ff0f, 2920280080),
  (0x27fc3237, 2919488632),
  (0x27fe01ff, 2919367168),
  (0x27ffffff, 2919235584),
  (0x28069913, 2917590756),
  (0x2807cc45, 2917308786),
  (0x284a6691, 2906901278),
  (0x2956d764, 2872118062),
  (0x296071f9, 2871262647),
  (0x297ffffd, 2868903938),
  (0x29bf3621, 2857811378),
  (0x29dc362e, 2854853320),
  (0x29de9bd0, 2854643306),
  (0x2dee534e, 2719153216),
  (0x2dfc111e, 2718170776),
  (0x2fa23a9e, 2660497635),
  (0x30c67ca9, 2622107017),
  (0x3688cb45, 2430539145),
  (0x36a87886, 2424635653),
  (0x36b9b414, 2422269912),
  (0x371fe89a, 2409223413),
  (0x37935fa3, 2394730561),
  (0x37c2807d, 2387669038),
  (0x37d0ea33, 2386145619),
  (0x37e0069f, 2384758907),
  (0x3a25c11a, 2307603577),
  (0x3a85fd6a, 2296959689),
  (0x3abba621, 2287793602),
  (0x3b1e28d7, 2275265190),
  (0x3b33ba13, 2272006485),
  (0x3b6238a7, 2267095028),
  (0x3bec3a79, 2249476416),
  (0x3c42566a, 2236544792),
  (0x3c5e1a7c, 2233782357),
  (0x3c7bb570, 2231508368),
  (0x3c96c6bc, 2226007746),
  (0x3d937415, 2192318161),
  (0x3e6fcd20, 2163296671),
  (0x3e7775f1, 2162230813),
  (0x3e888b11, 2159114026),
  (0x3ebd116b, 2150909901),
  (0x3eccfc34, 2149296482),
  (0x3f843a64, 2130101816),
  (0x405900b3, 2155466594),
  (0x40d0ed6a, 2268021431),
  (0x410de07c, 2379920987),
  (0x4142f558, 2564758485),
  (0x4150ef40, 2617819464),
  (0x415c175c, 2659838041),
  (0x41972184, 3003721457),
  (0x41ae7df4, 3213752545),
  (0x41af750f, 3223317827),
  (0x41b43377, 3267280552),
  (0x41b465a4, 3269585266),
  (0x41c3cfb3, 3414953250),
  (0x41cd3564, 3507085137),
  (0x41ddca2d, 3670229893),
  (0x41e886d1, 3778220906),
  (0x41ee77fe, 3839058715),
  (0x41f7cd17, 3934284156),
  (0x420920c1, 4212764618),
  (0xa7c100c1, 2924711744),
  (0xa96401c8, 2870963721),
  (0xaa718c03, 2836353376),
  (0xad573cd9, 2737863523),
  (0xae1e6891, 2711467803),
  (0xaf85faf4, 2666079622),
  (0xb18759f8, 2598646014),
  (0xb25d797f, 2569529427),
  (0xb2b278ac, 2557424916),
  (0xb2cbe92d, 2554422583),
  (0xb374249d, 2534174414),
  (0xb3836bac, 2532486268),
  (0xb4cec13b, 2487023997),
  (0xb50b4c06, 2480306716),
  (0xb6072a66, 2447694730),
  (0xb63befb3, 2438772451),
  (0xb7ae08f6, 2390266507),
  (0xb9adf9a3, 2323170570),
  (0xba268ee2, 2307497439),
  (0xbab2f549, 2288942961),
  (0xbb155062, 2276949586),
  (0xbbb9b61b, 2254573236),
  (0xbc571cd6, 2234713402),
  (0xbd745227, 2199288019),
  (0xbd99da31, 2193555047),
  (0xbd9ad9ef, 2193376123),
  (0xbda9dcb0, 2190942810),
  (0xbde7e7a1, 2184254408),
  (0xbe090d16, 2181457989),
  (0xbe58ee6e, 2170802752),
  (0xbee0f572, 2161004952),
  (0xbee66327, 2160833535),
  (0xbf54c45a, 2175186155),
  (0xbf96e682, 2170180455),
  (0xbfd0a556, 2150341241),
  (0xbfd40b6b, 2150735408),
  (0xc025335e, 2127090555),
  (0xc0505837, 2114722954),
  (0xc0521de8, 2111731051),
  (0xc0550ae7, 2107046853),
  (0xc067d177, 2096530700),
  (0xc06b494b, 2096837269),
  (0xc08fc5d2, 2062644675),
  (0xc0a4690d, 2056476822),
  (0xc0a9a1ce, 2033843184),
  (0xc0b9e1f2, 2020140486),
  (0xc0bc7a4e, 2030236849),
  (0xc0be659f, 2046092600),
  (0xc0ca1d1e, 1987505217),
  (0xc0f37ba9, 1921846145),
  (0xc0fda374, 1939885142),
  (0xc11e0302, 1821945313),
  (0xc13d4d0b, 1700065355),
  (0xc141e40c, 1691130345),
  (0xc14d3802, 1638094174),
  (0xc190da6c, 1295711972),
  (0xc19487cb, 1236751973),
  (0xc1b0985f, 1013552760),
  (0xc1fe8191, 213327729),
  (0xc2051108, 84119589)
-- END tgammafCellNear
]

/-- The relative accuracy of the kernel at `x`. -/
noncomputable def tgB (x : ℝ) : ℝ :=
  if |x| < 1 / 2 ^ 18 then 1 / 2 ^ 50 else if -5 / 2 ≤ x ∧ x < 13 / 2 then 1 / 2 ^ 48 else 1 / 2 ^ 46

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values it covers
are exactly the words the tool enumerates; `574097/16384 = 0x1.18522p5`. -/
def TgammafCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 128 < |val x| → -85 / 2 ≤ val x → val x < 574097 / 16384 →
    (∀ n : ℕ, val x ≠ -(n : ℝ)) → (∀ n : ℕ, 1 ≤ n → n ≤ 14 → val x ≠ n) →
    (∀ k : ℕ, 41 ≤ k → |val x| ≠ 1 / 2 ^ k) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |Real.Gamma (val x)| ∧ |Real.Gamma (val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |Real.Gamma (val x)| - tgB (val x) * |Real.Gamma (val x)| ∧
        |Real.Gamma (val x)| + tgB (val x) * |Real.Gamma (val x)| < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_tgammaf_cell.c 50 48 46`. -/
axiom tgammaf_cell : TgammafCell tgammafCellNear

end Mathri.TMD
