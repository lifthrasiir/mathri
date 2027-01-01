/-
The axiom of `mathri_log10f_cr` (docs/cellpoly.md, docs/log10f.md): the table-maker's dilemma on the
25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every positive
finite binary32 input with MPFR by `tools/tmd/tmd_log10f_cell.c log10f 48 50` (`tools/tmd/tmd_log2f_cell.c`
with `mpfr_log10`), as `Mathri.TMD.logf_cell` for `logf`.

For a finite binary32 `x > 0` other than the powers of ten `10^k` (`k = 0 … 10`, `log10fExact`),
either `x` is listed in `log10fCellNear` with the cell `n` that holds `|log10 x|`, or the cell of
`|log10 x|` holds every real within `b(x)` of it, `b(x) = 2^-48·|log10 x|` when `|x - 1| < 1/32` and
`2^-50·|log10 x|` otherwise. At `10^k`, `log10 x = k` is a binary32 and the program returns it.

Audit: the list between the markers is the tool's output, byte for byte (92 inputs),

    cc -O2 -o tmd_log10f_cell tools/tmd/tmd_log10f_cell.c -lmpfr -lgmp -lpthread
    ./tmd_log10f_cell log10f 48 50 | diff - <(sed -n '/^-- BEGIN log10fCellNear/,/^-- END log10fCellNear/p' Mathri/Log10/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The words of the powers of ten `10^0 … 10^10`, the binary32 inputs whose `log10` is exact. -/
def log10fExact : List Nat :=
  [0x3f800000, 0x41200000, 0x42c80000, 0x447a0000, 0x461c4000, 0x47c35000, 0x49742400, 0x4b189680,
   0x4cbebc20, 0x4e6e6b28, 0x501502f9]

/-- The inputs whose `|log10 x|` lies within `log10fCellB` of the 25-bit grid, with the cell of
`|log10 x|`. -/
def log10fCellNear : List (Nat × Nat) := [
-- BEGIN log10fCellNear
  (0x000ac743, 2218264853),
  (0x006bc89e, 2217740565),
  (0x00f6579b, 2217552354),
  (0x014cb7a7, 2217436671),
  (0x0225f259, 2217168827),
  (0x02ef8ace, 2216927421),
  (0x058ecd6a, 2216098242),
  (0x08aea356, 2215105459),
  (0x0a4d4ce8, 2214595149),
  (0x0ab667dd, 2214335978),
  (0x0afd720b, 2214186194),
  (0x0c005011, 2213549210),
  (0x0e10c607, 2212231632),
  (0x0efeee7a, 2211658309),
  (0x10b88aec, 2210542841),
  (0x11a312a0, 2209967860),
  (0x120b93dc, 2209723054),
  (0x1266ada7, 2209494265),
  (0x134bd748, 2208919284),
  (0x13ae78d3, 2208674478),
  (0x13b57a47, 2208656550),
  (0x13f9337a, 2208512134),
  (0x14fecd1a, 2207870708),
  (0x152b622c, 2207735654),
  (0x15964dc5, 2207479769),
  (0x16d63ab7, 2206687078),
  (0x19027bfb, 2205334593),
  (0x1944e975, 2205147198),
  (0x1b89399f, 2203733392),
  (0x1c7da337, 2203137999),
  (0x1eac122f, 2201736426),
  (0x23426d13, 2198839928),
  (0x262ca79a, 2196184888),
  (0x2846c871, 2193531319),
  (0x2ac912ee, 2190364354),
  (0x2b1b73f9, 2189967418),
  (0x2bb4e779, 2189198017),
  (0x2bf061b3, 2188939117),
  (0x2f149212, 2184958217),
  (0x3074d8a9, 2183240606),
  (0x33210088, 2178631087),
  (0x338b405a, 2177632852),
  (0x33b5ebfc, 2177145954),
  (0x34c940aa, 2174436783),
  (0x356366fb, 2172951650),
  (0x3761f9f0, 2167912663),
  (0x38fa7135, 2163614289),
  (0x390d3c36, 2163175855),
  (0x422b4031, 2141302460),
  (0x427a28e9, 2144063738),
  (0x43079cce, 2148593458),
  (0x433a3089, 2149748197),
  (0x45bdedc8, 2162446751),
  (0x499271d9, 2172981089),
  (0x4d255fa5, 2181539438),
  (0x4d4f2874, 2181744614),
  (0x4dff4ddc, 2182566248),
  (0x4f134f83, 2183959315),
  (0x544d0a0d, 2190573529),
  (0x552e7c7f, 2191689182),
  (0x56f8c876, 2193906184),
  (0x581e1706, 2195387138),
  (0x5d610fe9, 2199918594),
  (0x5dec2aef, 2200256182),
  (0x5f3315a3, 2201077141),
  (0x604df02c, 2201772072),
  (0x610567e4, 2202205656),
  (0x620e5703, 2202866481),
  (0x62a6c1dd, 2203254232),
  (0x6307980c, 2203475676),
  (0x63bf4495, 2203947988),
  (0x63ce2f36, 2203982186),
  (0x64a97e0f, 2204524252),
  (0x65716a23, 2205000980),
  (0x65903d25, 2205082087),
  (0x69c8c583, 2207757905),
  (0x69d61818, 2207787164),
  (0x69f42564, 2207846979),
  (0x6a581bf5, 2208107082),
  (0x6b85cf0f, 2208835740),
  (0x6ef61b7d, 2211007151),
  (0x6f592c3c, 2211265847),
  (0x711016a5, 2212341626),
  (0x73600019, 2213805166),
  (0x73cb20d6, 2214076276),
  (0x794bbe6a, 2216071173),
  (0x7956ba5e, 2216083130),
  (0x7b9eda50, 2216803635),
  (0x7d4690e4, 2217327923),
  (0x7e919e0b, 2217730785),
  (0x7ef8351d, 2217852211),
  (0x7f6362e7, 2217990089)
-- END log10fCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def log10fCellB (x : ℝ) : ℝ :=
  (if |x - 1| < 1 / 32 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |Real.logb 10 x|

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values `x > 0` are
exactly the words the tool enumerates. -/
def Log10fCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → ExecFloat.Binary.toNatBits x ∉ log10fExact →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |Real.logb 10 (val x)| ∧ |Real.logb 10 (val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |Real.logb 10 (val x)| - log10fCellB (val x) ∧
        |Real.logb 10 (val x)| + log10fCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tmd_log10f_cell.c log10f 48 50`. -/
axiom log10f_cell : Log10fCell log10fCellNear

end Mathri.TMD
