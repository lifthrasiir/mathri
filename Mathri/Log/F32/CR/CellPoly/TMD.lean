/-
The axiom of `mathri_logf_cr` (docs/cellpoly.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every positive finite
binary32 input by `tools/tmd/tmd_log2f_cell.c logf 48 50` with MPFR.

For a finite binary32 `x > 0` other than `1`, either `x` is listed in `logfCellNear`
with the cell `n` that holds `|log x|`, or the cell of `|log x|` holds every real within
`b(x)` of it, `b(x) = 2^-48·|log x|` when `|x - 1| < 1/32` and `2^-50·|log x|` otherwise. A
real of the sign of `log x` whose magnitude lies in that cell rounds like `log x` in every mode
(`Mathri.F32.isRound_of_cell_signed`), and the program's result lies within `b(x)` of `log x`
for the inputs that are not listed. At `1` the program returns `+0`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_log2f_cell tools/tmd/tmd_log2f_cell.c -lmpfr -lgmp -lpthread
    ./tmd_log2f_cell logf 48 50 | diff - <(sed -n '/^-- BEGIN logfCellNear/,/^-- END logfCellNear/p' Mathri/Log/F32/CR/CellPoly/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `|log x|` lies within `logfCellB` of the 25-bit grid, with the cell of
`|log x|`. -/
def logfCellNear : List (Nat × Nat) := [
-- BEGIN logfCellNear
  (0x01d5abc5, 2236989529),
  (0x0212e5b3, 2236906051),
  (0x02263f3b, 2236873614),
  (0x022ae487, 2236866388),
  (0x053143c8, 2235766565),
  (0x064cb44b, 2235365428),
  (0x07c060fa, 2234836595),
  (0x0bc682e6, 2233374733),
  (0x0dc8bba4, 2232644999),
  (0x0f61ff63, 2232068809),
  (0x111c87f8, 2231438269),
  (0x1232419f, 2230711851),
  (0x13cfa209, 2229541645),
  (0x145cb6d4, 2229146205),
  (0x14907055, 2229005100),
  (0x158772eb, 2228311975),
  (0x166e30c7, 2227652618),
  (0x16c5ee7a, 2227386280),
  (0x16f8b667, 2227266545),
  (0x18b06f2a, 2225992925),
  (0x1a7499e4, 2224731423),
  (0x1a8446cb, 2224690313),
  (0x1a9a75b2, 2224609027),
  (0x1aaa2b1e, 2224558248),
  (0x1aac80dc, 2224551103),
  (0x1b7679ff, 2224000601),
  (0x1b81ab52, 2223973932),
  (0x1bc5db4c, 2223752391),
  (0x1e88452d, 2221767447),
  (0x1f116ab8, 2221369979),
  (0x20428e11, 2220490536),
  (0x22925ad4, 2218822746),
  (0x22c096e2, 2218678815),
  (0x2423c085, 2217673633),
  (0x277a8e47, 2215270185),
  (0x28e3fa26, 2213866431),
  (0x29e6126b, 2212403204),
  (0x29fd22f8, 2212303026),
  (0x2a1bdf74, 2212084651),
  (0x2c4c24b7, 2208894495),
  (0x2deb7acb, 2206564304),
  (0x2e492984, 2206002651),
  (0x2ecfc35b, 2205241977),
  (0x37f040f5, 2186198519),
  (0x38dcbe38, 2183468871),
  (0x39c31348, 2180603594),
  (0x3bf86ef0, 2167960379),
  (0x3c413d3a, 2166106910),
  (0x3e2b3421, 2143937248),
  (0x40e8ce07, 2147223004),
  (0x41178feb, 2149567438),
  (0x41554e79, 2152434114),
  (0x422e7fb2, 2162378658),
  (0x464d5b2b, 2184149474),
  (0x4665a9a6, 2184384074),
  (0x4c5d65a5, 2199783061),
  (0x4d003f2c, 2200664171),
  (0x4d604ebe, 2201250391),
  (0x4e85f412, 2202890274),
  (0x500ffb03, 2205146420),
  (0x50de2c72, 2206328090),
  (0x50e66c5e, 2206366319),
  (0x51dfc20a, 2207789175),
  (0x54af989d, 2211895928),
  (0x55b9c419, 2213408599),
  (0x58f19e31, 2216318827),
  (0x599bc863, 2216815538),
  (0x5c0630d7, 2218554357),
  (0x5c4920bc, 2218766526),
  (0x5cd69e88, 2219163974),
  (0x5d800341, 2219619872),
  (0x5ee8984e, 2220659778),
  (0x5f64c24a, 2221014468),
  (0x5fc5b6ce, 2221301412),
  (0x6189180c, 2222563076),
  (0x62b467ba, 2223433831),
  (0x6377a05a, 2223963290),
  (0x64e27fa3, 2225006758),
  (0x65d890d3, 2225710065),
  (0x665e7ca6, 2226087616),
  (0x66a8c860, 2226306187),
  (0x66abbd63, 2226315292),
  (0x68318803, 2227422907),
  (0x6914cb96, 2228057148),
  (0x695b140c, 2228259974),
  (0x6cb1ffbb, 2230694966),
  (0x6d1f23eb, 2230999658),
  (0x6f31a8ec, 2231940369),
  (0x71e99003, 2232920608),
  (0x7405dee8, 2233683226),
  (0x773e09de, 2234865296),
  (0x79e7ec37, 2235826030),
  (0x7a17f30a, 2235896886),
  (0x7d98b8f4, 2237170147)
-- END logfCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def logfCellB (x : ℝ) : ℝ :=
  (if |x - 1| < 1 / 32 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |Real.log x|

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values `x > 0` are
exactly the words the tool enumerates. -/
def LogfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x ≠ 1 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |Real.log (val x)| ∧ |Real.log (val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |Real.log (val x)| - logfCellB (val x) ∧
        |Real.log (val x)| + logfCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_log2f_cell.c logf 48 50`. -/
axiom logf_cell : LogfCell logfCellNear

end Mathri.TMD
