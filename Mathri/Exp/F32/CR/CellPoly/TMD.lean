/-
The axiom of the CellPoly `mathri_expf_cr` (docs/cellpoly.md, docs/expf.md): the table-maker's
dilemma on the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for
every binary32 input by `tools/tmd_expf.c cell 1 49` with MPFR.

For a finite binary32 `x` with `-150·log 2 < x < 128·log 2` and `2^-26 ≤ |x|`, either `x` is listed
in `expfCellNear` with the cell `n` that holds `e^x`, or the cell of `e^x` holds every real within
`b(x) = 2^-49·e^x` of it. A real in the cell of `e^x` rounds like `e^x` in every mode
(`Mathri.F32.roundAt_cell`), and the program's result lies within `b(x)` of `e^x` for the inputs
that are not listed. The other inputs need no axiom: the program has its own branch for
`|x| < 2^-26`, and `e^x` is never on the grid (`x ≠ 0` is rational).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_expf tools/tmd_expf.c -lmpfr -lgmp -lpthread
    ./tmd_expf cell 1 49 | diff - <(sed -n '/^-- BEGIN expfCellNear/,/^-- END expfCellNear/p' Mathri/Exp/F32/CR/CellPoly/TMD.lean)
-/
module

public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `e^x` lies within `expfCellB` of the 25-bit grid, with the cell of `e^x`. -/
def expfCellNear : List (Nat × Nat) := [
-- BEGIN expfCellNear
  (0x33800000, 2130706433),
  (0x33ffffff, 2130706433),
  (0x343fffff, 2130706435),
  (0x347ffffe, 2130706435),
  (0x34dffffd, 2130706439),
  (0x34fffffc, 2130706439),
  (0x356ffff9, 2130706447),
  (0x357ffff8, 2130706447),
  (0x35bffff7, 2130706455),
  (0x35f7fff1, 2130706463),
  (0x35fffff0, 2130706463),
  (0x363fffee, 2130706479),
  (0x367bffe1, 2130706495),
  (0x367fffe0, 2130706495),
  (0x369fffe7, 2130706511),
  (0x36bfffdc, 2130706527),
  (0x36dfffcf, 2130706543),
  (0x36fdffc1, 2130706559),
  (0x36ffffc0, 2130706559),
  (0x371fffce, 2130706591),
  (0x373fffb8, 2130706623),
  (0x375fff9e, 2130706655),
  (0x377eff81, 2130706687),
  (0x377fff80, 2130706687),
  (0x378fffaf, 2130706719),
  (0x383a3ef1, 2130707177),
  (0x38e69cc1, 2130708276),
  (0x39c6be5b, 2130712793),
  (0x39e5bb1d, 2130713785),
  (0x3ab13d4f, 2130729134),
  (0x3b730a7d, 2130768766),
  (0x3d1a274e, 2131349876),
  (0x3fe67199, 2172866380),
  (0x3ffe02ee, 2177997837),
  (0x4001b249, 2179308072),
  (0x4025c4e1, 2192219377),
  (0x40315b33, 2197768441),
  (0x4195bc36, 2583723608),
  (0x41b7ee9a, 2686449157),
  (0x41cbf87b, 2746786171),
  (0x4288942b, 3782166922),
  (0x42a28a1b, 4096779795),
  (0xb3000000, 2130706431),
  (0xb4800001, 2130706424),
  (0xb5000002, 2130706416),
  (0xb5800004, 2130706400),
  (0xb5c00009, 2130706384),
  (0xb6000008, 2130706368),
  (0xb6400012, 2130706336),
  (0xb6800010, 2130706304),
  (0xb6a00019, 2130706272),
  (0xb6c00024, 2130706240),
  (0xb6e00031, 2130706208),
  (0xb7000020, 2130706176),
  (0xb7200032, 2130706112),
  (0xb7400048, 2130706048),
  (0xb7600062, 2130705984),
  (0xb7800040, 2130705920),
  (0xb7900051, 2130705856),
  (0xb9c5e18f, 2130693769),
  (0xb9f24654, 2130690929),
  (0xba03cc7b, 2130689566),
  (0xbab1e4e4, 2130660922),
  (0xbae0e25c, 2130648910),
  (0xbb32cf64, 2130615005),
  (0xbba3ec4a, 2130538993),
  (0xbbb70ee8, 2130519503),
  (0xbbc3941f, 2130506755),
  (0xbbf0edf1, 2130460625),
  (0xbc2a461a, 2130359516),
  (0xbca55088, 2130036089),
  (0xbea82076, 2121314366),
  (0xbecbb365, 2119692550),
  (0xbed67f95, 2119222168),
  (0xc13d6631, 1843731558),
  (0xc16912cd, 1778017845),
  (0xc236bd8c, 1024494169)
-- END expfCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def expfCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * Real.exp x

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(-150·log 2, 128·log 2)` are exactly the words the tool enumerates. -/
def ExpfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 * Real.log 2 < val x → val x < 128 * Real.log 2 →
    1 / 2 ^ 26 ≤ |val x| →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.exp (val x) ∧ Real.exp (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.exp (val x) - expfCellB (val x) ∧
        Real.exp (val x) + expfCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd_expf.c cell 1 49`. Its statement is also proved, in the
kernel, by `Mathri.TMD.expf_cell_proved` (`Mathri.Exp.F32.CR.CellPoly.TMDProof`, in the optional
target `MathriTMD`). -/
axiom expf_cell : ExpfCell expfCellNear

end Mathri.TMD
