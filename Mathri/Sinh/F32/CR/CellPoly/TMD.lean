/-
The axioms of the CellPoly programs of `sinhf`, `coshf` and `tanhf` (docs/sinhf.md): the
table-maker's dilemma on the 25-bit grid (binary32's values and their midpoints,
`Mathri.F32.g25`), decided for every binary32 input by `tools/tmd/tmd_sinhf_cell.c <f> 1 48` with MPFR.

The functions are odd or even and the programs use the cell of `|F(x)|`, so the axioms cover the
words of positive `x`, from `2^-12` (`0x39800000`; below, the programs have their own path) to the
overflow threshold `0x42b2d4fd` (sinh, cosh) or `10` (`0x41200000`, tanh), exclusive. For each,
either `x` is listed with the cell `n` that holds `F(x)`, or that cell holds every real within
`2^-48·F(x)` of `F(x)`. A real in the cell rounds like `F(x)` in every mode
(`Mathri.F32.roundAt_cell`).

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_sinhf_cell tools/tmd/tmd_sinhf_cell.c -lmpfr -lgmp -lpthread
    for f in sinh cosh tanh; do
      ./tmd_sinhf_cell $f 1 48 | diff - <(sed -n "/^-- BEGIN ${f}fCellNear/,/^-- END ${f}fCellNear/p" \
        Mathri/Sinh/F32/CR/CellPoly/TMD.lean)
    done
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axioms, for a function `F`, the words `[lo, hi)` and a list of near
inputs. -/
def HypCell (F : ℝ → ℝ) (lo hi : Nat) (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, lo ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < hi →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < F (val x) ∧ F (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < F (val x) - 1 / 2 ^ 48 * F (val x) ∧
        F (val x) + 1 / 2 ^ 48 * F (val x) < g25 (n + 1)

/-- The inputs whose `sinh` lies within `2^-48·sinh x` of the 25-bit grid, with its cell. -/
def sinhfCellNear : List (Nat × Nat) := [
-- BEGIN sinhfCellNear
  (0x39e89768, 1943088848),
  (0x3a1285ff, 1948584958),
  (0x3afa8d30, 1978997363),
  (0x3b36aa1f, 1986876509),
  (0x3b5058b6, 1990242713),
  (0x3b51d871, 1990439185),
  (0x3b5637f0, 1991012369),
  (0x3b7a8d2d, 1995774633),
  (0x3be4e611, 2009713942),
  (0x3c46f746, 2022568205),
  (0x3c4b8459, 2023164768),
  (0x3ca0584b, 2034283988),
  (0x3d09c4d8, 2048104189),
  (0x3d7304b4, 2061914730),
  (0x3df67f5b, 2079207333),
  (0x3e57e976, 2092107741),
  (0x3e9e10e9, 2101423495),
  (0x3e9eafac, 2101508700),
  (0x3f7df258, 2133438803),
  (0x3f99144c, 2139130404),
  (0x3fcb2f73, 2150362976),
  (0x4114df65, 2337758796),
  (0x411a649f, 2347030627),
  (0x4170dc90, 2477072528),
  (0x4195bc36, 2566946392),
  (0x41b7ee9a, 2669671941),
  (0x41cbf87b, 2730008955),
  (0x4283070f, 3698208367),
  (0x4288942b, 3765389706),
  (0x42a28a1b, 4080002579)
-- END sinhfCellNear
]

/-- **The axiom of `sinhf`**, decided by `tools/tmd/tmd_sinhf_cell.c sinh 1 48`. -/
axiom sinhf_cell : HypCell Real.sinh 0x39800000 0x42b2d4fd sinhfCellNear

/-- The inputs whose `cosh` lies within `2^-48·cosh x` of the 25-bit grid, with its cell. -/
def coshfCellNear : List (Nat × Nat) := [
-- BEGIN coshfCellNear
  (0x39b504f3, 2130706432),
  (0x3a000000, 2130706434),
  (0x3a3504f3, 2130706436),
  (0x3a6f7750, 2130706439),
  (0x3a87c3b6, 2130706440),
  (0x3a9cc470, 2130706443),
  (0x3b0f1bbb, 2130706472),
  (0x3b43f588, 2130706507),
  (0x3b56a995, 2130706521),
  (0x3bbfffee, 2130706719),
  (0x3bd5775c, 2130706787),
  (0x3c485189, 2130707686),
  (0x3d609528, 2130731657),
  (0x3d6d8abe, 2130734652),
  (0x3ea7acd5, 2131614180),
  (0x3f5e4fe6, 2137440221),
  (0x3ff7eadf, 2160406541),
  (0x4002177d, 2163277427),
  (0x40245831, 2174987561),
  (0x40fbfc54, 2303242303),
  (0x4118de5b, 2344142887),
  (0x411a5c18, 2346964544),
  (0x4195bc36, 2566946392),
  (0x41b7ee9a, 2669671941),
  (0x41cbf87b, 2730008955),
  (0x4283070f, 3698208367),
  (0x4288942b, 3765389706),
  (0x42a28a1b, 4080002579)
-- END coshfCellNear
]

/-- **The axiom of `coshf`**, decided by `tools/tmd/tmd_sinhf_cell.c cosh 1 48`. -/
axiom coshf_cell : HypCell Real.cosh 0x39800000 0x42b2d4fd coshfCellNear

/-- The inputs whose `tanh` lies within `2^-48·tanh x` of the 25-bit grid, with its cell. -/
def tanhfCellNear : List (Nat × Nat) := [
-- BEGIN tanhfCellNear
  (0x39e89769, 1943088847),
  (0x3a389ba3, 1953576770),
  (0x3a68976a, 1959866059),
  (0x3a7a8d33, 1962220124),
  (0x3ac37de2, 1971780529),
  (0x3afa8d39, 1978997322),
  (0x3c96ae2e, 2033013673),
  (0x3cb7d5f3, 2037357594),
  (0x3cd41b91, 2041061087),
  (0x3d11300f, 2049065216),
  (0x3d7c3055, 2063056321),
  (0x3d904170, 2065697016),
  (0x3e31ac3f, 2086654586),
  (0x3e9964d0, 2099899706),
  (0x3eee0566, 2109503868),
  (0x3ff8bc7e, 2129357245),
  (0x4011c7e6, 2130008607),
  (0x4013cd84, 2130050918),
  (0x405715ff, 2130625675),
  (0x4058e0a3, 2130630067),
  (0x40a6ef82, 2130704457),
  (0x40acb4d0, 2130705055),
  (0x40c5bde6, 2130706144),
  (0x40c5e8ca, 2130706146)
-- END tanhfCellNear
]

/-- **The axiom of `tanhf`**, decided by `tools/tmd/tmd_sinhf_cell.c tanh 1 48`. -/
axiom tanhf_cell : HypCell Real.tanh 0x39800000 0x41200000 tanhfCellNear

end Mathri.TMD
