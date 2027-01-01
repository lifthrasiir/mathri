/-
The axiom of `asecf`, `_cr` and `_in` (docs/asec.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 `1 < |x| < 2^26`
of either sign by `tools/tmd/tmd_asecf_cell.c` with MPFR.

For such an `x`, either `x` is listed with the cell `n` that holds `asec x`, or the cell of `asec x`
holds every real within `2^-50·asec x` of it. A positive real in that cell rounds like `asec x` in
every mode (`Mathri.F32.isRound_of_cell_signed`), and the binary64 `asec_p0` lies within `2^-50·asec x`
of `asec x`. At `-1` and from `2^26` up the cell is proved (`Mathri.Special.Asec.F32.Cell`).

Audit: the list between the markers is the tool's output, byte for byte:

    cc -O2 -o tmd_asecf_cell tools/tmd/tmd_asecf_cell.c -lmpfr -lgmp -lm -lpthread
    ./tmd_asecf_cell 50 | diff - <(sed -n '/^-- BEGIN asecfCellNear/,/^-- END asecfCellNear/p' Mathri/Special/Asec/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Asec.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Special.Asec FloatLib.Floats

/-- The statement of the axiom, for a list of near inputs. The binary32 values with `1 < |x| < 2^26` are
exactly the words the tool enumerates. -/
def AsecCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 < |val x| → |val x| < 2 ^ 26 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < asecR (val x) ∧ asecR (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < asecR (val x) - 1 / 2 ^ 50 * asecR (val x) ∧
        asecR (val x) + 1 / 2 ^ 50 * asecR (val x) < g25 (n + 1)

/-- The inputs whose `asec x` lies within `2^-50·asec x` of the 25-bit grid, with its cell. -/
def asecfCellNear : List (Nat × Nat) := [
-- BEGIN asecfCellNear
  (0x3f9cfb9d, 2117869130),
  (0x4023c553, 2133546924),
  (0x415f442b, 2139079462),
  (0x41b2885d, 2139530770),
  (0x426ca394, 2139999200),
  (0x4367a7e1, 2140210382),
  (0x447576b9, 2140265717),
  (0x456595c4, 2140278237),
  (0x45fa9570, 2140280713),
  (0x460cfe44, 2140280945),
  (0x47b8d9fa, 2140282627),
  (0x48b90f72, 2140282760),
  (0x49dd01fa, 2140282795),
  (0x4a2367a3, 2140282798),
  (0x4c700517, 2140282804),
  (0x4c700518, 2140282805),
  (0xbfc5f02b, 2149782148),
  (0xbfec2f20, 2148687851),
  (0xc0ccf7fa, 2142912846),
  (0xc1fa2de3, 2140819382),
  (0xc712b353, 2140283251),
  (0xc87583b0, 2140282871),
  (0xcbae8a4a, 2140282806)
-- END asecfCellNear
]

/-- **The axiom of `asecf`**, decided by `tools/tmd/tmd_asecf_cell.c 50`. -/
axiom asecf_cell : AsecCell asecfCellNear

end Mathri.TMD
