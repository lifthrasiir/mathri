/-
The axioms of the correctly rounded binary32 `sin(πx)/(πx)` and of its interval version: the table-maker's
dilemma, decided for each of the 310,378,496 binary32 `x` from `2^-14` (`0x38800000`) up to the last one below `2^23`
(`0x4affffff`) by `tools/tmd_sinhcf.c` with MPFR.

Below `2^-14` the result is 1, which needs no axiom; from `2^23` on `x` is an integer, where the function is
0; and the function is even. The margin `2·2^-53·|F|` bounds the error of a binary64 result within an ulp
(`Mathri.Special.Sincpi.F32.CR.ker_close`). At an integer `F = 0`: the first axiom holds with a margin of 0, the
second leaves it out (`Mathri.Special.Sincpi.F32.IN.inDom`).

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_sinhcf tools/tmd_sinhcf.c -lmpfr -lgmp -lpthread
    ./tmd_sinhcf sincpi | diff - <(sed -n "/^-- BEGIN/,/^-- END/p" Mathri/Special/Sincpi/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.F32.WideTMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- The inputs whose `sin(πx)/(πx)` lies too close to a rounding boundary, with the word of its `RN`. -/
def sincpifHard : List (ℕ × ℕ) := [
-- BEGIN sincpifHard
  (0x390d23e4, 0x3f800000),
  (0x40419d08, 0xbc08631b)
-- END sincpifHard
]

/-- The inputs with a binary32 too close to `sin(πx)/(πx)`, with the words of the ends. -/
def sincpifInHard : List (ℕ × ℕ × ℕ) := [
-- BEGIN sincpifInHard
  (0x3abc5ee7, 0x3f7fffc7, 0x3f7fffc8),
  (0x40effe68, 0xbd2dd819, 0xbd2dd818),
  (0x42402c85, 0x3a6c7c5a, 0x3a6c7c5b)
-- END sincpifInHard
]

/-- **The axiom of `sincpif`**, decided by `tools/tmd_sinhcf.c sincpi`. -/
axiom sincpif_tmd :
  WideTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff) sincpifHard

/-- **The axiom of `sincpif_in`**, decided by the same run, which leaves the integers out. -/
axiom sincpif_in_tmd :
  WideInTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff ∧
    ∀ n : ℤ, val (ExecFloat.Binary.ofNatBits w : Binary32) ≠ n) sincpifInHard

end Mathri.TMD
