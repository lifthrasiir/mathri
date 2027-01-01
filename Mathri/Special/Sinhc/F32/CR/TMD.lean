/-
The axioms of the correctly rounded binary32 `sinh(x)/x` and of its interval version: the table-maker's
dilemma, decided for each of the 171,698,926 binary32 `x` from `2^-14` (`0x38800000`) up to the last one below the
overflow threshold (`0x42bbeaed`) by `tools/tmd/tmd_sinhcf.c` with MPFR.

Below `2^-14` the result is 1, which needs no axiom, and the function is even. The margin `2·2^-53·|F|`
bounds the error of a binary64 result within an ulp (`Mathri.Special.Sinhc.F32.CR.ker_close`).

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_sinhcf tools/tmd/tmd_sinhcf.c -lmpfr -lgmp -lpthread
    ./tmd_sinhcf sinhc | diff - <(sed -n "/^-- BEGIN/,/^-- END/p" Mathri/Special/Sinhc/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Sinhc.Spec
public import Mathri.Special.F32.WideTMD

@[expose] public section

namespace Mathri.TMD

/-- The inputs whose `sinh(x)/x` lies too close to a rounding boundary, with the word of its `RN`. -/
def sinhcfHard : List (ℕ × ℕ) := [
-- BEGIN sinhcfHard
  (0x3d97540a, 0x3f801dd3)
-- END sinhcfHard
]

/-- The inputs with a binary32 too close to `sinh(x)/x`, with the words of the ends. -/
def sinhcfInHard : List (ℕ × ℕ × ℕ) := [
-- BEGIN sinhcfInHard
  (0x3a5db3d7, 0x3f800000, 0x3f800001),
  (0x3c20ff1b, 0x3f800086, 0x3f800087)
-- END sinhcfInHard
]

/-- **The axiom of `sinhcf`**, decided by `tools/tmd/tmd_sinhcf.c sinhc`. -/
axiom sinhcf_tmd :
  WideTMD Mathri.Special.Sinhc.sinhcR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x42bbeaed) sinhcfHard

/-- **The axiom of `sinhcf_in`**, decided by the same run. -/
axiom sinhcf_in_tmd :
  WideInTMD Mathri.Special.Sinhc.sinhcR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x42bbeaed) sinhcfInHard

end Mathri.TMD
