/-
The axioms of `mathri_sinhf_in`, `mathri_coshf_in` and `mathri_tanhf_in`: the strict table-maker's
dilemma, decided for every binary32 input of their main paths by `tools/tmd_sinhf.c <f> in` with MPFR
(`tools/tmd_in.h`).

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the words
of `RD(F)` and `RU(F)`, which differ only when `F` is no binary32, or no binary32 at all lies within
`b(F) = c·2^-53·|F| + 2^-150` of `F`, where `c·2^-53·|F|` bounds the error of the binary64 kernel of
`mathri_<f>f_cr` (`28` for `sinh`, `6` for `cosh`, `36` for `tanh`, as `Mathri.TMD.sinhf_tmd`) and
the `2^-150` keeps `+0` out of reach. The enumerated words are those of `x ≥ 2^-12` (negative inputs
follow by parity; below, the programs take their own paths):
- `sinh`, `cosh`: up to `0x42b2d4fc`, below the overflow threshold;
- `tanh`: up to `0x411fffff`, below `10`.

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_sinhf tools/tmd_sinhf.c -lmpfr -lgmp -lpthread
    for f in sinh cosh tanh; do
      ./tmd_sinhf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
        Mathri/Sinh/F32/IN/TMD.lean)
    done
-/
module

public import Mathri.Sinh.F32.CR.TMD
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval free of binary32 values, for a kernel bound `c·2^-53·|F|`. -/
noncomputable def hypInB (c F : ℝ) : ℝ := c / 2 ^ 53 * |F| + 1 / 2 ^ 150

/-- The statement of an axiom, for a margin `c`, a function `g`, the enumerated inputs `dom` and a
list of hard cases with the words of their ends. -/
def HypInTMD (c : ℝ) (g : ℝ → ℝ) (dom : ℝ → Prop) (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (g (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ g (val x))
    | none => ∀ y : Binary32, Fin32 y → hypInB c (g (val x)) < |val y - g (val x)|

/-- The inputs with a binary32 within `b` of `sinh x`, with the words of the ends. -/
def sinhfInHard : List (Nat × Nat × Nat) := [
-- BEGIN sinhfInHard
  (0x3afa8d30, 0x3afa8d39, 0x3afa8d3a),
  (0x3b5058b6, 0x3b5058cc, 0x3b5058cd),
  (0x3b5637f0, 0x3b563808, 0x3b563809),
  (0x3b7a8d2d, 0x3b7a8d54, 0x3b7a8d55),
  (0x3be4e611, 0x3be4e68b, 0x3be4e68c),
  (0x3c4b8459, 0x3c4b85b0, 0x3c4b85b1),
  (0x3ca0584b, 0x3ca05aea, 0x3ca05aeb),
  (0x3df67f5b, 0x3df717d2, 0x3df717d3),
  (0x3e57e976, 0x3e5983ee, 0x3e5983ef),
  (0x4114df65, 0x45abaf26, 0x45abaf27),
  (0x4170dc90, 0x49d29048, 0x49d29049),
  (0x4195bc36, 0x4c803f2c, 0x4c803f2d),
  (0x41b7ee9a, 0x4f8ffb02, 0x4f8ffb03),
  (0x42a28a1b, 0x7997f309, 0x7997f30a)
-- END sinhfInHard
]

/-- The inputs with a binary32 within `b` of `cosh x`, with the words of the ends. -/
def coshfInHard : List (Nat × Nat × Nat) := [
-- BEGIN coshfInHard
  (0x3b0f1bbb, 0x3f800014, 0x3f800015),
  (0x3bbfffee, 0x3f80008f, 0x3f800090),
  (0x3bd5775c, 0x3f8000b1, 0x3f8000b2)
-- END coshfInHard
]

/-- The inputs with a binary32 within `b` of `tanh x`, with the words of the ends. -/
def tanhfInHard : List (Nat × Nat × Nat) := [
-- BEGIN tanhfInHard
  (0x39e89769, 0x39e89767, 0x39e89768),
  (0x3a389ba3, 0x3a389ba1, 0x3a389ba2),
  (0x3a68976a, 0x3a689765, 0x3a689766),
  (0x3a7a8d33, 0x3a7a8d2e, 0x3a7a8d2f),
  (0x3afa8d39, 0x3afa8d25, 0x3afa8d26),
  (0x3b0151db, 0x3b0151cf, 0x3b0151d0),
  (0x3cb7d5f3, 0x3cb7ce0d, 0x3cb7ce0e),
  (0x3d11300f, 0x3d112080, 0x3d112081),
  (0x3d904170, 0x3d90047c, 0x3d90047d),
  (0x3e31ac3f, 0x3e2fe93d, 0x3e2fe93e),
  (0x3e9964d0, 0x3e94f69d, 0x3e94f69e),
  (0x4011c7e6, 0x3f7aad0f, 0x3f7aad10),
  (0x405715ff, 0x3f7f6245, 0x3f7f6246),
  (0x4058e0a3, 0x3f7f6ad9, 0x3f7f6ada),
  (0x40c5bde6, 0x3f7fff70, 0x3f7fff71)
-- END tanhfInHard
]

/-- **The axiom of `sinhf_in`**, decided by `tools/tmd_sinhf.c sinh in`: from `2^-12` up to
`0x42b2d4fc` (`11719932/131072`). -/
axiom sinhf_in_tmd :
  HypInTMD 28 Real.sinh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) sinhfInHard

/-- **The axiom of `coshf_in`**, decided by `tools/tmd_sinhf.c cosh in`. -/
axiom coshf_in_tmd :
  HypInTMD 6 Real.cosh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) coshfInHard

/-- **The axiom of `tanhf_in`**, decided by `tools/tmd_sinhf.c tanh in`: from `2^-12` up to below
`10`. -/
axiom tanhf_in_tmd : HypInTMD 36 Real.tanh (fun t => 1 / 4096 ≤ t ∧ t < 10) tanhfInHard

end Mathri.TMD
