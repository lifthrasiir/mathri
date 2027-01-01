/-
The axioms of `mathri_asinf_in` and `mathri_acosf_in`: the strict table-maker's dilemma, decided
for every binary32 input of their domains by `tools/tmd/tmd_atanf.c <f> in` with MPFR (`tools/tmd/tmd_in.h`).

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the words
of `RD(F)` and `RU(F)`, which differ only when `F` is no binary32, or no binary32 at all lies within
`b(F) = 12·2^-53·|F| + 2^-150` of `F` (`12·2^-53·|F|` bounds the error of the binary64 kernels,
`Mathri.TMD.atanfB`; the `2^-150` keeps `+0` out of reach, so the kernel's value never rounds to
zero). The enumerated words:
- `asin`: `2^-12 ≤ x ≤ 1` (negative inputs follow as `asin` is odd; below `2^-12` the program takes
  its own path);
- `acos`: every finite `x` with `|x| ≤ 1` but `1` (where `arccos 1 = 0`, the program's own path).

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_atanf tools/tmd/tmd_atanf.c -lmpfr -lgmp -lpthread
    for f in asin acos; do
      ./tmd_atanf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
        Mathri/Atan/F32/IN/TMD.lean)
    done
-/
module

public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The error bound of the binary64 kernels (`Mathri.Atan.atB`). -/
noncomputable def atanfB (F : ℝ) : ℝ := 12 / 2 ^ 53 * |F|

/-- The half-width of the interval free of binary32 values. -/
noncomputable def arcInB (F : ℝ) : ℝ := atanfB F + 1 / 2 ^ 150

/-- The statement of an axiom, for a function `g`, the enumerated inputs `dom` and a list of hard
cases with the words of their ends. -/
def ArcInTMD (g : ℝ → ℝ) (dom : ℝ → Prop) (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (g (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ g (val x))
    | none => ∀ y : Binary32, Fin32 y → arcInB (g (val x)) < |val y - g (val x)|

/-- The inputs with a binary32 within `b` of `arcsin x`, with the words of the ends. -/
def asinfInHard : List (Nat × Nat × Nat) := [
-- BEGIN asinfInHard
  (0x3afa8d28, 0x3afa8d31, 0x3afa8d32),
  (0x3b5637dc, 0x3b5637f4, 0x3b5637f5),
  (0x3f2ab445, 0x3f3adc51, 0x3f3adc52),
  (0x3f7741b6, 0x3fa7832a, 0x3fa7832b)
-- END asinfInHard
]

/-- The inputs with a binary32 within `b` of `arccos x`, with the words of the ends. -/
def acosfInHard : List (Nat × Nat × Nat) := [
-- BEGIN acosfInHard
  (0x33a22169, 0x3fc90fd9, 0x3fc90fda),
  (0x39825a22, 0x3fc907b5, 0x3fc907b6),
  (0x39826a22, 0x3fc907b3, 0x3fc907b4),
  (0x3af67e7f, 0x3fc8d23a, 0x3fc8d23b),
  (0x3b07073e, 0x3fc8cc57, 0x3fc8cc58),
  (0x3b4e172e, 0x3fc8a8ce, 0x3fc8a8cf),
  (0x3ca68279, 0x3fc675c4, 0x3fc675c5),
  (0x3cb2594d, 0x3fc64666, 0x3fc64667),
  (0xb33bbd2e, 0x3fc90fda, 0x3fc90fdb),
  (0xb33bbd2f, 0x3fc90fdb, 0x3fc90fdc),
  (0xba35daee, 0x3fc92695, 0x3fc92696),
  (0xbb830047, 0x3fc992db, 0x3fc992dc),
  (0xbb8f3240, 0x3fc99f0c, 0x3fc99f0d),
  (0xbca13ead, 0x3fcb94df, 0x3fcb94e0),
  (0xbe747069, 0x3fe7ea29, 0x3fe7ea2a),
  (0xbeebd043, 0x400329fb, 0x400329fc)
-- END acosfInHard
]

/-- **The axiom of `asinf_in`**, decided by `tools/tmd/tmd_atanf.c asin in`. -/
axiom asinf_in_tmd : ArcInTMD Real.arcsin (fun t => 1 / 4096 ≤ t ∧ t ≤ 1) asinfInHard

/-- **The axiom of `acosf_in`**, decided by `tools/tmd/tmd_atanf.c acos in`. -/
axiom acosf_in_tmd : ArcInTMD Real.arccos (fun t => |t| ≤ 1 ∧ t ≠ 1) acosfInHard

end Mathri.TMD
