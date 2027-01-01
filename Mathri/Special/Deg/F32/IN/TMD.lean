/-
The axioms of `mathri_sindf_in`, `mathri_cosdf_in` and `mathri_tandf_in`: the strict table-maker's
dilemma, decided for every binary32 input by `tools/tmd/tmd_dif.c` with MPFR (`tools/tmd/tmd_in.h`).

For a finite binary32 `a` with `0 < a < 2^39` where `f(a)` is not rational (`Mathri.TMD.difExactPt`),
and `a ≥ 2^-7` for `cosd`, either `a` is listed together with the words of `RD(f(a))` and `RU(f(a))`,
which differ only when `f(a)` is no binary32, or no binary32 at all lies within `difB (a/180)` of
`f(a)`, the error bound of the kernel, as for `mathri_FN_cr` (`Mathri.TMD.difB`). Negative inputs
follow by parity, inputs from `2^39` on by the period (`Mathri.Special.Deg.dgW_spec`). At the points left out
the program returns the exact value, and below `2^-7`, where `cos(πa/180)` lies too close to `1`,
`cosd` takes its own path.

Audit: each list between the markers is the tool's output, byte for byte, as in
`Mathri.Special.Deg.F32.CR.TMD`, with the markers `BEGIN FNInHard` and `END FNInHard`.
-/
module

public import Mathri.Special.Deg.F32.CR.TMD
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The points the axioms leave out: where the function is `0`, `±1/2`, `±1` or has a pole. -/
def difExactPt : PiFn → ℝ → Prop
  | .sin, X => ∃ n : ℤ, X = 90 * n ∨ X = 180 * n + 30 ∨ X = 180 * n + 150
  | .cos, X => ∃ n : ℤ, X = 90 * n ∨ X = 180 * n + 60 ∨ X = 180 * n + 120
  | .tan, X => ∃ n : ℤ, X = 45 * n

/-- The inputs of `sind` with a binary32 within the bound, with the words of the ends. -/
def sindfInHard : List (Nat × Nat × Nat) := [
-- BEGIN sindfInHard
  (0x39be47f3, 0x36d48bc5, 0x36d48bc6),
  (0x3e5cf570, 0x3b76d00d, 0x3b76d00e),
  (0x3f3026b1, 0x3c44c20b, 0x3c44c20c),
  (0x3fb4917b, 0x3cc9ad23, 0x3cc9ad24)
-- END sindfInHard
]

/-- The inputs of `cosd` with a binary32 within the bound, with the words of the ends. -/
def cosdfInHard : List (Nat × Nat × Nat) := [
-- BEGIN cosdfInHard
  (0x3ce52ee1, 0x3f7ffffd, 0x3f7ffffe),
  (0x3e8f98e5, 0x3f7fff36, 0x3f7fff37),
  (0x3f94526b, 0x3f7ff298, 0x3f7ff299),
  (0x4120a754, 0x3f7c143b, 0x3f7c143c)
-- END cosdfInHard
]

/-- The inputs of `tand` with a binary32 within the bound, with the words of the ends. -/
def tandfInHard : List (Nat × Nat × Nat) := [
-- BEGIN tandfInHard
  (0x35d7c386, 0x32f102ab, 0x32f102ac),
  (0x3657c386, 0x337102ab, 0x337102ac),
  (0x36d7c386, 0x33f102ac, 0x33f102ad),
  (0x384082d8, 0x35570976, 0x35570977),
  (0x394b46bc, 0x36630fd3, 0x36630fd4),
  (0x39dc3d49, 0x36f6027f, 0x36f60280),
  (0x3a2b3e3b, 0x373f47c5, 0x373f47c6),
  (0x3a3aedfd, 0x3750cd6a, 0x3750cd6b),
  (0x3c0a2135, 0x391a4ad9, 0x391a4ada),
  (0x3c21a94b, 0x393493d0, 0x393493d1),
  (0x3c93790a, 0x39a4ba8c, 0x39a4ba8d),
  (0x3e36eadc, 0x3b4c5245, 0x3b4c5246),
  (0x3eb6b0fd, 0x3bcc1223, 0x3bcc1224),
  (0x409f599e, 0x3db271fd, 0x3db271fe),
  (0x41fedcc8, 0x3f1f15a2, 0x3f1f15a3),
  (0x4211147f, 0x3f3bd831, 0x3f3bd832),
  (0x42b3a90e, 0x43a8b335, 0x43a8b336),
  (0x42b456f2, 0xc3a8b336, 0xc3a8b335),
  (0x43142467, 0xbf1f15a3, 0xbf1f15a2),
  (0x4353db99, 0x3f1f15a2, 0x3f1f15a3)
-- END tandfInHard
]

/-- The statement of the axioms, for a list of hard cases. -/
def DifInTMD (fn : PiFn) (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 ^ 39 → ¬ difExactPt fn (val x) →
    (fn = .cos → 1 / 128 ≤ val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
        (pifR fn (val x / 180)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ pifR fn (val x / 180))
    | none => ∀ y : Binary32, Fin32 y →
        difB fn (val x / 180) < |val y - pifR fn (val x / 180)|

/-- **The axiom of `sindf_in`**, decided by `tools/tmd/tmd_dif.c`. -/
axiom sindf_in_tmd : DifInTMD .sin sindfInHard

/-- **The axiom of `cosdf_in`**, decided by `tools/tmd/tmd_dif.c`. -/
axiom cosdf_in_tmd : DifInTMD .cos cosdfInHard

/-- **The axiom of `tandf_in`**, decided by `tools/tmd/tmd_dif.c`. -/
axiom tandf_in_tmd : DifInTMD .tan tandfInHard

end Mathri.TMD
