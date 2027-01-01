/-
The axioms of the correctly rounded binary32 `sinpi`, `cospi` and `tanpi`: the table-maker's
dilemma, decided for every binary32 input by `tools/tmd/tmd_pif.c` with MPFR.

For a finite binary32 `a` with `0 < a < 2^24` where the function is finite and nonzero (`a` not an
integer for `sinpi`, not a half-integer for `cospi`, neither for `tanpi`), either `a` is listed
together with the word of `RN(f(a))`, or every real within `b(a)` of `f(a)` rounds the same way:

* `sinpi`: `b(a) = 25·2^-54·|sin(πa)| + 2^-190`;
* `cospi`: `b(a) = 25·2^-54·|cos(πa)| + 2^-190`;
* `tanpi`: `b(a) = 2^-48·|tan(πa)| + 2·2^-190·(1 + |tan(πa)|)/|cos(πa)|`.

These are the error bounds of the kernel of `sinf_cr` at the exact reduced argument
(`Mathri.Pi.pfVal_spec`). Negative inputs follow by symmetry, and the other inputs are exact.

Audit: each list between the markers is the tool's output, byte for byte, e.g.

    cc -O2 -o tmd_pif tools/tmd/tmd_pif.c -lmpfr -lgmp -lpthread
    ./tmd_pif sinpif | diff - <(sed -n '/^-- BEGIN sinpifHard/,/^-- END sinpifHard/p' Mathri/Pi/F32/CR/TMD.lean)
-/
module

public import Mathri.Pi.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The exact value of the function at `a`. -/
noncomputable def pifR : PiFn → ℝ → ℝ
  | .sin, A => Real.sin (Real.pi * A)
  | .cos, A => Real.cos (Real.pi * A)
  | .tan, A => Real.tan (Real.pi * A)

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def pifB : PiFn → ℝ → ℝ
  | .sin, A => 25 / 2 ^ 54 * |Real.sin (Real.pi * A)| + 1 / 2 ^ 190
  | .cos, A => 25 / 2 ^ 54 * |Real.cos (Real.pi * A)| + 1 / 2 ^ 190
  | .tan, A => 1 / 2 ^ 48 * |Real.tan (Real.pi * A)| +
      2 * (1 / 2 ^ 190 * (1 + |Real.tan (Real.pi * A)|) / |Real.cos (Real.pi * A)|)

/-- The inputs where the function is zero or infinite. -/
def pifSpecial : PiFn → ℝ → Prop
  | .sin, A => ∃ n : ℤ, A = n
  | .cos, A => ∃ n : ℤ, A = n + 1 / 2
  | .tan, A => ∃ n : ℤ, 2 * A = n

/-- The statement of the axioms, for a list of hard cases. -/
def PifTMD (fn : PiFn) (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 ^ 24 → ¬ pifSpecial fn (val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (pifR fn (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (pifR fn (val x) - pifB fn (val x)) =
        Model.roundAt fmt (pifR fn (val x) + pifB fn (val x))

/-- The inputs of `sinpi` whose value lies too close to a rounding boundary, with the word of
`RN(sin(πa))`. -/
def sinpifHard : List (Nat × Nat) := [
-- BEGIN sinpifHard
  (0x34e54db5, 0x35b41836),
  (0x361652f2, 0x36ec20de),
  (0x385a58fc, 0x392b7d64),
  (0x386acaf6, 0x393867e5),
  (0x3ceeb990, 0x3dbb3b76),
  (0x3d80c8a4, 0x3e48fad5),
  (0x3dfd7f58, 0x3ec21dd8),
  (0x3f605015, 0x3ec21dd8)
-- END sinpifHard
]

/-- The same for `cospi`. -/
def cospifHard : List (Nat × Nat) := [
-- BEGIN cospifHard
  (0x390d23e4, 0x3f7fffff),
  (0x398721a7, 0x3f7ffffb),
  (0x3b25bca6, 0x3f7ffdee),
  (0x3c625b7c, 0x3f7fc248),
  (0x3db3021a, 0x3f7668b3),
  (0x3ec0a02a, 0x3ec21dd8),
  (0x3edfcdd7, 0x3e48fad5),
  (0x3ef11467, 0x3dbb3b76),
  (0x3f1fafeb, 0xbec21dd8)
-- END cospifHard
]

/-- The same for `tanpi`. -/
def tanpifHard : List (Nat × Nat) := [
-- BEGIN tanpifHard
  (0x34145060, 0x34e8f895),
  (0x3444e88d, 0x351aa6c9),
  (0x344a79fe, 0x351f0652),
  (0x348c3716, 0x355c3fde),
  (0x35a0fa43, 0x367cdcee),
  (0x35f403e0, 0x36bfa627),
  (0x37fb3117, 0x38c54919),
  (0x3980c199, 0x3a4a3ff7),
  (0x39d99911, 0x3aaae6ae),
  (0x3b5ea47b, 0x3c2edea2),
  (0x3b6959f7, 0x3c37480b),
  (0x3bd91ee5, 0x3caa8d03),
  (0x3c16e487, 0x3ced167c),
  (0x3c5c01e4, 0x3d2ce55f),
  (0x3cf5197f, 0x3dc111d8),
  (0x3d68fef2, 0x3e38f7c0),
  (0x3dc9b146, 0x3ea3aa2b),
  (0x3eecea25, 0x410800b6)
-- END tanpifHard
]

/-- **The axiom of `sinpi`**, decided by `tools/tmd/tmd_pif.c sinpif`. Its statement is also proved, in
the kernel, by `Mathri.TMD.sinpif_tmd_proved` (`Mathri.Pi.F32.CR.TMDPi`, in the optional target
`MathriTMD`). -/
axiom sinpif_tmd : PifTMD .sin sinpifHard

/-- **The axiom of `cospi`**, decided by `tools/tmd/tmd_pif.c cospif`. Its statement is also proved, in
the kernel, by `Mathri.TMD.cospif_tmd_proved` (`Mathri.Pi.F32.CR.TMDPi`, in the optional target
`MathriTMD`). -/
axiom cospif_tmd : PifTMD .cos cospifHard

/-- **The axiom of `tanpi`**, decided by `tools/tmd/tmd_pif.c tanpif`. Its statement is also proved, in
the kernel, by `Mathri.TMD.tanpif_tmd_proved` (`Mathri.Pi.F32.CR.TMDTan`, in the optional target
`MathriTMD`). -/
axiom tanpif_tmd : PifTMD .tan tanpifHard

end Mathri.TMD
