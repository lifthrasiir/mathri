/-
The axioms of the correctly rounded binary32 `sind`, `cosd` and `tand`: the table-maker's dilemma,
decided for every binary32 input by `tools/tmd/tmd_dif.c` with MPFR.

For a finite binary32 `a` with `0 < a < 2^39` where the function is finite and nonzero (`a` not a
multiple of 180 for `sind`, not 90 more than one for `cosd`, not a multiple of 90 for `tand`), either
`a` is listed together with the word of `RN(f(a))`, or every real within `b(a)` of `f(a)` rounds the
same way, where, with `A = a/180`,

* `sind`: `b(a) = 25·2^-54·|sin(πA)| + 2^-189`;
* `cosd`: `b(a) = 25·2^-54·|cos(πA)| + 2^-189`;
* `tand`: `b(a) = 2^-48·|tan(πA)| + 2·2^-189·(1 + |tan(πA)|)/|cos(πA)|`.

These are the error bounds of the kernel of `sinf_cr` at the reduced argument
(`Mathri.Special.Deg.dgVal_spec`). Negative inputs follow by symmetry; an input from `2^39` on is equal
modulo 360 to a binary32 in `[2^27, 2^39)`, which the program takes in its place
(`Mathri.Special.Deg.dgW_spec`); the other inputs are exact.

Most of the entries of `sind` and `tand` are one: `sin θ` and `tan θ` are `πa/180` to far below an ulp
at small inputs, so the significand `0xd85141`, for which `πa/180` lies within `2^-50.3` relative of
a midpoint, is hard in every binade.

Audit: each list between the markers is the tool's output, byte for byte, e.g.

    cc -O2 -o tmd_dif tools/tmd/tmd_dif.c -lmpfr -lgmp -lpthread -lm
    ./tmd_dif > tmd_dif.txt
    diff <(sed -n '/^-- BEGIN sindfHard/,/^-- END sindfHard/p' tmd_dif.txt) \
         <(sed -n '/^-- BEGIN sindfHard/,/^-- END sindfHard/p' Mathri/Special/Deg/F32/CR/TMD.lean)
-/
module

public import Mathri.Pi.F32.CR.TMD
public import Mathri.Special.Deg.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way, at `A = a/180`. -/
noncomputable def difB : PiFn → ℝ → ℝ
  | .sin, A => 25 / 2 ^ 54 * |Real.sin (Real.pi * A)| + 1 / 2 ^ 189
  | .cos, A => 25 / 2 ^ 54 * |Real.cos (Real.pi * A)| + 1 / 2 ^ 189
  | .tan, A => 1 / 2 ^ 48 * |Real.tan (Real.pi * A)| +
      2 * (1 / 2 ^ 189 * (1 + |Real.tan (Real.pi * A)|) / |Real.cos (Real.pi * A)|)

/-- The inputs where the function is zero or infinite. -/
def difSpecial : PiFn → ℝ → Prop
  | .sin, X => ∃ n : ℤ, X = 180 * n
  | .cos, X => ∃ n : ℤ, X = 180 * n + 90
  | .tan, X => ∃ n : ℤ, X = 90 * n

/-- The statement of the axioms, for a list of hard cases; `pifR fn A` is `fn(πA)`. -/
def DifTMD (fn : PiFn) (hard : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 ^ 39 → ¬ difSpecial fn (val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (pifR fn (val x / 180)) =
        val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (pifR fn (val x / 180) - difB fn (val x / 180)) =
        Model.roundAt fmt (pifR fn (val x / 180) + difB fn (val x / 180))

/-- The inputs of `sind` whose value lies too close to a rounding boundary, with the word of its
`RN`. -/
def sindfHard : List (Nat × Nat) := [
-- BEGIN sindfHard
  (0x03d85141, 0x00f1a0fd),
  (0x04585141, 0x0171a0fd),
  (0x04d85141, 0x01f1a0fd),
  (0x05585141, 0x0271a0fd),
  (0x05d85141, 0x02f1a0fd),
  (0x06585141, 0x0371a0fd),
  (0x06d85141, 0x03f1a0fd),
  (0x07585141, 0x0471a0fd),
  (0x07d85141, 0x04f1a0fd),
  (0x08585141, 0x0571a0fd),
  (0x08d85141, 0x05f1a0fd),
  (0x09585141, 0x0671a0fd),
  (0x09d85141, 0x06f1a0fd),
  (0x0a585141, 0x0771a0fd),
  (0x0ad85141, 0x07f1a0fd),
  (0x0b585141, 0x0871a0fd),
  (0x0bd85141, 0x08f1a0fd),
  (0x0c585141, 0x0971a0fd),
  (0x0cd85141, 0x09f1a0fd),
  (0x0d585141, 0x0a71a0fd),
  (0x0dd85141, 0x0af1a0fd),
  (0x0e585141, 0x0b71a0fd),
  (0x0ed85141, 0x0bf1a0fd),
  (0x0f585141, 0x0c71a0fd),
  (0x0fd85141, 0x0cf1a0fd),
  (0x10585141, 0x0d71a0fd),
  (0x10d85141, 0x0df1a0fd),
  (0x11585141, 0x0e71a0fd),
  (0x11d85141, 0x0ef1a0fd),
  (0x12585141, 0x0f71a0fd),
  (0x12d85141, 0x0ff1a0fd),
  (0x13585141, 0x1071a0fd),
  (0x13d85141, 0x10f1a0fd),
  (0x14585141, 0x1171a0fd),
  (0x14d85141, 0x11f1a0fd),
  (0x15585141, 0x1271a0fd),
  (0x15d85141, 0x12f1a0fd),
  (0x16585141, 0x1371a0fd),
  (0x16d85141, 0x13f1a0fd),
  (0x17585141, 0x1471a0fd),
  (0x17d85141, 0x14f1a0fd),
  (0x18585141, 0x1571a0fd),
  (0x18d85141, 0x15f1a0fd),
  (0x19585141, 0x1671a0fd),
  (0x19d85141, 0x16f1a0fd),
  (0x1a585141, 0x1771a0fd),
  (0x1ad85141, 0x17f1a0fd),
  (0x1b585141, 0x1871a0fd),
  (0x1bd85141, 0x18f1a0fd),
  (0x1c585141, 0x1971a0fd),
  (0x1cd85141, 0x19f1a0fd),
  (0x1d585141, 0x1a71a0fd),
  (0x1dd85141, 0x1af1a0fd),
  (0x1e585141, 0x1b71a0fd),
  (0x1ed85141, 0x1bf1a0fd),
  (0x1f585141, 0x1c71a0fd),
  (0x1fd85141, 0x1cf1a0fd),
  (0x20585141, 0x1d71a0fd),
  (0x20d85141, 0x1df1a0fd),
  (0x21585141, 0x1e71a0fd),
  (0x21d85141, 0x1ef1a0fd),
  (0x22585141, 0x1f71a0fd),
  (0x22d85141, 0x1ff1a0fd),
  (0x23585141, 0x2071a0fd),
  (0x23d85141, 0x20f1a0fd),
  (0x24585141, 0x2171a0fd),
  (0x24d85141, 0x21f1a0fd),
  (0x25585141, 0x2271a0fd),
  (0x25d85141, 0x22f1a0fd),
  (0x26585141, 0x2371a0fd),
  (0x26d85141, 0x23f1a0fd),
  (0x27585141, 0x2471a0fd),
  (0x27d85141, 0x24f1a0fd),
  (0x28585141, 0x2571a0fd),
  (0x28d85141, 0x25f1a0fd),
  (0x29585141, 0x2671a0fd),
  (0x29d85141, 0x26f1a0fd),
  (0x2a585141, 0x2771a0fd),
  (0x2ad85141, 0x27f1a0fd),
  (0x2b585141, 0x2871a0fd),
  (0x2bd85141, 0x28f1a0fd),
  (0x2c585141, 0x2971a0fd),
  (0x2cd85141, 0x29f1a0fd),
  (0x2d585141, 0x2a71a0fd),
  (0x2dd85141, 0x2af1a0fd),
  (0x2e585141, 0x2b71a0fd),
  (0x2ed85141, 0x2bf1a0fd),
  (0x2f585141, 0x2c71a0fd),
  (0x2fd85141, 0x2cf1a0fd),
  (0x30585141, 0x2d71a0fd),
  (0x30d85141, 0x2df1a0fd),
  (0x31585141, 0x2e71a0fd),
  (0x31d85141, 0x2ef1a0fd),
  (0x32585141, 0x2f71a0fd),
  (0x32d85141, 0x2ff1a0fd),
  (0x33585141, 0x3071a0fd),
  (0x33d85141, 0x30f1a0fd),
  (0x34585141, 0x3171a0fd),
  (0x34d85141, 0x31f1a0fd),
  (0x35585141, 0x3271a0fd),
  (0x35d85141, 0x32f1a0fd),
  (0x36585141, 0x3371a0fd),
  (0x37596cb7, 0x3472dd9e),
  (0x37dcbf19, 0x34f69381),
  (0x386f0434, 0x35857df1),
  (0x42abc910, 0x3f7f57ae),
  (0x42bc36f0, 0x3f7f57ae),
  (0x4384f244, 0xbf7f57ae),
  (0x43890dbc, 0xbf7f57ae),
  (0x43def244, 0x3f7f57ae),
  (0x43e30dbc, 0x3f7f57ae),
  (0x441c7922, 0xbf7f57ae),
  (0x441e86de, 0xbf7f57ae),
  (0x44497922, 0x3f7f57ae),
  (0x444b86de, 0x3f7f57ae),
  (0x44767922, 0xbf7f57ae),
  (0x447886de, 0xbf7f57ae),
  (0x4491bc91, 0x3f7f57ae),
  (0x4492c36f, 0x3f7f57ae),
  (0x44a83c91, 0xbf7f57ae),
  (0x44a9436f, 0xbf7f57ae),
  (0x44bebc91, 0x3f7f57ae),
  (0x44bfc36f, 0x3f7f57ae),
  (0x44d53c91, 0xbf7f57ae),
  (0x44d6436f, 0xbf7f57ae),
  (0x44ebbc91, 0x3f7f57ae),
  (0x44ecc36f, 0x3f7f57ae)
-- END sindfHard
]

/-- The same for `cosd`. -/
def cosdfHard : List (Nat × Nat) := [
-- BEGIN cosdfHard
  (0x3c652ee1, 0x3f7fffff),
  (0x3f872546, 0x3f7ff4df),
  (0x40836f00, 0x3f7f57ae),
  (0x40aaefaa, 0x3f7ee362),
  (0x40b437cd, 0x3f7ec3aa),
  (0x432fe488, 0xbf7f57ae),
  (0x43381b78, 0xbf7f57ae),
  (0x43b1f244, 0x3f7f57ae),
  (0x43b60dbc, 0x3f7f57ae),
  (0x4405f922, 0xbf7f57ae),
  (0x440806de, 0xbf7f57ae),
  (0x4432f922, 0x3f7f57ae),
  (0x443506de, 0x3f7f57ae),
  (0x445ff922, 0xbf7f57ae),
  (0x446206de, 0xbf7f57ae),
  (0x44867c91, 0x3f7f57ae),
  (0x4487836f, 0x3f7f57ae),
  (0x449cfc91, 0xbf7f57ae),
  (0x449e036f, 0xbf7f57ae),
  (0x44b37c91, 0x3f7f57ae),
  (0x44b4836f, 0x3f7f57ae),
  (0x44c9fc91, 0xbf7f57ae),
  (0x44cb036f, 0xbf7f57ae),
  (0x44e07c91, 0x3f7f57ae),
  (0x44e1836f, 0x3f7f57ae),
  (0x44f6fc91, 0xbf7f57ae),
  (0x44f8036f, 0xbf7f57ae)
-- END cosdfHard
]

/-- The same for `tand`. -/
def tandfHard : List (Nat × Nat) := [
-- BEGIN tandfHard
  (0x03d85141, 0x00f1a0fd),
  (0x04585141, 0x0171a0fd),
  (0x04d85141, 0x01f1a0fd),
  (0x05585141, 0x0271a0fd),
  (0x05d85141, 0x02f1a0fd),
  (0x06585141, 0x0371a0fd),
  (0x06d85141, 0x03f1a0fd),
  (0x07585141, 0x0471a0fd),
  (0x07d85141, 0x04f1a0fd),
  (0x08585141, 0x0571a0fd),
  (0x08d85141, 0x05f1a0fd),
  (0x09585141, 0x0671a0fd),
  (0x09d85141, 0x06f1a0fd),
  (0x0a585141, 0x0771a0fd),
  (0x0ad85141, 0x07f1a0fd),
  (0x0b585141, 0x0871a0fd),
  (0x0bd85141, 0x08f1a0fd),
  (0x0c585141, 0x0971a0fd),
  (0x0cd85141, 0x09f1a0fd),
  (0x0d585141, 0x0a71a0fd),
  (0x0dd85141, 0x0af1a0fd),
  (0x0e585141, 0x0b71a0fd),
  (0x0ed85141, 0x0bf1a0fd),
  (0x0f585141, 0x0c71a0fd),
  (0x0fd85141, 0x0cf1a0fd),
  (0x10585141, 0x0d71a0fd),
  (0x10d85141, 0x0df1a0fd),
  (0x11585141, 0x0e71a0fd),
  (0x11d85141, 0x0ef1a0fd),
  (0x12585141, 0x0f71a0fd),
  (0x12d85141, 0x0ff1a0fd),
  (0x13585141, 0x1071a0fd),
  (0x13d85141, 0x10f1a0fd),
  (0x14585141, 0x1171a0fd),
  (0x14d85141, 0x11f1a0fd),
  (0x15585141, 0x1271a0fd),
  (0x15d85141, 0x12f1a0fd),
  (0x16585141, 0x1371a0fd),
  (0x16d85141, 0x13f1a0fd),
  (0x17585141, 0x1471a0fd),
  (0x17d85141, 0x14f1a0fd),
  (0x18585141, 0x1571a0fd),
  (0x18d85141, 0x15f1a0fd),
  (0x19585141, 0x1671a0fd),
  (0x19d85141, 0x16f1a0fd),
  (0x1a585141, 0x1771a0fd),
  (0x1ad85141, 0x17f1a0fd),
  (0x1b585141, 0x1871a0fd),
  (0x1bd85141, 0x18f1a0fd),
  (0x1c585141, 0x1971a0fd),
  (0x1cd85141, 0x19f1a0fd),
  (0x1d585141, 0x1a71a0fd),
  (0x1dd85141, 0x1af1a0fd),
  (0x1e585141, 0x1b71a0fd),
  (0x1ed85141, 0x1bf1a0fd),
  (0x1f585141, 0x1c71a0fd),
  (0x1fd85141, 0x1cf1a0fd),
  (0x20585141, 0x1d71a0fd),
  (0x20d85141, 0x1df1a0fd),
  (0x21585141, 0x1e71a0fd),
  (0x21d85141, 0x1ef1a0fd),
  (0x22585141, 0x1f71a0fd),
  (0x22d85141, 0x1ff1a0fd),
  (0x23585141, 0x2071a0fd),
  (0x23d85141, 0x20f1a0fd),
  (0x24585141, 0x2171a0fd),
  (0x24d85141, 0x21f1a0fd),
  (0x25585141, 0x2271a0fd),
  (0x25d85141, 0x22f1a0fd),
  (0x26585141, 0x2371a0fd),
  (0x26d85141, 0x23f1a0fd),
  (0x27585141, 0x2471a0fd),
  (0x27d85141, 0x24f1a0fd),
  (0x28585141, 0x2571a0fd),
  (0x28d85141, 0x25f1a0fd),
  (0x29585141, 0x2671a0fd),
  (0x29d85141, 0x26f1a0fd),
  (0x2a585141, 0x2771a0fd),
  (0x2ad85141, 0x27f1a0fd),
  (0x2b585141, 0x2871a0fd),
  (0x2bd85141, 0x28f1a0fd),
  (0x2c585141, 0x2971a0fd),
  (0x2cd85141, 0x29f1a0fd),
  (0x2d585141, 0x2a71a0fd),
  (0x2dd85141, 0x2af1a0fd),
  (0x2e585141, 0x2b71a0fd),
  (0x2ed85141, 0x2bf1a0fd),
  (0x2f585141, 0x2c71a0fd),
  (0x2fd85141, 0x2cf1a0fd),
  (0x30585141, 0x2d71a0fd),
  (0x30d85141, 0x2df1a0fd),
  (0x31585141, 0x2e71a0fd),
  (0x31d85141, 0x2ef1a0fd),
  (0x32585141, 0x2f71a0fd),
  (0x32d85141, 0x2ff1a0fd),
  (0x33585141, 0x3071a0fd),
  (0x33d85141, 0x30f1a0fd),
  (0x34585141, 0x3171a0fd),
  (0x34d85141, 0x31f1a0fd),
  (0x35585141, 0x3271a0fd),
  (0x35d85141, 0x32f1a0fd),
  (0x36585141, 0x3371a0fd),
  (0x37561a55, 0x346f27ba),
  (0x37d09107, 0x34e8f895),
  (0x38a0f435, 0x35b3c98b),
  (0x38ced428, 0x35e707a8),
  (0x3a58cfa5, 0x37722e2b),
  (0x3b08d4c2, 0x3818d780),
  (0x3d675a76, 0x3a81364e),
  (0x3d6c86bf, 0x3a8419ee),
  (0x3e8fb7f2, 0x3ba08954),
  (0x3fc97ea5, 0x3ce120de)
-- END tandfHard
]

/-- **The axiom of `sind`**, decided by `tools/tmd/tmd_dif.c sindf`. -/
axiom sindf_tmd : DifTMD .sin sindfHard

/-- **The axiom of `cosd`**, decided by `tools/tmd/tmd_dif.c cosdf`. -/
axiom cosdf_tmd : DifTMD .cos cosdfHard

/-- **The axiom of `tand`**, decided by `tools/tmd/tmd_dif.c tandf`. -/
axiom tandf_tmd : DifTMD .tan tandfHard

end Mathri.TMD
