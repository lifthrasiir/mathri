/-
The axioms of `mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in`: the strict
table-maker's dilemma, decided for every binary32 input by `tools/tmd/tmd_pif.c FN in` with MPFR
(`tools/tmd/tmd_in.h`).

For a finite binary32 `a` with `0 < a < 2^24` off the exact points (`2a` an integer, and for `tanpi`
`4a` an integer, where the program's kernel is exact) and, for `cospi`, `a ≥ 2^-14`, either `a` is
listed together with the words of `RD(f(a))` and `RU(f(a))`, which differ only when `f(a)` is no
binary32, or no binary32 at all lies within `pifB a` of `f(a)`, the error bound of the kernel, as
for `mathri_FN_cr` (`Mathri.TMD.pifR`, `Mathri.TMD.pifB`). Negative inputs follow by parity
(`F32.tmdIn_signed`). Below `2^-14`, `cos(πa)` lies within that bound of `1` and `cospi`
takes its own path.

Audit: each list between the markers is the tool's output, byte for byte, e.g.

    cc -O2 -o tmd_pif tools/tmd/tmd_pif.c -lmpfr -lgmp -lpthread
    ./tmd_pif sinpif in | diff - <(sed -n '/^-- BEGIN sinpifInHard/,/^-- END sinpifInHard/p' Mathri/Pi/F32/IN/TMD.lean)
-/
module

public import Mathri.Pi.F32.CR.TMD
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The inputs of `sinpi` with a binary32 within the bound, with the words of the ends. -/
def sinpifInHard : List (Nat × Nat × Nat) := [
-- BEGIN sinpifInHard
  (0x3412cb94, 0x34e695dd, 0x34e695de),
  (0x3c042416, 0x3ccf8b58, 0x3ccf8b59),
  (0x3d5b9c50, 0x3e2baad4, 0x3e2baad5),
  (0x3f72463b, 0x3e2baad4, 0x3e2baad5)
-- END sinpifInHard
]

/-- The same for `cospi`. -/
def cospifInHard : List (Nat × Nat × Nat) := [
-- BEGIN cospifInHard
  (0x3bdb3ced, 0x3f7ff185, 0x3f7ff186),
  (0x3c3a80f1, 0x3f7fd619, 0x3f7fd61a),
  (0x3d59af4b, 0x3f7c70ab, 0x3f7c70ac),
  (0x3ee48c76, 0x3e2baad4, 0x3e2baad5),
  (0x3f0db9c5, 0xbe2baad5, 0xbe2baad4)
-- END cospifInHard
]

/-- The same for `tanpi`. -/
def tanpifInHard : List (Nat × Nat × Nat) := [
-- BEGIN tanpifInHard
  (0x331dee76, 0x33f81404, 0x33f81405),
  (0x33529348, 0x342562ae, 0x342562af),
  (0x33ddb62a, 0x34ae21c2, 0x34ae21c3),
  (0x34d396c6, 0x35a62e7b, 0x35a62e7c),
  (0x350bb5c8, 0x35db74c1, 0x35db74c2),
  (0x35b63ddc, 0x368f21db, 0x368f21dc),
  (0x3630b53f, 0x370ac940, 0x370ac941),
  (0x36ae4fd4, 0x3788e779, 0x3788e77a),
  (0x36e8c689, 0x37b6d24b, 0x37b6d24c),
  (0x379306cf, 0x3866f2e6, 0x3866f2e7),
  (0x37ced7a9, 0x38a27423, 0x38a27424),
  (0x38f26685, 0x39be6182, 0x39be6183),
  (0x3a0a6974, 0x3ad96aca, 0x3ad96acb),
  (0x3a77b493, 0x3b428c43, 0x3b428c44),
  (0x3aa408c4, 0x3b80d536, 0x3b80d537),
  (0x3af1297c, 0x3bbd690b, 0x3bbd690c),
  (0x3be35e78, 0x3cb29a7e, 0x3cb29a7f),
  (0x3bea0ac2, 0x3cb7d8d7, 0x3cb7d8d8),
  (0x3bf122ec, 0x3cbd6bfd, 0x3cbd6bfe),
  (0x3e6755eb, 0x3f5beb2c, 0x3f5beb2d),
  (0x3e933802, 0x3fa267dd, 0x3fa267de),
  (0x3f3663ff, 0xbfa267de, 0xbfa267dd)
-- END tanpifInHard
]

/-- The exact points the axioms leave out: `2a` an integer, and for `tanpi` `4a` one. -/
def pifExactPt : PiFn → ℝ → Prop
  | .tan, A => ∃ n : ℤ, 4 * A = n
  | _, A => ∃ n : ℤ, 2 * A = n

/-- The statement of the axioms, for a list of hard cases. -/
def PifInTMD (fn : PiFn) (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 ^ 24 → ¬ pifExactPt fn (val x) →
    (fn = .cos → 1 / 16384 ≤ val x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
        (pifR fn (val x)) ∧ (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ pifR fn (val x))
    | none => ∀ y : Binary32, Fin32 y → pifB fn (val x) < |val y - pifR fn (val x)|

/-- **The axiom of `sinpif_in`**, decided by `tools/tmd/tmd_pif.c sinpif in`. -/
axiom sinpif_in_tmd : PifInTMD .sin sinpifInHard

/-- **The axiom of `cospif_in`**, decided by `tools/tmd/tmd_pif.c cospif in`. -/
axiom cospif_in_tmd : PifInTMD .cos cospifInHard

/-- **The axiom of `tanpif_in`**, decided by `tools/tmd/tmd_pif.c tanpif in`. -/
axiom tanpif_in_tmd : PifInTMD .tan tanpifInHard

end Mathri.TMD
