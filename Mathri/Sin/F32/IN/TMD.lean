/-
The one axiom of `mathri_sinf_in`: the strict table-maker's dilemma, decided for every binary32
input by `tools/tmd/tmd_sinf.c in` with MPFR (`tools/tmd/tmd_in.h`).

For a finite binary32 `x ≥ 2^-12`, either `x` is listed in `sinfInHard` together with the
words of `RD(sin x)` and `RU(sin x)`, which differ only when `sin x` is no binary32, or no binary32
at all lies within `b(x) = sinfB |x| + 2^-150` of `sin x` (`sinfB` is the error bound of the binary64 kernel, as for
`mathri_sinf_cr`, `Mathri.TMD.sinf_tmd`; the `2^-150` keeps `+0` out of reach, so the kernel's
value never rounds to zero). The list is 70 long. Negative inputs follow by parity
(`F32.tmdIn_signed`). Below `2^-12`, `sin x` lies within `b` of `x` and the program takes its own path.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_sinf tools/tmd/tmd_sinf.c -lmpfr -lgmp -lpthread
    ./tmd_sinf in | diff - <(sed -n '/^-- BEGIN sinfInHard/,/^-- END sinfInHard/p' Mathri/Sin/F32/IN/TMD.lean)
-/
module

public import Mathri.Sin.F32.CR.TMD
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs with a binary32 within `b` of `sin x`, with the words of the ends. -/
def sinfInHard : List (Nat × Nat × Nat) := [
-- BEGIN sinfInHard
  (0x3afa8d32, 0x3afa8d28, 0x3afa8d29),
  (0x3b5637f5, 0x3b5637dc, 0x3b5637dd),
  (0x3f3adc51, 0x3f2ab444, 0x3f2ab445),
  (0x3fa7832a, 0x3f7741b5, 0x3f7741b6),
  (0x3fc90fdb, 0x3f7fffff, 0x3f800000),
  (0x40171973, 0x3f34290f, 0x3f342910),
  (0x4096cbe4, 0xbf800000, 0xbf7fffff),
  (0x416231d6, 0x3f7fffff, 0x3f800000),
  (0x433b7490, 0xbf5cce63, 0xbf5cce62),
  (0x437ce5f1, 0x3f7fffff, 0x3f800000),
  (0x44e53981, 0xbf476e52, 0xbf476e51),
  (0x45f53935, 0xbf0546f3, 0xbf0546f2),
  (0x474d246f, 0x3f7fffff, 0x3f800000),
  (0x4882665e, 0xbf800000, 0xbf7fffff),
  (0x49e3aeb3, 0xbf7be8c3, 0xbf7be8c2),
  (0x4a2562ae, 0x3f7fffff, 0x3f800000),
  (0x4afdece4, 0xbf7fb6e1, 0xbf7fb6e0),
  (0x4ba58af8, 0x3e989872, 0x3e989873),
  (0x4c2332e9, 0xbf800000, 0xbf7fffff),
  (0x4e13d4a5, 0x3f7fffff, 0x3f800000),
  (0x4ea09e4d, 0x3f43a4c7, 0x3f43a4c8),
  (0x50a3e87f, 0x3f7fffff, 0x3f800000),
  (0x523947f6, 0xbf12791e, 0xbf12791d),
  (0x53b146a6, 0xbf800000, 0xbf7fffff),
  (0x55ea40ee, 0x3ea32a3a, 0x3ea32a3b),
  (0x55ed71df, 0x3effb679, 0x3effb67a),
  (0x5676cedf, 0x3f55718c, 0x3f55718d),
  (0x56787577, 0x3f7fffff, 0x3f800000),
  (0x59294063, 0xbf64c4ba, 0xbf64c4b9),
  (0x5c07bcd0, 0xbf800000, 0xbf7fffff),
  (0x5ccb9b38, 0x3f7fffff, 0x3f800000),
  (0x5e43a0f3, 0x3ee267a0, 0x3ee267a1),
  (0x5ebcfdde, 0x3f50622d, 0x3f50622e),
  (0x5fa6eba7, 0xbe52464b, 0xbe52464a),
  (0x5fe4112c, 0x3f7fffff, 0x3f800000),
  (0x61a40b40, 0xbf2770bc, 0xbf2770bb),
  (0x61d3b126, 0xbf800000, 0xbf7fffff),
  (0x62ec1b4a, 0xbf800000, 0xbf7fffff),
  (0x6386134e, 0x3f7cb2e7, 0x3f7cb2e8),
  (0x642e0733, 0xbf800000, 0xbf7fffff),
  (0x65898498, 0x3f7fffff, 0x3f800000),
  (0x664e46e4, 0xbf800000, 0xbf7fffff),
  (0x665e2d3c, 0x3ef6fee0, 0x3ef6fee1),
  (0x66abe5be, 0x3f7fffff, 0x3f800000),
  (0x66b014aa, 0x3ef29860, 0x3ef29861),
  (0x66f0a80a, 0xbf800000, 0xbf7fffff),
  (0x6946e3bb, 0xbf800000, 0xbf7fffff),
  (0x69ee60a4, 0x3f7ffaa5, 0x3f7ffaa6),
  (0x6a1976f1, 0x3f7fffff, 0x3f800000),
  (0x6b4146ee, 0x3f13403c, 0x3f13403d),
  (0x6c55da58, 0x3f7fffff, 0x3f800000),
  (0x6d2063c2, 0xbf800000, 0xbf7fffff),
  (0x6f744b94, 0x3f19c3c0, 0x3f19c3c1),
  (0x6f79be45, 0x3f7fffff, 0x3f800000),
  (0x705ab34c, 0xbf31f155, 0xbf31f154),
  (0x723fa09a, 0x3f7fffff, 0x3f800000),
  (0x7452de59, 0xbf800000, 0xbf7fffff),
  (0x77584625, 0xbf800000, 0xbf7fffff),
  (0x77f95035, 0xbf7fb202, 0xbf7fb201),
  (0x78a8b883, 0xbf800000, 0xbf7fffff),
  (0x79407f54, 0xbf800000, 0xbf7fffff),
  (0x7ad07786, 0xbf7f385a, 0xbf7f3859),
  (0x7bbef60e, 0x3f1ab708, 0x3f1ab709),
  (0x7bd538f0, 0xbe1c0bdc, 0xbe1c0bdb),
  (0x7c0e5c1b, 0xbf40d786, 0xbf40d785),
  (0x7c80914d, 0x3f4d1cab, 0x3f4d1cac),
  (0x7d646539, 0xbf6c4aee, 0xbf6c4aed),
  (0x7dbfd645, 0xbf458ed8, 0xbf458ed7),
  (0x7ddaf846, 0xbf74d898, 0xbf74d897),
  (0x7ebdcda0, 0xbf800000, 0xbf7fffff)
-- END sinfInHard
]

/-- The half-width of the interval free of binary32 values. -/
noncomputable def sinfInB (x : ℝ) : ℝ := sinfB |x| + 1 / 2 ^ 150

/-- The statement of the axiom, for a list of hard cases. -/
def SinfInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.sin (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ Real.sin (val x))
    | none => ∀ y : Binary32, Fin32 y → sinfInB (val x) < |val y - Real.sin (val x)|

/-- **The axiom**, decided by `tools/tmd/tmd_sinf.c in`. -/
axiom sinf_in_tmd : SinfInTMD sinfInHard

end Mathri.TMD
