/-
The one axiom of `mathri_cosf_in`: the strict table-maker's dilemma, decided for every binary32
input by `tools/tmd/tmd_cosf.c in` with MPFR (`tools/tmd/tmd_in.h`), as `Mathri.Sin.F32.IN.TMD` for `sin`.

For a finite binary32 `x ≥ 2^-12`, either `x` is listed in `cosfInHard` together with the
words of `RD(cos x)` and `RU(cos x)`, which differ only when `cos x` is no binary32, or no binary32
at all lies within `b(x) = cosfB |x| + 2^-150` of `cos x` (`cosfB` is the error bound of the binary64 kernel, as for
`mathri_cosf_cr`, `Mathri.TMD.cosf_tmd`). The list is 97 long. Negative inputs follow by parity
(`F32.tmdIn_signed`). Below `2^-12`, `cos x` lies within `b` of `1` and the program takes its own
path.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_cosf tools/tmd/tmd_cosf.c -lmpfr -lgmp -lpthread
    ./tmd_cosf in | diff - <(sed -n '/^-- BEGIN cosfInHard/,/^-- END cosfInHard/p' Mathri/Cos/F32/IN/TMD.lean)
-/
module

public import Mathri.Cos.F32.CR.TMD
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs with a binary32 within `b` of `cos x`, with the words of the ends. -/
def cosfInHard : List (Nat × Nat × Nat) := [
-- BEGIN cosfInHard
  (0x3aeb26ab, 0x3f7fffe5, 0x3f7fffe6),
  (0x3bc00012, 0x3f7ffee0, 0x3f7ffee1),
  (0x3bcf6251, 0x3f7ffeaf, 0x3f7ffeb0),
  (0x3c3ca365, 0x3f7ffba8, 0x3f7ffba9),
  (0x3d4eed83, 0x3f7fac62, 0x3f7fac63),
  (0x3d63cada, 0x3f7f9aae, 0x3f7f9aaf),
  (0x3eddf662, 0x3f68516e, 0x3f68516f),
  (0x40509e59, 0xbf7e37b6, 0xbf7e37b5),
  (0x4116cbe4, 0xbf800000, 0xbf7fffff),
  (0x4196cbe4, 0x3f7fffff, 0x3f800000),
  (0x4211ba09, 0x3e98f2dd, 0x3e98f2de),
  (0x421d62b2, 0xbd9c7751, 0xbd9c7750),
  (0x4340bdcf, 0xbee64852, 0xbee64851),
  (0x43a0bd2e, 0x3f0294c4, 0x3f0294c5),
  (0x43b23b03, 0xbde04a75, 0xbde04a74),
  (0x43fce5f1, 0xbf800000, 0xbf7fffff),
  (0x447ce5f1, 0x3f7fffff, 0x3f800000),
  (0x44fce5f1, 0x3f7fffff, 0x3f800000),
  (0x4594847e, 0xbf48f346, 0xbf48f345),
  (0x47cd246f, 0xbf800000, 0xbf7fffff),
  (0x485d8e16, 0x3f1cda05, 0x3f1cda06),
  (0x491a2430, 0xbf76ff18, 0xbf76ff17),
  (0x4952f232, 0xbf78690e, 0xbf78690d),
  (0x4aa562ae, 0xbf800000, 0xbf7fffff),
  (0x4ab4d285, 0xbe3e82c8, 0xbe3e82c7),
  (0x4c155728, 0x3d3a4d1f, 0x3d3a4d20),
  (0x4ca332e9, 0xbf800000, 0xbf7fffff),
  (0x4d2332e9, 0x3f7fffff, 0x3f800000),
  (0x4dac839e, 0xbf64eaab, 0xbf64eaaa),
  (0x4e817d46, 0x3f7ffba2, 0x3f7ffba3),
  (0x4e93d4a5, 0xbf800000, 0xbf7fffff),
  (0x4ede6ccc, 0xbf7fa85a, 0xbf7fa859),
  (0x50875be2, 0xbee6791e, 0xbee6791d),
  (0x50caaf91, 0xbf5f62a9, 0xbf5f62a8),
  (0x5123e87f, 0xbf800000, 0xbf7fffff),
  (0x513352f6, 0x3f7caa60, 0x3f7caa61),
  (0x51a3e87f, 0x3f7fffff, 0x3f800000),
  (0x5223e87f, 0x3f7fffff, 0x3f800000),
  (0x52a3e87f, 0x3f7fffff, 0x3f800000),
  (0x543146a6, 0xbf800000, 0xbf7fffff),
  (0x54b146a6, 0x3f7fffff, 0x3f800000),
  (0x55325019, 0x3f4ea5d2, 0x3f4ea5d3),
  (0x5654b024, 0x3f4901da, 0x3f4901db),
  (0x5792f1e6, 0x3eaf53ec, 0x3eaf53ed),
  (0x57e9aabe, 0x3f525016, 0x3f525017),
  (0x590fe0b6, 0xbdc1694b, 0xbdc1694a),
  (0x5aa4542c, 0x3efa40a4, 0x3efa40a5),
  (0x5c850fba, 0xbea02767, 0xbea02766),
  (0x5c87bcd0, 0xbf800000, 0xbf7fffff),
  (0x609b5c18, 0x3ed5111d, 0x3ed5111e),
  (0x612cef19, 0xbf7962a7, 0xbf7962a6),
  (0x6203bbbb, 0x3ee1456c, 0x3ee1456d),
  (0x64752b71, 0xbe6ba6fd, 0xbe6ba6fc),
  (0x64ae0733, 0xbf800000, 0xbf7fffff),
  (0x65a90137, 0xbf343a00, 0xbf3439ff),
  (0x66098498, 0xbf800000, 0xbf7fffff),
  (0x66898498, 0x3f7fffff, 0x3f800000),
  (0x66ce46e4, 0xbf800000, 0xbf7fffff),
  (0x66f39b49, 0xbc128946, 0xbc128945),
  (0x673d1cb2, 0x3f75a27c, 0x3f75a27d),
  (0x6a127977, 0x3ed7ae34, 0x3ed7ae35),
  (0x6a9976f1, 0xbf800000, 0xbf7fffff),
  (0x6b1976f1, 0x3f7fffff, 0x3f800000),
  (0x6b9976f1, 0x3f7fffff, 0x3f800000),
  (0x6bac3337, 0x3f7fb086, 0x3f7fb087),
  (0x6c9d2928, 0x3f3de3dc, 0x3f3de3dd),
  (0x6cd5da58, 0xbf800000, 0xbf7fffff),
  (0x6d55da58, 0x3f7fffff, 0x3f800000),
  (0x6e14b6e4, 0x3f71a88a, 0x3f71a88b),
  (0x6f121c8b, 0x3ee20122, 0x3ee20123),
  (0x6f5d2d4c, 0xbf56049f, 0xbf56049e),
  (0x6ff9be45, 0xbf800000, 0xbf7fffff),
  (0x70321a5f, 0xbf7fd8d8, 0xbf7fd8d7),
  (0x704b206b, 0x3f599702, 0x3f599703),
  (0x7079be45, 0x3f7fffff, 0x3f800000),
  (0x70a85d89, 0xbf7efcf0, 0xbf7efcef),
  (0x70bb857e, 0xbe645079, 0xbe645078),
  (0x70f9be45, 0x3f7fffff, 0x3f800000),
  (0x7111d375, 0x3f20f546, 0x3f20f547),
  (0x711ad516, 0x3f7f5085, 0x3f7f5086),
  (0x7179be45, 0x3f7fffff, 0x3f800000),
  (0x71a33f1a, 0xbf0225a2, 0xbf0225a1),
  (0x71f9be45, 0x3f7fffff, 0x3f800000),
  (0x72bbb1c1, 0x3f6bbcc3, 0x3f6bbcc4),
  (0x72bfa09a, 0xbf800000, 0xbf7fffff),
  (0x74c89949, 0x3eca6073, 0x3eca6074),
  (0x74fa53fa, 0xbf5a81ed, 0xbf5a81ec),
  (0x7619ab59, 0x3e77256b, 0x3e77256c),
  (0x766574ed, 0xbf743e6e, 0xbf743e6d),
  (0x77555ec8, 0xbda94404, 0xbda94403),
  (0x77d84625, 0xbf800000, 0xbf7fffff),
  (0x78584625, 0x3f7fffff, 0x3f800000),
  (0x7bc46c93, 0x3f6f7ab5, 0x3f6f7ab6),
  (0x7beef5ef, 0x3f08a21c, 0x3f08a21d),
  (0x7c16b9c0, 0x3f76e35b, 0x3f76e35c),
  (0x7ec2b118, 0x3ea89d33, 0x3ea89d34),
  (0x7f3dcda0, 0xbf800000, 0xbf7fffff)
-- END cosfInHard
]

/-- The half-width of the interval free of binary32 values. -/
noncomputable def cosfInB (x : ℝ) : ℝ := cosfB |x| + 1 / 2 ^ 150

/-- The statement of the axiom, for a list of hard cases. -/
def CosfInTMD (hard : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (Real.cos (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ Real.cos (val x))
    | none => ∀ y : Binary32, Fin32 y → cosfInB (val x) < |val y - Real.cos (val x)|

/-- **The axiom**, decided by `tools/tmd/tmd_cosf.c in`. -/
axiom cosf_in_tmd : CosfInTMD cosfInHard

end Mathri.TMD
