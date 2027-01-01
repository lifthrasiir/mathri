/-
The axioms of the correctly rounded binary32 `asinh`, `acosh` and `atanh`: the table-maker's
dilemma, decided for every binary32 input the programs round by `tools/tmd/tmd_asinhf.c` with MPFR.

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the word
of `RN(F)`, or every real within `16·2^-53·|F|` of `F` rounds the same way: `16` bounds the error
of the binary64 kernels (`Mathri.Asinh.asinhKer_ok`, `acoshKer_ok`, `atanhKer_ok`). The enumerated
words:
- `asinh`: `0 … 0x7f7fffff`, the finite `x ≥ +0` (the program works on `|x|`);
- `acosh`: `0x3f800000 … 0x7f7fffff`, the finite `x ≥ 1`;
- `atanh`: `0 … 0x3f7fffff`, `+0 ≤ x < 1` (the program works on `|x|`).

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_asinhf tools/tmd/tmd_asinhf.c -lmpfr -lgmp -lpthread
    for f in asinh acosh atanh; do
      ./tmd_asinhf $f | diff - <(sed -n "/^-- BEGIN ${f}fHard/,/^-- END ${f}fHard/p" \
        Mathri/Asinh/F32/CR/TMD.lean)
    done
-/
module

public import Mathri.Sinh.F32.CR.TMD

@[expose] public section

namespace Mathri.TMD

/-- The inputs whose `asinh x` lies too close to a rounding boundary, with the word of
`RN(asinh x)`. -/
def asinhfHard : List (Nat × Nat) := [
-- BEGIN asinhfHard
  (0x39e89769, 0x39e89768),
  (0x3a5352c8, 0x3a5352c7),
  (0x3afea8e9, 0x3afea8df),
  (0x3c09d03d, 0x3c09cfd3),
  (0x3ca1078c, 0x3ca104e4),
  (0x3d0655d8, 0x3d064fae),
  (0x3fe1a91f, 0x3faa8959),
  (0x4041409b, 0x3fe98d07),
  (0x42a17fa5, 0x40a2b482),
  (0x42eb3bb2, 0x40aebd33),
  (0x441f488d, 0x40e4cdd8),
  (0x44b4e0e0, 0x40ff0da1),
  (0x44d7b3ee, 0x41025806),
  (0x469142e5, 0x41286120),
  (0x492b0ca7, 0x41627223),
  (0x4af7325a, 0x4184cde8),
  (0x4b770db3, 0x418a5849),
  (0x4b88ff78, 0x418b2c45),
  (0x4bdd65a5, 0x418f034b),
  (0x4ce04ebe, 0x419a352c),
  (0x4e05f412, 0x41a6b811),
  (0x4f64ab24, 0x41b6166f),
  (0x51ea304f, 0x41d2011d),
  (0x542f989d, 0x41eb6d3c),
  (0x55a10e9a, 0x41fb5eee),
  (0x5a842ba3, 0x42189ee2),
  (0x5b18e163, 0x421bf9b9),
  (0x5b79890b, 0x421def6c),
  (0x5d000341, 0x42265b10),
  (0x5d0b2d5b, 0x4226b0b1),
  (0x5e68984e, 0x422e4a21),
  (0x5e7bcaae, 0x422e9b56),
  (0x5ee4c24a, 0x4230fee2),
  (0x5f145685, 0x42320918),
  (0x623467ba, 0x42437434),
  (0x633134d9, 0x4248ed72),
  (0x643c5793, 0x424eb76c),
  (0x64627fa3, 0x424f7453),
  (0x655890d3, 0x4254d1f9),
  (0x6628c860, 0x42595e46),
  (0x662bbd63, 0x4259700e),
  (0x6894cb96, 0x4266ba1e),
  (0x69a510d0, 0x426caff2),
  (0x6b68cf96, 0x4276616f),
  (0x6c9f23eb, 0x427d2d35),
  (0x6cec9d3a, 0x427ec360),
  (0x6df054f2, 0x42822f73),
  (0x6eb1a8ec, 0x42845a89),
  (0x72ecc271, 0x429004b2),
  (0x7385dee8, 0x4291a68d),
  (0x74096a73, 0x429316d3),
  (0x7967ec37, 0x42a1ffb7),
  (0x79f08b30, 0x42a3754b),
  (0x7a054203, 0x42a3a9ca),
  (0x7d18b8f4, 0x42ac40f2)
-- END asinhfHard
]

/-- **The axiom of `asinhf`**, decided by `tools/tmd/tmd_asinhf.c asinh`: the words `0 … 0x7f7fffff`.
Its statement is also proved, in the kernel, by `Mathri.TMD.asinhf_tmd_proved`
(`Mathri.Asinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom asinhf_tmd : HypTMD 16 Real.arsinh (· < 0x7f800000) asinhfHard

/-- The inputs whose `acosh x` lies too close to a rounding boundary, with the word of
`RN(acosh x)`. -/
def acoshfHard : List (Nat × Nat) := [
-- BEGIN acoshfHard
  (0x3fbf0ef7, 0x3f74b04e),
  (0x41b5b653, 0x40743387),
  (0x424d0074, 0x40942720),
  (0x4296b2ab, 0x40a07cca),
  (0x42afb693, 0x40a566fb),
  (0x43cee7aa, 0x40d6fe61),
  (0x43db811a, 0x40d8e2a1),
  (0x4510c05a, 0x41070d54),
  (0x4559f1c7, 0x410d9981),
  (0x4a2be14f, 0x4178b43f),
  (0x4af7325a, 0x4184cde8),
  (0x4b770db3, 0x418a5849),
  (0x4b88ff78, 0x418b2c45),
  (0x4bdd65a5, 0x418f034a),
  (0x4ce04ebe, 0x419a352c),
  (0x4e05f412, 0x41a6b811),
  (0x4f64ab24, 0x41b6166f),
  (0x51ea304f, 0x41d2011d),
  (0x542f989d, 0x41eb6d3c),
  (0x55a10e9a, 0x41fb5eee),
  (0x5a842ba3, 0x42189ee2),
  (0x5b18e163, 0x421bf9b9),
  (0x5b79890b, 0x421def6c),
  (0x5d000341, 0x42265b10),
  (0x5d0b2d5b, 0x4226b0b1),
  (0x5e68984e, 0x422e4a21),
  (0x5e7bcaae, 0x422e9b56),
  (0x5ee4c24a, 0x4230fee2),
  (0x5f145685, 0x42320918),
  (0x623467ba, 0x42437434),
  (0x633134d9, 0x4248ed72),
  (0x643c5793, 0x424eb76c),
  (0x64627fa3, 0x424f7453),
  (0x655890d3, 0x4254d1f9),
  (0x6628c860, 0x42595e46),
  (0x662bbd63, 0x4259700e),
  (0x6894cb96, 0x4266ba1e),
  (0x69a510d0, 0x426caff2),
  (0x6b68cf96, 0x4276616f),
  (0x6c9f23eb, 0x427d2d35),
  (0x6cec9d3a, 0x427ec360),
  (0x6df054f2, 0x42822f73),
  (0x6eb1a8ec, 0x42845a89),
  (0x72ecc271, 0x429004b2),
  (0x7385dee8, 0x4291a68d),
  (0x74096a73, 0x429316d3),
  (0x7967ec37, 0x42a1ffb7),
  (0x79f08b30, 0x42a3754b),
  (0x7a054203, 0x42a3a9ca),
  (0x7d18b8f4, 0x42ac40f2)
-- END acoshfHard
]

/-- **The axiom of `acoshf`**, decided by `tools/tmd/tmd_asinhf.c acosh`: the words
`0x3f800000 … 0x7f7fffff`. Its statement is also proved, in the kernel, by
`Mathri.TMD.acoshf_tmd_proved` (`Mathri.Asinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom acoshf_tmd : HypTMD 16 Real.arcosh (fun w => 0x3f800000 ≤ w ∧ w < 0x7f800000) acoshfHard

/-- The inputs whose `atanh x` lies too close to a rounding boundary, with the word of
`RN(atanh x)`. -/
def atanhfHard : List (Nat × Nat) := [
-- BEGIN atanhfHard
  (0x39b89ba2, 0x39b89ba3),
  (0x3a71e7a1, 0x3a71e7a6),
  (0x3ad637eb, 0x3ad637f7),
  (0x3dcd9576, 0x3dce4751),
  (0x3ddc2ece, 0x3ddd0980)
-- END atanhfHard
]

/-- **The axiom of `atanhf`**, decided by `tools/tmd/tmd_asinhf.c atanh`: the words `0 … 0x3f7fffff`.
Its statement is also proved, in the kernel, by `Mathri.TMD.atanhf_tmd_proved`
(`Mathri.Asinh.F32.CR.TMDProof`, in the optional target `MathriTMD`). -/
axiom atanhf_tmd : HypTMD 16 Real.artanh (· < 0x3f800000) atanhfHard

end Mathri.TMD
