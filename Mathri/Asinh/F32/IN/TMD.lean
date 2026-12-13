/-
The axioms of `mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in`: the strict
table-maker's dilemma, decided for every binary32 input of their main paths by
`tools/tmd_asinhf.c <f> in` with MPFR (`tools/tmd_in.h`), in the form of
`Mathri.TMD.HypInTMD`.

For each enumerated `x`, with `F` the function at `x`, either `x` is listed together with the words
of `RD(F)` and `RU(F)`, or no binary32 at all lies within `b(F) = 16·2^-53·|F| + 2^-150` of `F`,
where `16·2^-53·|F|` bounds the error of the binary64 kernel of `mathri_<f>f_cr` (as
`Mathri.TMD.asinhf_tmd`) and the `2^-150` keeps `+0` out of reach. The enumerated words:
- `asinh`: from `2^-12` up to the largest finite binary32 (negative inputs follow by parity; below,
  the program takes its own path);
- `acosh`: above `1` (`acosh 1 = 0` has its own path);
- `atanh`: from `2^-12` up to below `1`.

Audit: each list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_asinhf tools/tmd_asinhf.c -lmpfr -lgmp -lpthread
    for f in asinh acosh atanh; do
      ./tmd_asinhf $f in | diff - <(sed -n "/^-- BEGIN ${f}fInHard/,/^-- END ${f}fInHard/p" \
        Mathri/Asinh/F32/IN/TMD.lean)
    done
-/
module

public import Mathri.Sinh.F32.IN.TMD
public import Mathri.Asinh.Spec

@[expose] public section

namespace Mathri.TMD

/-- The inputs with a binary32 within `b` of `arsinh x`, with the words of the ends. -/
def asinhfInHard : List (Nat × Nat × Nat) := [
-- BEGIN asinhfInHard
  (0x3afa8d3a, 0x3afa8d30, 0x3afa8d31),
  (0x3b563809, 0x3b5637f0, 0x3b5637f1),
  (0x3be4e68b, 0x3be4e610, 0x3be4e611),
  (0x3ca05aea, 0x3ca0584a, 0x3ca0584b),
  (0x3df717d3, 0x3df67f5b, 0x3df67f5c),
  (0x3e5983ef, 0x3e57e976, 0x3e57e977),
  (0x454f0281, 0x410cc6a9, 0x410cc6aa),
  (0x45abaf26, 0x4114df64, 0x4114df65),
  (0x45e19b90, 0x41193e2d, 0x41193e2e),
  (0x47d2b0e2, 0x41448283, 0x41448284),
  (0x47e7296f, 0x4145fe52, 0x4145fe53),
  (0x481c5bff, 0x414ad412, 0x414ad413),
  (0x49d29048, 0x4170dc8f, 0x4170dc90),
  (0x4c803f2c, 0x4195bc35, 0x4195bc36),
  (0x4dbbe9de, 0x41a3e1bb, 0x41a3e1bc),
  (0x4f8ffb03, 0x41b7ee9a, 0x41b7ee9b),
  (0x4f99cf82, 0x41b875db, 0x41b875dc),
  (0x505e2c72, 0x41c0f28d, 0x41c0f28e),
  (0x50666c5e, 0x41c13d37, 0x41c13d38),
  (0x515fc20a, 0x41cc183b, 0x41cc183c),
  (0x52bb7744, 0x41db5080, 0x41db5081),
  (0x542cf3d3, 0x41eb4e2b, 0x41eb4e2c),
  (0x5539c419, 0x41f6f7ab, 0x41f6f7ac),
  (0x5600826b, 0x41ff1c24, 0x41ff1c25),
  (0x58719e31, 0x420d2bb5, 0x420d2bb6),
  (0x591bc863, 0x4210f5d9, 0x4210f5da),
  (0x5b8630d7, 0x421e39fa, 0x421e39fb),
  (0x5bc920bc, 0x421fd85f, 0x421fd860),
  (0x5c569e88, 0x4222e0a3, 0x4222e0a4),
  (0x5f45b6ce, 0x42332f52, 0x42332f53),
  (0x606923b5, 0x423963a8, 0x423963a9),
  (0x60afe32a, 0x423b08e2, 0x423b08e3),
  (0x6109180c, 0x423ccf82, 0x423ccf83),
  (0x62f7a05a, 0x42477e4d, 0x42477e4e),
  (0x6502c1af, 0x4252cd4e, 0x4252cd4f),
  (0x65de7ca6, 0x4257b360, 0x4257b361),
  (0x6747db99, 0x425f96e2, 0x425f96e3),
  (0x67b18803, 0x4261e35d, 0x4261e35e),
  (0x68db140c, 0x42684643, 0x42684644),
  (0x6a44c84a, 0x427029b3, 0x427029b4),
  (0x6af5041e, 0x4273cff9, 0x4273cffa),
  (0x6b251fde, 0x427501a9, 0x427501aa),
  (0x6c31ffbb, 0x427ada1b, 0x427ada1c),
  (0x6c34a3d8, 0x427ae92f, 0x427ae930),
  (0x6c590be4, 0x427ba532, 0x427ba533),
  (0x6d71014f, 0x4280cdfe, 0x4280cdff),
  (0x71699003, 0x428bd510, 0x428bd511),
  (0x76be09de, 0x429aab48, 0x429aab49),
  (0x78c19d9c, 0x42a04065, 0x42a04066),
  (0x7997f30a, 0x42a28a1b, 0x42a28a1c),
  (0x7a3d2a15, 0x42a45d29, 0x42a45d2a),
  (0x7baca90d, 0x42a85718, 0x42a85719),
  (0x7f7e7321, 0x42b2d1df, 0x42b2d1e0)
-- END asinhfInHard
]

/-- The inputs with a binary32 within `b` of `arcosh x`, with the words of the ends. -/
def acoshfInHard : List (Nat × Nat × Nat) := [
-- BEGIN acoshfInHard
  (0x40629807, 0x3ff7eadf, 0x3ff7eae0),
  (0x40787f3a, 0x4002177d, 0x4002177e),
  (0x40d1d695, 0x40245831, 0x40245832),
  (0x41d1a877, 0x407d5d4c, 0x407d5d4d),
  (0x4270b7d1, 0x40994b09, 0x40994b0a),
  (0x44208636, 0x40e50d66, 0x40e50d67),
  (0x45dc6414, 0x4118de5b, 0x4118de5c),
  (0x46be8be5, 0x412cb89f, 0x412cb8a0),
  (0x491116f2, 0x415fcfef, 0x415fcff0),
  (0x49c4e369, 0x416fc982, 0x416fc983),
  (0x4a03a512, 0x41746fe2, 0x41746fe3),
  (0x4c803f2c, 0x4195bc35, 0x4195bc36),
  (0x4dbbe9de, 0x41a3e1bb, 0x41a3e1bc),
  (0x4f8ffb03, 0x41b7ee9a, 0x41b7ee9b),
  (0x4f99cf82, 0x41b875db, 0x41b875dc),
  (0x505e2c72, 0x41c0f28d, 0x41c0f28e),
  (0x50666c5e, 0x41c13d37, 0x41c13d38),
  (0x515fc20a, 0x41cc183b, 0x41cc183c),
  (0x52bb7744, 0x41db5080, 0x41db5081),
  (0x542cf3d3, 0x41eb4e2b, 0x41eb4e2c),
  (0x5539c419, 0x41f6f7ab, 0x41f6f7ac),
  (0x5600826b, 0x41ff1c24, 0x41ff1c25),
  (0x58719e31, 0x420d2bb5, 0x420d2bb6),
  (0x591bc863, 0x4210f5d9, 0x4210f5da),
  (0x5b8630d7, 0x421e39fa, 0x421e39fb),
  (0x5bc920bc, 0x421fd85f, 0x421fd860),
  (0x5c569e88, 0x4222e0a3, 0x4222e0a4),
  (0x5f45b6ce, 0x42332f52, 0x42332f53),
  (0x606923b5, 0x423963a8, 0x423963a9),
  (0x60afe32a, 0x423b08e2, 0x423b08e3),
  (0x6109180c, 0x423ccf82, 0x423ccf83),
  (0x62f7a05a, 0x42477e4d, 0x42477e4e),
  (0x6502c1af, 0x4252cd4e, 0x4252cd4f),
  (0x65de7ca6, 0x4257b360, 0x4257b361),
  (0x6747db99, 0x425f96e2, 0x425f96e3),
  (0x67b18803, 0x4261e35d, 0x4261e35e),
  (0x68db140c, 0x42684643, 0x42684644),
  (0x6a44c84a, 0x427029b3, 0x427029b4),
  (0x6af5041e, 0x4273cff9, 0x4273cffa),
  (0x6b251fde, 0x427501a9, 0x427501aa),
  (0x6c31ffbb, 0x427ada1b, 0x427ada1c),
  (0x6c34a3d8, 0x427ae92f, 0x427ae930),
  (0x6c590be4, 0x427ba532, 0x427ba533),
  (0x6d71014f, 0x4280cdfe, 0x4280cdff),
  (0x71699003, 0x428bd510, 0x428bd511),
  (0x76be09de, 0x429aab48, 0x429aab49),
  (0x78c19d9c, 0x42a04065, 0x42a04066),
  (0x7997f30a, 0x42a28a1b, 0x42a28a1c),
  (0x7a3d2a15, 0x42a45d29, 0x42a45d2a),
  (0x7baca90d, 0x42a85718, 0x42a85719),
  (0x7f7e7321, 0x42b2d1df, 0x42b2d1e0)
-- END acoshfInHard
]

/-- The inputs with a binary32 within `b` of `artanh x`, with the words of the ends. -/
def atanhfInHard : List (Nat × Nat × Nat) := [
-- BEGIN atanhfInHard
  (0x3a7a8d2e, 0x3a7a8d32, 0x3a7a8d33),
  (0x3afa8d25, 0x3afa8d38, 0x3afa8d39),
  (0x3cb7ce0d, 0x3cb7d5f2, 0x3cb7d5f3),
  (0x3d112080, 0x3d11300e, 0x3d11300f),
  (0x3d90047c, 0x3d90416f, 0x3d904170),
  (0x3e94f69d, 0x3e9964cf, 0x3e9964d0)
-- END atanhfInHard
]

/-- **The axiom of `asinhf_in`**, decided by `tools/tmd_asinhf.c asinh in`. -/
axiom asinhf_in_tmd : HypInTMD 16 Real.arsinh (1 / 4096 ≤ ·) asinhfInHard

/-- **The axiom of `acoshf_in`**, decided by `tools/tmd_asinhf.c acosh in`. -/
axiom acoshf_in_tmd : HypInTMD 16 Real.arcosh (1 < ·) acoshfInHard

/-- **The axiom of `atanhf_in`**, decided by `tools/tmd_asinhf.c atanh in`. -/
axiom atanhf_in_tmd : HypInTMD 16 Real.artanh (fun t => 1 / 4096 ≤ t ∧ t < 1) atanhfInHard

end Mathri.TMD
