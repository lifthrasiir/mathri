/-
The one axiom of `mathri_expm1_in`: the strict table-maker's dilemma of binary64 `expm1`.

For a finite binary64 `x` with `|x| ≥ 2^-54`, `-0x1.2b708872320e2p+5 < x < 1024·log 2` and `x`
none of the inputs of `expm1InHard`, no finite binary64 lies within `2^-118·|e^x - 1|` of
`e^x - 1`: the bound of `Mathri.TMD.expm1_tmd`, with binary64 numbers in place of the midpoints.
`e^x - 1` is irrational for every rational `x ≠ 0`, so no input is exact. Below `2^-54`,
`e^x - 1` lies strictly between `x` and the next binary64 above it; from the lower end down,
strictly between `-1` and the next one; from `1024·log 2` up, above the largest finite binary64:
there the program needs no axiom.

The `138` inputs of `expm1InHard` come closer, all with `|x| < 2^-37`: `x + x²/2` lies on or next
to a binary64 there, and the next terms leave it by as little as `2^-150.4·|e^x - 1|`
(`x = ±0x1.7fffffffffffdp-49`). For each the axiom states the two adjacent binary64 numbers
(their words) that `e^x - 1` lies strictly between.

As `expm1_tmd`, it is not decided here. It rests on the published searches for hard-to-round
cases of binary64 `expm1`, whose results CORE-MATH lists in `src/binary64/expm1/expm1.wc`
(https://gitlab.inria.fr/core-math/core-math), for every rounding mode, so near binary64 numbers
as well as midpoints, from `2^-52.5` in magnitude; below, `x²/2` stays between `1/8` and `1/2` ulp
of `x`.

Audit: `tools/tmd/tmd_expm1.c in` recomputes every listed input of both signs with MPFR, the `2^20`
words on each side of `±2^-54`, `±2^-53`, `±2^-52.5`, `-53·log 2` (where `e^x - 1` crosses
`-1 + 2^-53`), the lower end and `1024·log 2`, and the brackets of the `138` inputs. The closest
of the others is `0x1.4ffffffffedap-38`, at `2^-117.993·|e^x - 1|`.

    cc -O2 -o tmd_expm1 tools/tmd/tmd_expm1.c -lmpfr -lgmp -lpthread
    ./tmd_expm1 in core-math/src/binary64/expm1/expm1.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs nearer than `2^-118·|e^x - 1|` to a binary64: the words of `x`, of the binary64
below `e^x - 1` and of the one above. -/
def expm1InHard : List (ℕ × ℕ × ℕ) := [
  (0x3ce7fffffffffffd, 0x3ce8000000000005, 0x3ce8000000000006),
  (0x3cf7fffffffffffa, 0x3cf800000000000b, 0x3cf800000000000c),
  (0x3d07fffffffffff4, 0x3d08000000000017, 0x3d08000000000018),
  (0x3d17ffffffffffe8, 0x3d1800000000002f, 0x3d18000000000030),
  (0x3d21ffffffffffe5, 0x3d22000000000035, 0x3d22000000000036),
  (0x3d27ffffffffffd0, 0x3d2800000000005f, 0x3d28000000000060),
  (0x3d2dffffffffffb5, 0x3d2e000000000095, 0x3d2e000000000096),
  (0x3d31ffffffffffca, 0x3d3200000000006b, 0x3d3200000000006c),
  (0x3d37ffffffffffa0, 0x3d380000000000bf, 0x3d380000000000c0),
  (0x3d3dffffffffff6a, 0x3d3e00000000012b, 0x3d3e00000000012c),
  (0x3d41ffffffffff94, 0x3d420000000000d7, 0x3d420000000000d8),
  (0x3d44ffffffffff6d, 0x3d45000000000125, 0x3d45000000000126),
  (0x3d47ffffffffff40, 0x3d4800000000017f, 0x3d48000000000180),
  (0x3d4affffffffff0d, 0x3d4b0000000001e5, 0x3d4b0000000001e6),
  (0x3d4dfffffffffed4, 0x3d4e000000000257, 0x3d4e000000000258),
  (0x3d51ffffffffff28, 0x3d520000000001af, 0x3d520000000001b0),
  (0x3d54fffffffffeda, 0x3d5500000000024b, 0x3d5500000000024c),
  (0x3d57fffffffffe80, 0x3d580000000002ff, 0x3d58000000000300),
  (0x3d5afffffffffe1a, 0x3d5b0000000003cb, 0x3d5b0000000003cc),
  (0x3d5dfffffffffda8, 0x3d5e0000000004af, 0x3d5e0000000004b0),
  (0x3d607ffffffffe95, 0x3d608000000002d5, 0x3d608000000002d6),
  (0x3d61fffffffffe50, 0x3d6200000000035f, 0x3d62000000000360),
  (0x3d637ffffffffe05, 0x3d638000000003f5, 0x3d638000000003f6),
  (0x3d64fffffffffdb4, 0x3d65000000000497, 0x3d65000000000498),
  (0x3d667ffffffffd5d, 0x3d66800000000545, 0x3d66800000000546),
  (0x3d67fffffffffd00, 0x3d680000000005ff, 0x3d68000000000600),
  (0x3d697ffffffffc9d, 0x3d698000000006c5, 0x3d698000000006c6),
  (0x3d6afffffffffc34, 0x3d6b000000000797, 0x3d6b000000000798),
  (0x3d6c7ffffffffbc5, 0x3d6c800000000875, 0x3d6c800000000876),
  (0x3d6dfffffffffb50, 0x3d6e00000000095f, 0x3d6e000000000960),
  (0x3d6f7ffffffffad5, 0x3d6f800000000a55, 0x3d6f800000000a56),
  (0x3d707ffffffffd2a, 0x3d708000000005ab, 0x3d708000000005ac),
  (0x3d71fffffffffca0, 0x3d720000000006bf, 0x3d720000000006c0),
  (0x3d737ffffffffc0a, 0x3d738000000007eb, 0x3d738000000007ec),
  (0x3d74fffffffffb68, 0x3d7500000000092f, 0x3d75000000000930),
  (0x3d767ffffffffaba, 0x3d76800000000a8b, 0x3d76800000000a8c),
  (0x3d77fffffffffa00, 0x3d78000000000bff, 0x3d78000000000c00),
  (0x3d797ffffffff93a, 0x3d79800000000d8b, 0x3d79800000000d8c),
  (0x3d7afffffffff868, 0x3d7b000000000f2f, 0x3d7b000000000f30),
  (0x3d7c7ffffffff78a, 0x3d7c8000000010eb, 0x3d7c8000000010ec),
  (0x3d7dfffffffff6a0, 0x3d7e0000000012bf, 0x3d7e0000000012c0),
  (0x3d7f7ffffffff5aa, 0x3d7f8000000014ab, 0x3d7f8000000014ac),
  (0x3d807ffffffffa54, 0x3d80800000000b57, 0x3d80800000000b58),
  (0x3d813ffffffff9cd, 0x3d81400000000c65, 0x3d81400000000c66),
  (0x3d81fffffffff940, 0x3d82000000000d7f, 0x3d82000000000d80),
  (0x3d82bffffffff8ad, 0x3d82c00000000ea5, 0x3d82c00000000ea6),
  (0x3d837ffffffff814, 0x3d83800000000fd7, 0x3d83800000000fd8),
  (0x3d843ffffffff775, 0x3d84400000001115, 0x3d84400000001116),
  (0x3d84fffffffff6d0, 0x3d8500000000125f, 0x3d85000000001260),
  (0x3d85bffffffff625, 0x3d85c000000013b5, 0x3d85c000000013b6),
  (0x3d867ffffffff574, 0x3d86800000001517, 0x3d86800000001518),
  (0x3d873ffffffff4bd, 0x3d87400000001685, 0x3d87400000001686),
  (0x3d87fffffffff400, 0x3d880000000017ff, 0x3d88000000001800),
  (0x3d88bffffffff33d, 0x3d88c00000001985, 0x3d88c00000001986),
  (0x3d897ffffffff274, 0x3d89800000001b17, 0x3d89800000001b18),
  (0x3d8a3ffffffff1a5, 0x3d8a400000001cb5, 0x3d8a400000001cb6),
  (0x3d8afffffffff0d0, 0x3d8b000000001e5f, 0x3d8b000000001e60),
  (0x3d8bbfffffffeff5, 0x3d8bc00000002015, 0x3d8bc00000002016),
  (0x3d8c7fffffffef14, 0x3d8c8000000021d7, 0x3d8c8000000021d8),
  (0x3d8d3fffffffee2d, 0x3d8d4000000023a5, 0x3d8d4000000023a6),
  (0x3d8dffffffffed40, 0x3d8e00000000257f, 0x3d8e000000002580),
  (0x3d8ebfffffffec4d, 0x3d8ec00000002765, 0x3d8ec00000002766),
  (0x3d8f7fffffffeb54, 0x3d8f800000002957, 0x3d8f800000002958),
  (0x3d907ffffffff4a8, 0x3d908000000016af, 0x3d908000000016b0),
  (0x3d913ffffffff39a, 0x3d914000000018cb, 0x3d914000000018cc),
  (0x3d91fffffffff280, 0x3d92000000001aff, 0x3d92000000001b00),
  (0x3d92bffffffff15a, 0x3d92c00000001d4b, 0x3d92c00000001d4c),
  (0x3d937ffffffff028, 0x3d93800000001faf, 0x3d93800000001fb0),
  (0x3d943fffffffeeea, 0x3d9440000000222b, 0x3d9440000000222c),
  (0xbce8000000000003, 0xbce7fffffffffffb, 0xbce7fffffffffffa),
  (0xbcf8000000000006, 0xbcf7fffffffffff5, 0xbcf7fffffffffff4),
  (0xbd0800000000000c, 0xbd07ffffffffffe9, 0xbd07ffffffffffe8),
  (0xbd18000000000018, 0xbd17ffffffffffd1, 0xbd17ffffffffffd0),
  (0xbd2200000000001b, 0xbd21ffffffffffcb, 0xbd21ffffffffffca),
  (0xbd28000000000030, 0xbd27ffffffffffa1, 0xbd27ffffffffffa0),
  (0xbd2e00000000004b, 0xbd2dffffffffff6b, 0xbd2dffffffffff6a),
  (0xbd32000000000036, 0xbd31ffffffffff95, 0xbd31ffffffffff94),
  (0xbd38000000000060, 0xbd37ffffffffff41, 0xbd37ffffffffff40),
  (0xbd3e000000000096, 0xbd3dfffffffffed5, 0xbd3dfffffffffed4),
  (0xbd4200000000006c, 0xbd41ffffffffff29, 0xbd41ffffffffff28),
  (0xbd45000000000093, 0xbd44fffffffffedb, 0xbd44fffffffffeda),
  (0xbd480000000000c0, 0xbd47fffffffffe81, 0xbd47fffffffffe80),
  (0xbd4b0000000000f3, 0xbd4afffffffffe1b, 0xbd4afffffffffe1a),
  (0xbd4e00000000012c, 0xbd4dfffffffffda9, 0xbd4dfffffffffda8),
  (0xbd520000000000d8, 0xbd51fffffffffe51, 0xbd51fffffffffe50),
  (0xbd55000000000126, 0xbd54fffffffffdb5, 0xbd54fffffffffdb4),
  (0xbd58000000000180, 0xbd57fffffffffd01, 0xbd57fffffffffd00),
  (0xbd5b0000000001e6, 0xbd5afffffffffc35, 0xbd5afffffffffc34),
  (0xbd5e000000000258, 0xbd5dfffffffffb51, 0xbd5dfffffffffb50),
  (0xbd6080000000016b, 0xbd607ffffffffd2b, 0xbd607ffffffffd2a),
  (0xbd620000000001b0, 0xbd61fffffffffca1, 0xbd61fffffffffca0),
  (0xbd638000000001fb, 0xbd637ffffffffc0b, 0xbd637ffffffffc0a),
  (0xbd6500000000024c, 0xbd64fffffffffb69, 0xbd64fffffffffb68),
  (0xbd668000000002a3, 0xbd667ffffffffabb, 0xbd667ffffffffaba),
  (0xbd68000000000300, 0xbd67fffffffffa01, 0xbd67fffffffffa00),
  (0xbd69800000000363, 0xbd697ffffffff93b, 0xbd697ffffffff93a),
  (0xbd6b0000000003cc, 0xbd6afffffffff869, 0xbd6afffffffff868),
  (0xbd6c80000000043b, 0xbd6c7ffffffff78b, 0xbd6c7ffffffff78a),
  (0xbd6e0000000004b0, 0xbd6dfffffffff6a1, 0xbd6dfffffffff6a0),
  (0xbd6f80000000052b, 0xbd6f7ffffffff5ab, 0xbd6f7ffffffff5aa),
  (0xbd708000000002d6, 0xbd707ffffffffa55, 0xbd707ffffffffa54),
  (0xbd72000000000360, 0xbd71fffffffff941, 0xbd71fffffffff940),
  (0xbd738000000003f6, 0xbd737ffffffff815, 0xbd737ffffffff814),
  (0xbd75000000000498, 0xbd74fffffffff6d1, 0xbd74fffffffff6d0),
  (0xbd76800000000546, 0xbd767ffffffff575, 0xbd767ffffffff574),
  (0xbd78000000000600, 0xbd77fffffffff401, 0xbd77fffffffff400),
  (0xbd798000000006c6, 0xbd797ffffffff275, 0xbd797ffffffff274),
  (0xbd7b000000000798, 0xbd7afffffffff0d1, 0xbd7afffffffff0d0),
  (0xbd7c800000000876, 0xbd7c7fffffffef15, 0xbd7c7fffffffef14),
  (0xbd7e000000000960, 0xbd7dffffffffed41, 0xbd7dffffffffed40),
  (0xbd7f800000000a56, 0xbd7f7fffffffeb55, 0xbd7f7fffffffeb54),
  (0xbd808000000005ac, 0xbd807ffffffff4a9, 0xbd807ffffffff4a8),
  (0xbd81400000000633, 0xbd813ffffffff39b, 0xbd813ffffffff39a),
  (0xbd820000000006c0, 0xbd81fffffffff281, 0xbd81fffffffff280),
  (0xbd82c00000000753, 0xbd82bffffffff15b, 0xbd82bffffffff15a),
  (0xbd838000000007ec, 0xbd837ffffffff029, 0xbd837ffffffff028),
  (0xbd8440000000088b, 0xbd843fffffffeeeb, 0xbd843fffffffeeea),
  (0xbd85000000000930, 0xbd84ffffffffeda1, 0xbd84ffffffffeda0),
  (0xbd85c000000009db, 0xbd85bfffffffec4b, 0xbd85bfffffffec4a),
  (0xbd86800000000a8c, 0xbd867fffffffeae9, 0xbd867fffffffeae8),
  (0xbd87400000000b43, 0xbd873fffffffe97b, 0xbd873fffffffe97a),
  (0xbd88000000000c00, 0xbd87ffffffffe801, 0xbd87ffffffffe800),
  (0xbd88c00000000cc3, 0xbd88bfffffffe67b, 0xbd88bfffffffe67a),
  (0xbd89800000000d8c, 0xbd897fffffffe4e9, 0xbd897fffffffe4e8),
  (0xbd8a400000000e5b, 0xbd8a3fffffffe34b, 0xbd8a3fffffffe34a),
  (0xbd8b000000000f30, 0xbd8affffffffe1a1, 0xbd8affffffffe1a0),
  (0xbd8bc0000000100b, 0xbd8bbfffffffdfeb, 0xbd8bbfffffffdfea),
  (0xbd8c8000000010ec, 0xbd8c7fffffffde29, 0xbd8c7fffffffde28),
  (0xbd8d4000000011d3, 0xbd8d3fffffffdc5b, 0xbd8d3fffffffdc5a),
  (0xbd8e0000000012c0, 0xbd8dffffffffda81, 0xbd8dffffffffda80),
  (0xbd8ec000000013b3, 0xbd8ebfffffffd89b, 0xbd8ebfffffffd89a),
  (0xbd8f8000000014ac, 0xbd8f7fffffffd6a9, 0xbd8f7fffffffd6a8),
  (0xbd90800000000b58, 0xbd907fffffffe951, 0xbd907fffffffe950),
  (0xbd91400000000c66, 0xbd913fffffffe735, 0xbd913fffffffe734),
  (0xbd92000000000d80, 0xbd91ffffffffe501, 0xbd91ffffffffe500),
  (0xbd92c00000000ea6, 0xbd92bfffffffe2b5, 0xbd92bfffffffe2b4),
  (0xbd93800000000fd8, 0xbd937fffffffe051, 0xbd937fffffffe050),
  (0xbd94400000001116, 0xbd943fffffffddd5, 0xbd943fffffffddd4)]

/-- The statement of the axiom. -/
def Expm1InTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → -(5267796835639522 / 2 ^ 47) < val x →
    val x < 1024 * Real.log 2 →
    (∀ h ∈ expm1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → |Real.exp (val x) - 1| / 2 ^ 118 < |val y - (Real.exp (val x) - 1)|) ∧
  ∀ h ∈ expm1InHard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        Real.exp (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) - 1 ∧
      Real.exp (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) - 1 <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_expm1.c in`. -/
axiom expm1_in_tmd : Expm1InTMD

end Mathri.TMD
