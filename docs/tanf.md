# `mathri_tanf_*`: binary32 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `tanf` | 58.5 / 19.0 | 58.5 / 18.9 | 58.4 / 18.9 | 58.5 / 18.9 |
| `mathri_tanf_cr` | 55.8 / 11.5<br>(55.8 / 11.5) | 185 / 186<br>(187 / 187) | 188 / 186<br>(187 / 187) | 196 / 197<br>(198 / 199) |
| `mathri_tanf_cr_x4` | 78.0 / 8.3<br>(78.0 / 8.3) | 236 / 62.3<br>(237 / 62.5) | 236 / 62.2<br>(237 / 62.2) | 236 / 61.7<br>(239 / 62.2) |
| `mathri_tanf_cr_x8` | 117 / 7.9<br>(117 / 8.0) | 326 / 39.2<br>(327 / 39.2) | 327 / 39.4<br>(327 / 39.3) | 336 / 39.7<br>(336 / 39.7) |
| `mathri_tanf_cr_x16` | 168 / 8.8<br>(168 / 8.7) | 517 / 31.6<br>(517 / 32.0) | 517 / 31.9<br>(517 / 31.8) | 528 / 32.1<br>(527 / 32.0) |
| `mathri_tanf_p0` | 65.2 / 13.0<br>(68.6 / 13.1) | 77.0 / 13.0<br>(80.6 / 16.1) | 77.1 / 13.1<br>(80.6 / 16.0) | 77.0 / 13.0<br>(80.6 / 16.1) |
| `mathri_tanf_p0_x4` | 79.9 / 7.9<br>(82.7 / 8.8) | 95.0 / 13.4<br>(97.4 / 14.2) | 95.0 / 13.3<br>(97.6 / 14.2) | 95.0 / 13.3<br>(97.6 / 14.2) |
| `mathri_tanf_p0_x8` | 134 / 8.2<br>(117 / 8.3) | 157 / 13.0<br>(145 / 13.5) | 158 / 12.9<br>(145 / 13.6) | 157 / 12.9<br>(145 / 13.6) |
| `mathri_tanf_p0_x16` | 151 / 7.8<br>(170 / 8.8) | 225 / 12.2<br>(242 / 13.3) | 226 / 12.1<br>(241 / 13.2) | 226 / 12.1<br>(242 / 13.3) |
| `mathri_tanf_in` | 77.8 / 14.5<br>(77.5 / 14.5) | 159 / 159<br>(159 / 159) | 159 / 159<br>(159 / 159) | 159 / 159<br>(159 / 159) |
| `mathri_tanf_in_x4` | 92.4 / 11.3<br>(92.4 / 11.3) | 184 / 48.3<br>(184 / 48.1) | 183 / 48.3<br>(184 / 47.9) | 184 / 48.3<br>(183 / 47.5) |
| `mathri_tanf_in_x8` | 131 / 10.8<br>(130 / 10.9) | 226 / 27.8<br>(226 / 27.9) | 226 / 27.8<br>(226 / 27.9) | 226 / 27.8<br>(226 / 27.9) |
| `mathri_tanf_in_x16` | 190 / 10.9<br>(190 / 10.8) | 318 / 19.9<br>(319 / 19.8) | 320 / 19.8<br>(317 / 19.9) | 320 / 19.8<br>(319 / 19.8) |

The 79 exceptions of `mathri_tanf_cr` are printed as nested selects, which cost its vector versions much more than the scalar one.

## Programs

`mathri_tanf_*` run the reductions and the kernel of [`mathri_sinf_cr`](sinf.md) at the entries `k` and `k + 64`. They divide the two results in binary64, then round to binary32. Below 2<sup>-12</sup> they return `x`.

The quotient is within 2<sup>-48</sup>·|tan x| plus a term of the reduction's error over `|cos x|` (`Mathri/Tan/F32/Err.lean`). That term stays within 2<sup>-26</sup>·|tan x| because `|sin x|·|cos x|` is bounded below at every binary32 input:

* at least 2<sup>-32</sup> from 2<sup>-12</sup> to 2<sup>20</sup>, as no `2x` there is within 2<sup>-30</sup> of a nonzero multiple of π (`Mathri/F32/PiDistHCert.lean`);
* at least 2<sup>-62</sup> beyond.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_tanf_cr` is that program with the hard cases of its TMD axiom as exceptions; it uses no FMA, so it is its own FMA-free program. `mathri_tanf_p0` is that program with a reduction, a kernel with FMA and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

## Correct rounding

`mathri_tanf_cr` rests on `Mathri.TMD.tanf_tmd` in [`Mathri/Tan/F32/CR/TMD.lean`](../Mathri/Tan/F32/CR/TMD.lean): its 79 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_tanf.c`](../tools/tmd_tanf.c).

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.tanf_tmd_proved` in [`Mathri/Tan/F32/CR/TMDProof.lean`](../Mathri/Tan/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.tanf_cr` restates `mathri_tanf_cr` with it. The lanes and the chain of `cos 2^m`, `sin 2^m` are those of `sinf` ([sinf.md](sinf.md#correct-rounding)); [`tools/gen_tanf_cert.py`](../tools/gen_tanf_cert.py) writes a region per binade, `115 ≤ E ≤ 254` ([`Mathri/Tan/F32/CR/Cert/`](../Mathri/Tan/F32/CR/Cert)), of tiles, lanes checked alone and hard cases. A tile at `J_b` is the lanes `J_b + a·m1 + b·m2`, `a < A`, `b < 2^LB`, for two offsets of its shape whose `±m_i·d` lie just above a multiple of π: `δ_i = arctan(tan(±m_i·d))` is bounded from an enclosure of `tan(±m_i·d)`, so no π is needed, and `tan x = ±tan(y + a·δ1 + b·δ2)` with `y = ±x_b` (`Mathri.LaneGeo.tfTile` in [`Mathri/Tan/F32/CR/TMDLanes.lean`](../Mathri/Tan/F32/CR/TMDLanes.lean)). The tile checks the Taylor series of `tan` at `y`, on the rows of the powers of `w = (a·δ1 + b·δ2)/U` built once per shape, against the midpoints of the output binade of `tan y`, with the margin of `b(x)` (`Mathri.F32.tanfB_le`, `Mathri.F32.tf_round`). The enclosures of `cos`, `sin` at the start of a tile, at 200 bits, come from the previous tile's by a rotation by one of a few steps of the shape, or afresh from the chain. A lane of a tile that fails, or that no tile holds, is checked alone from `cos x`, `sin x` (`tfLone`), or is a hard case, whose enclosure lies within half an ulp of the listed word (`tfHard`). A bitmap of the lanes proves the cover: a tile's lanes are the product of two runs of ones, `Σ 2^(a·m1) · Σ 2^(b·m2)`, whose bits are distinct sums as `m1` and `m2` are coprime and one run is shorter than the other's step (`Mathri.F32.tfCover_lane`). The 140 regions hold 371,842 tiles and 679 lanes checked alone. The default build keeps the axiom, because the proof costs about 7½ hours of kernel time.

## Interval version

`mathri_tanf_in` returns a strict enclosure `[lo, hi]` of `tan x` (`TanSpec32In`, theorem `Mathri.Tan.tanInFn_spec`, [`Mathri/Tan/F32/IN/Spec.lean`](../Mathri/Tan/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `tan x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_tanf_cr` returns in the directed rounding modes): the binary64 quotient of `mathri_tanf_cr` without its final rounding (`tfMainQ`), in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `tan x` lies strictly between `x` and its neighbour away from zero, the ends; `±0` gives `[x, x]`. Its strict axiom `Mathri.TMD.tanf_in_tmd` ([`Mathri/Tan/F32/IN/TMD.lean`](../Mathri/Tan/F32/IN/TMD.lean), `tools/tmd_tanf.c in`) has the quotient's bound plus 2<sup>-150</sup> and lists 117 positive hard inputs, taken as exceptions for both signs since `tan` is odd. `tan x ≠ 0` on a nonzero binary32 because π is irrational.

## Directed rounding modes

`mathri_tanf_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and its FMA-free variant are faithful in every rounding mode (theorems `Mathri.Tan.F32.P0.Gen.any` and `Mathri.Tan.F32.P0.Gen.noFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Tan/F32/AnyMode/` and `Mathri/Tan/F32/P0/`). In a directed mode, the Cody–Waite reduction of `mathri_sinf_cr` takes the floor or the ceiling of `x·128/π` instead of the nearest integer. So `|t|` can approach 1 and the table index can name the neighbouring entry. Near a multiple of π the kernel then cancels, and the result is no longer faithful. The program therefore rounds the integer on the bits of its word, which is the same in every mode:

    kf = x·128/π + 1.5·2^30                          kf in [2^30, 2^31), the integer part in its low word
    n  = (mantissa(kf) + 2^21) >> 22                 K = n - 2^29, rounded to nearest on the integer bits
    t  = (x·MHI - (double)K) + x·MLO,  index = n mod 256

`|t| ≤ 1/2 + 2^-20` then holds in every mode, and `x·MHI - K` stays exact. The Payne–Hanek path is unchanged and is proved in any mode. With FMA the kernel of `mathri_sinf_cr` runs its two even polynomials and its two Horner steps one FMA each (`Mathri.Sin.KerImpl.fma`, `Mathri/Sin/F32/P0/AnyKerFma.lean`), the FMA-free variant runs it as it is (`KerImpl.plain`):

    t2 = t·t;  cst = cs·t
    r  = fma(sn·t2, fma(D1, t2, D0), sn) + fma(cst·t2, fma(S1, t2, S0), cst)

In any mode the rounding error of either kernel is within that of the FMA-free kernel (`crKFma_roundM`, `Mathri.Sin.KRoundOK`), and one proof covers both. The quotient comes from a division in the caller's mode (`divM_relErr`). The kernel stays within `2^-25` relative, and the last rounding is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). Round-to-nearest results stay within the faithful bound, but they may differ from those of `mathri_tanf_cr`'s program.

On the M4, without FMA and with the rounding on the words in every mode, this cost more than the other `_p0` programs: 18.2 / 3.1, against 12.6 / 2.6 with the guard, and the x16 version went from 1.85 to 2.55 ns per element. In round-down the scalar function was 18.3 / 3.2, where the guard's mode switch cost 31.2 / 32.2.

In round-down, round-up and round-toward-zero, `mathri_tanf_cr` and its SPMD versions return the end of `mathri_tanf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).
