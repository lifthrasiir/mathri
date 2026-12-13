# `mathri_tanf_*`: binary32 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `tanf` | 13.3 / 3.7 |
| `mathri_tanf_cr` | 14.0 / 2.7 |
| `mathri_tanf_cr_x4` | 18.0 / 2.0 |
| `mathri_tanf_cr_x8` | 29.6 / 2.0 |
| `mathri_tanf_cr_x16` | 42.2 / 2.2 |
| `mathri_tanf_p0` | 18.2 / 3.1 |
| `mathri_tanf_p0_x4` | 22.3 / 2.6 |
| `mathri_tanf_p0_x8` | 30.7 / 2.4 |
| `mathri_tanf_p0_x16` | 46.3 / 2.6 |
| `mathri_tanf_in` | 17.9 / 3.6 |
| `mathri_tanf_in_x4` | 22.4 / 2.8 |
| `mathri_tanf_in_x8` | 32.1 / 2.6 |
| `mathri_tanf_in_x16` | 47.0 / 2.7 |

The 79 exceptions of `mathri_tanf_cr` are printed as nested selects, which cost its vector versions much more than the scalar one.

## Programs

`mathri_tanf_*` run the reductions and the kernel of [`mathri_sinf_cr`](sinf.md) at the entries `k` and `k + 64`. They divide the two results in binary64, then round to binary32. Below 2<sup>-12</sup> they return `x`.

The quotient is within 2<sup>-48</sup>·|tan x| plus a term of the reduction's error over `|cos x|` (`Mathri/Tan/F32/Err.lean`). That term stays within 2<sup>-26</sup>·|tan x| because `|sin x|·|cos x|` is bounded below at every binary32 input:

* at least 2<sup>-32</sup> from 2<sup>-12</sup> to 2<sup>20</sup>, as no `2x` there is within 2<sup>-30</sup> of a nonzero multiple of π (`Mathri/F32/PiDistHCert.lean`);
* at least 2<sup>-62</sup> beyond.

So `mathri_tanf_p0` is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_tanf_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program.

## Correct rounding

`mathri_tanf_cr` rests on `Mathri.TMD.tanf_tmd` in [`Mathri/Tan/F32/CR/TMD.lean`](../Mathri/Tan/F32/CR/TMD.lean): its 79 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_tanf.c`](../tools/tmd_tanf.c).

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.tanf_tmd_proved` in [`Mathri/Tan/F32/CR/TMDProof.lean`](../Mathri/Tan/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.tanf_cr` restates `mathri_tanf_cr` with it. The lanes and the chain of `cos 2^m`, `sin 2^m` are those of `sinf` ([sinf.md](sinf.md#correct-rounding)); [`tools/gen_tanf_cert.py`](../tools/gen_tanf_cert.py) writes a region per binade, `115 ≤ E ≤ 254` ([`Mathri/Tan/F32/CR/Cert/`](../Mathri/Tan/F32/CR/Cert)), of tiles, lanes checked alone and hard cases. A tile at `J_b` is the lanes `J_b + a·m1 + b·m2`, `a < A`, `b < 2^LB`, for two offsets of its shape whose `±m_i·d` lie just above a multiple of π: `δ_i = arctan(tan(±m_i·d))` is bounded from an enclosure of `tan(±m_i·d)`, so no π is needed, and `tan x = ±tan(y + a·δ1 + b·δ2)` with `y = ±x_b` (`Mathri.LaneGeo.tfTile` in [`Mathri/Tan/F32/CR/TMDLanes.lean`](../Mathri/Tan/F32/CR/TMDLanes.lean)). The tile checks the Taylor series of `tan` at `y`, on the rows of the powers of `w = (a·δ1 + b·δ2)/U` built once per shape, against the midpoints of the output binade of `tan y`, with the margin of `b(x)` (`Mathri.F32.tanfB_le`, `Mathri.F32.tf_round`). The enclosures of `cos`, `sin` at the start of a tile, at 200 bits, come from the previous tile's by a rotation by one of a few steps of the shape, or afresh from the chain. A lane of a tile that fails, or that no tile holds, is checked alone from `cos x`, `sin x` (`tfLone`), or is a hard case, whose enclosure lies within half an ulp of the listed word (`tfHard`). A bitmap of the lanes proves the cover: a tile's lanes are the product of two runs of ones, `Σ 2^(a·m1) · Σ 2^(b·m2)`, whose bits are distinct sums as `m1` and `m2` are coprime and one run is shorter than the other's step (`Mathri.F32.tfCover_lane`). The 140 regions hold 371,842 tiles and 679 lanes checked alone. The default build keeps the axiom, because the proof costs about 7½ hours of kernel time.

## Interval version

`mathri_tanf_in` returns a strict enclosure `[lo, hi]` of `tan x` (`TanSpec32In`, theorem `Mathri.Tan.tanInFn_spec`, [`Mathri/Tan/F32/IN/Spec.lean`](../Mathri/Tan/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `tan x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_tanf_cr` returns in the directed rounding modes): the binary64 quotient of `mathri_tanf_cr` without its final rounding (`tfMainQ`), in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `tan x` lies strictly between `x` and its neighbour away from zero, the ends; `±0` gives `[x, x]`. Its strict axiom `Mathri.TMD.tanf_in_tmd` ([`Mathri/Tan/F32/IN/TMD.lean`](../Mathri/Tan/F32/IN/TMD.lean), `tools/tmd_tanf.c in`) has the quotient's bound plus 2<sup>-150</sup> and lists 117 positive hard inputs, taken as exceptions for both signs since `tan` is odd. `tan x ≠ 0` on a nonzero binary32 because π is irrational.

## Directed rounding modes

`mathri_tanf_p0` and its SPMD versions have no rounding-mode guard: they are faithful in every rounding mode (theorem `Mathri.Tan.F32.Inst.p0_any`; proofs in `Mathri/Tan/F32/AnyMode/`). In a directed mode, the Cody–Waite reduction of `mathri_sinf_cr` takes the floor or the ceiling of `x·128/π` instead of the nearest integer. So `|t|` can approach 1 and the table index can name the neighbouring entry. Near a multiple of π the kernel then cancels, and the result is no longer faithful. The program therefore rounds the integer on the bits of its word, which is the same in every mode:

    kf = x·128/π + 1.5·2^30                          kf in [2^30, 2^31), the integer part in its low word
    n  = (mantissa(kf) + 2^21) >> 22                 K = n - 2^29, rounded to nearest on the integer bits
    t  = (x·MHI - (double)K) + x·MLO,  index = n mod 256

`|t| ≤ 1/2 + 2^-20` then holds in every mode, and `x·MHI - K` stays exact. The Payne–Hanek path is unchanged and is proved in any mode. The quotient comes from a division in the caller's mode (`divM_relErr`). The kernel stays within `2^-25` relative, and the last rounding is on the words (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)). Round-to-nearest results stay within the faithful bound, but they may differ from those of before.

On the M4 this costs more than the other `_p0` programs: 18.2 / 3.1, against 12.6 / 2.6 with the guard, and the x16 version goes from 1.85 to 2.55 ns per element. In round-down the scalar function is 18.3 / 3.2, where the guard's mode switch cost 31.2 / 32.2.

In round-down, round-up and round-toward-zero, `mathri_tanf_cr` and its SPMD versions return the end of `mathri_tanf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); they run `mathri_tanf_cr`'s own program first in round-to-nearest, for its exception flags. `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).
