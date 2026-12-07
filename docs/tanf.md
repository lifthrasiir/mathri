# `mathri_tanf_*`: binary32 tangent

Timings on the M4 are yet to be measured. On a Zen 5 (latency / throughput):

| | scalar | `_x8` |
|-|-|-|
| `mathri_tanf_p0` | 10.9 / 2.6 ns | 22.6 / 1.5 ns |
| `mathri_tanf_cr` | 14.2 / 5.5 ns | 70.2 / 7.7 ns |
| `mathri_sinf_cr` | 8.1 / 1.8 ns | |
| mingw-w64 libm `tanf` | 23.6 / 10.4 ns | |

## Programs

`mathri_tanf_*` run the reductions and the kernel of [`mathri_sinf_cr`](sinf.md) at the entries `k` and `k + 64`. They divide the two results in binary64, then round to binary32. Below 2<sup>-12</sup> they return `x`.

The quotient is within 2<sup>-48</sup>·|tan x| plus a term of the reduction's error over `|cos x|` (`Mathri/Tan/F32/Err.lean`). That term stays within 2<sup>-26</sup>·|tan x| because `|sin x|·|cos x|` is bounded below at every binary32 input:

* at least 2<sup>-32</sup> from 2<sup>-12</sup> to 2<sup>20</sup>, as no `2x` there is within 2<sup>-30</sup> of a nonzero multiple of π (`Mathri/F32/PiDistHCert.lean`);
* at least 2<sup>-62</sup> beyond.

So `mathri_tanf_p0` is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_tanf_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program.

The 79 exceptions are printed as nested selects, which cost the vector versions of `mathri_tanf_cr` much more than the scalar one.

## Correct rounding

`mathri_tanf_cr` rests on `Mathri.TMD.tanf_tmd` in [`Mathri/Tan/F32/CR/TMD.lean`](../Mathri/Tan/F32/CR/TMD.lean): its 79 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_tanf.c`](../tools/tmd_tanf.c).
