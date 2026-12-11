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
| `mathri_tanf_p0` | 14.0 / 2.5 |
| `mathri_tanf_p0_x4` | 17.7 / 1.7 |
| `mathri_tanf_p0_x8` | 27.0 / 1.7 |
| `mathri_tanf_p0_x16` | 36.9 / 1.9 |

The 79 exceptions of `mathri_tanf_cr` are printed as nested selects, which cost its vector versions much more than the scalar one.

## Programs

`mathri_tanf_*` run the reductions and the kernel of [`mathri_sinf_cr`](sinf.md) at the entries `k` and `k + 64`. They divide the two results in binary64, then round to binary32. Below 2<sup>-12</sup> they return `x`.

The quotient is within 2<sup>-48</sup>·|tan x| plus a term of the reduction's error over `|cos x|` (`Mathri/Tan/F32/Err.lean`). That term stays within 2<sup>-26</sup>·|tan x| because `|sin x|·|cos x|` is bounded below at every binary32 input:

* at least 2<sup>-32</sup> from 2<sup>-12</sup> to 2<sup>20</sup>, as no `2x` there is within 2<sup>-30</sup> of a nonzero multiple of π (`Mathri/F32/PiDistHCert.lean`);
* at least 2<sup>-62</sup> beyond.

So `mathri_tanf_p0` is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_tanf_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program.

## Correct rounding

`mathri_tanf_cr` rests on `Mathri.TMD.tanf_tmd` in [`Mathri/Tan/F32/CR/TMD.lean`](../Mathri/Tan/F32/CR/TMD.lean): its 79 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_tanf.c`](../tools/tmd_tanf.c).
