# `mathri_log2f_*`: binary32 base-2 logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `log2f` | 10.0 / 1.4 |
| `mathri_log2f_cr` | 16.4 / 2.5 |
| `mathri_log2f_cr_x4` | 20.1 / 1.5 |
| `mathri_log2f_cr_x8` | 27.2 / 1.5 |
| `mathri_log2f_cr_x16` | 30.2 / 1.4 |
| `mathri_log2f_p0` | 10.2 / 1.7 |
| `mathri_log2f_p0_x4` | 13.4 / 0.9 |
| `mathri_log2f_p0_x8` | 19.1 / 0.9 |
| `mathri_log2f_p0_x16` | 21.0 / 0.9 |

## Programs

`mathri_log2f_*` evaluate `log2 x` in binary64 and round once to binary32 (`Mathri/Log2/F32/Fn.lean`). On a positive finite `x`, with `ix` the word of `x` converted to binary64:

    u  = ix + (2^62 - OFF)                    OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of the word ix - (k + 1024)·2^52 + 2^62     x = 2^k·z exactly, z ∈ [0.7, 1.4)
    w  = z·R[j] - 1                                        exact, |w| ≤ 1/256
    y  = (k + Lh[j]) + (w·(C1 + w·(C2 + … + w·C7)) + Ll[j])

The 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `j` and `z` are read off the word with integer operations only (`l2_red` in `Mathri/Log2/F32/Red.lean`). `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `z·R[j]` exact; `Lh[j]` is a multiple of 2<sup>-44</sup> and `Lh[j] + Ll[j]` is within 2<sup>-90</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `y` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `Cᵢ` is the binary64 value nearest to (-1)<sup>i+1</sup>/(i·ln 2).

All of it is produced by [`tools/synth_log2f.py`](../tools/synth_log2f.py) and checked by the kernel (`L2Inst` in `Mathri/Log2/F32/Kernel.lean`, with the obligations in `Mathri/Log2/F32/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The kernel's error (`l2Ker_spec`) is

* `|y - log2 x| ≤ 7·2^-53·|log2 x| + 8η` when `|x - 1| < 1/32`, where the rounding of `w·P(w)` dominates `log2 x`;
* `|y - log2 x| ≤ 1.75·2^-53·|log2 x| + 8η` otherwise, where `|log2 x| ≥ 1/32`.

`η = 2^-1075` covers the subnormal binary64 results of the polynomial. A binary32 `x ≠ 1` is at least 2<sup>-24</sup> from 1, so `|log2 x| ≥ 2^-25` and the `8η` fits in the relative bound; at `x = 1` the kernel gives a value within `8η` of 0, which rounds to `+0`.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

That is `mathri_log2f_cr`'s program, with the hard cases of its TMD axiom, of which there are none, as exceptions. It uses no FMA, so it is its own FMA-free program and gives the same bits on every target.

### The faithful program

`mathri_log2f_p0` needs far less: a faithful result only needs the kernel within about 2<sup>-26</sup> of `log2 x`, relatively. It keeps the reduction, the tables and the shell, and replaces the tail by a polynomial of degree 3 (`Mathri/Log2/F32/P0/Fn.lean`):

    y  = (k + Lh[j]) + fma(w, fma(w, fma(w, Q3, Q2), Q1), Ll[j])

The tail is a parameter of the kernel (`l2KerG`), and its proof (`l2KerG_spec` in `Mathri/Log2/F32/Kernel.lean`) takes the tail's obligation `L2TailOK tl A`: a value `p` within `A·|w| + 2η` of `log2(1 + w)`, and the result within one rounding of `p + Ll`. The kernel is then within `(2.7·2^-53 + 1.1·A)·|log2 x| + 8η` near 1 and `(1.2·2^-53 + A/8)·|log2 x| + 8η` elsewhere.

`Q1..Q3` are fitted by [`tools/synth_log2f.py`](../tools/synth_log2f.py) by least squares at 64 Chebyshev nodes of `|w| ≤ 1/256`. `L2QInst.approx` checks with `interval` that they are within `3/4·2^-27` of the Taylor polynomial of degree 7 of `log2(1 + w)/w` (whose own remainder is below 2<sup>-55</sup>); with the three roundings the tail meets `A = 2^-27` (`l2qTail_ok`), the kernel is within `0.6·2^-26·|log2 x| + 8η` (`l2qKer_spec`), and the function is faithful with no axiom (`l2qFn_faithful`). The largest error over all 2<sup>32</sup> words is 0.581 ulp.

The program uses FMA. Its FMA-free variant (`Mathri/Log2/F32/P0/NoFma.lean`) evaluates `w·(Q1 + w·(Q2 + w·Q3)) + Ll` with separate roundings, which meet the same `A` (`l2nTail_ok`), so the variant is faithful with the same proof of the kernel.

Without FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_log2f_p0` | 11.7 / 1.7 |
| `mathri_log2f_p0_x4` | 15.1 / 1.0 |
| `mathri_log2f_p0_x8` | 21.0 / 1.1 |
| `mathri_log2f_p0_x16` | 23.6 / 1.0 |

## Correct rounding

`mathri_log2f_cr` rests on `Mathri.TMD.log2f_tmd` in [`Mathri/Log2/F32/CR/TMD.lean`](../Mathri/Log2/F32/CR/TMD.lean): the margin `8·2^-53·|log2 x|` when `|x - 1| < 1/32` and `2·2^-53·|log2 x|` otherwise around every positive finite binary32 `x` was decided with MPFR by [`tools/tmd_log2f.c`](../tools/tmd_log2f.c), which finds no hard case (`log2 x` is exact only at powers of two, and those are far from every rounding boundary). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.
