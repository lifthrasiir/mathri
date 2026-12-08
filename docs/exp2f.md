# `mathri_exp2f_*`: binary32 base-2 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `exp2f` | 7.9 / 1.1 |
| `mathri_exp2f_cr` | 12.5 / 2.3 |
| `mathri_exp2f_cr_x4` | 17.9 / 1.8 |
| `mathri_exp2f_cr_x8` | 28.2 / 1.8 |
| `mathri_exp2f_cr_x16` | 37.4 / 1.9 |
| `mathri_exp2f_p0` | 11.9 / 2.0 |
| `mathri_exp2f_p0_x4` | 13.3 / 1.1 |
| `mathri_exp2f_p0_x8` | 21.2 / 1.1 |
| `mathri_exp2f_p0_x16` | 25.4 / 1.1 |
| `mathri_exp2f_p1` | 8.2 / 0.98 |
| `mathri_exp2f_p1_x4` | 8.5 / 0.37 |
| `mathri_exp2f_p1_x8` | 14.2 / 0.43 |
| `mathri_exp2f_p1_x16` | 14.9 / 0.39 |

The six exceptions of `mathri_exp2f_cr` are printed as nested selects, which is what its vector versions pay over `mathri_exp2f_p0`.

## Programs

`mathri_exp2f_*` evaluate `2^x` in binary64 and round once to binary32 (`Mathri/Exp2/F32/Fn.lean`):

    s  = x + 1.5·2^46;  r = x - (s - 1.5·2^46)       k = round(64x), r = x - k/64 exactly, |r| ≤ 1/128
    te = T[k mod 64]·2^⌊k/64⌋                         exact: the power of two is built from the word of s
    q  = r·(C1 + r·(C2 + r·(C3 + r·(C4 + r·C5))))     ≈ 2^r - 1
    y  = te + te·q

`T[j]` is the binary64 value nearest to 2<sup>j/64</sup> and `Cᵢ` the one nearest to (ln 2)<sup>i</sup>/i!; both are produced by [`tools/synth_exp2f.py`](../tools/synth_exp2f.py) and checked by the kernel (`E2Inst` in `Mathri/Exp2/F32/Kernel.lean`: the table against 64th powers, the coefficients by a rational bound over the 128-bit enclosure of ln 2). Every 2<sup>x</sup> of the range is a normal binary64, so the kernel's error is relative: `|y - 2^x| ≤ 3·2^-53·2^x` (`e2Ker_spec`).

Outside the kernel's range the results are fixed: `x ≥ 128` and `+∞` give `+∞`, `x ≤ -150` and `-∞` give `+0` (2<sup>-150</sup> is the tie between `+0` and the least subnormal, and rounds to the even `+0`), NaN gives NaN.

So `mathri_exp2f_p0` is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_exp2f_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program and gives the same bits on every target.

## `p1` in binary32

`mathri_exp2f_p1` computes in binary32 with FMA where `|x| < 126`, and is `mathri_exp2f_p0` elsewhere (`Mathri/Exp2/F32/P1/Fn.lean`):

    t = x + 1.5·2^23;  r = x - (t - 1.5·2^23)       k = round(x) in the word of t, r = x - k exactly, |r| ≤ 1/2
    p = fma(r, fma(r, … fma(r, c6, c5) …, c1), 1)    ≈ 2^r, Horner
    s = ofBits((bits(t) + 127 - bits(1.5·2^23)) << 23)   = 2^k, -126 ≤ k ≤ 126
    y = p·s                                          exact: a normal result

The coefficients are a relative least-squares fit by [`tools/synth_exp2f32.py`](../tools/synth_exp2f32.py), which also writes their certificate (`Mathri/Exp2/F32/P1/Cert.lean`): with the rounding of each Horner step, `p` is within 1.79·2<sup>-24</sup>·2<sup>r</sup> of 2<sup>r</sup> for `|r| ≤ 1/2`, checked by `interval` against the Taylor series of `exp(r·log 2)` to degree 9 and Mathlib's bound on its tail. The product is exact, as `p ≥ 1` at `k = -126` (`x > -126` is a multiple of 2<sup>-17</sup>). So the fast path is within 1.79 ulp of 2<sup>x</sup>: `p1`. The exhaustive test finds at most 0.948 ulp.

It uses FMA, and has no FMA-free variant yet: without `MATHRI_FMA` it is not compiled.

## Correct rounding

`mathri_exp2f_cr` rests on `Mathri.TMD.exp2f_tmd` in [`Mathri/Exp2/F32/CR/TMD.lean`](../Mathri/Exp2/F32/CR/TMD.lean): its 6 hard inputs and the margin `3·2^-53·2^x` around every other input in `(-150, 128)` were decided for all binary32 inputs with MPFR by [`tools/tmd_exp2f.c`](../tools/tmd_exp2f.c). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.
