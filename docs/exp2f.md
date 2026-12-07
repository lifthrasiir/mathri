# `mathri_exp2f_*`: binary32 base-2 exponential

Timings on the M4 are yet to be measured. On a Zen 5 (latency / throughput, `|x| ≤ π/2`):

| | scalar | `_x4` | `_x8` | `_x16` |
|-|-|-|-|-|
| `mathri_exp2f_p0` | 9.8 / 1.6 ns | 13.6 / 0.91 ns | 16.6 / 0.63 ns | 20.7 / 0.55 ns |
| `mathri_exp2f_cr` | 9.7 / 1.7 ns | 16.4 / 1.9 ns | 20.0 / 1.0 ns | 24.5 / 0.86 ns |
| mingw-w64 libm `exp2f` | 25.2 / 6.9 ns | | | |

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

## Correct rounding

`mathri_exp2f_cr` rests on `Mathri.TMD.exp2f_tmd` in [`Mathri/Exp2/F32/CR/TMD.lean`](../Mathri/Exp2/F32/CR/TMD.lean): its 6 hard inputs and the margin `3·2^-53·2^x` around every other input in `(-150, 128)` were decided for all binary32 inputs with MPFR by [`tools/tmd_exp2f.c`](../tools/tmd_exp2f.c). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.
