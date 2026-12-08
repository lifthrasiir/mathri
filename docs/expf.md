# `mathri_expf_*`: binary32 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `expf` | 8.1 / 1.1 |
| `mathri_expf_cr` | 12.7 / 2.7 |
| `mathri_expf_cr_x4` | 16.7 / 1.5 |
| `mathri_expf_cr_x8` | 25.8 / 1.5 |
| `mathri_expf_cr_x16` | 32.2 / 1.6 |
| `mathri_expf_p0` | 13.0 / 2.2 |
| `mathri_expf_p0_x4` | 15.7 / 1.2 |
| `mathri_expf_p0_x8` | 22.2 / 1.2 |
| `mathri_expf_p0_x16` | 26.7 / 1.2 |

Against `mathri_exp2f_*` the reduction costs two multiplications and an addition more; the two exceptions of `mathri_expf_cr` are nested selects in its vector versions.

## Programs

`mathri_expf_*` evaluate `e^x` as `2^(x/log 2)` in binary64 and round once to binary32 (`Mathri/Exp/F32/Fn.lean`). The reduction is new; the rest is the binary32 `exp2`'s core ([exp2f.md](exp2f.md), `e2CoreF`), with the same table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/127
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is 1/log 2: `IH` rounded to 28 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of 1/log 2. Both come from [`tools/synth_expf.py`](../tools/synth_expf.py) and are checked by the kernel against both ends of the 128-bit enclosure of log 2 (`EfRedInst` in `Mathri/Exp/F32/Red.lean`). With `|x| ≤ 105`, `r` is within 2<sup>-59</sup> of `x/log 2 - k/64` (`ef_red`), which moves the core's result by a factor within 1.4·2<sup>-59</sup> of 1, so `|y - e^x| ≤ 13·2^-55·e^x` (`efKer_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.62e43p6` (the least binary32 above 128·log 2) and `+∞` give `+∞`; `x < -0x1.9fe368p6` (the binary32 values at or below −150·log 2) and `-∞` give `+0`; NaN gives NaN.

So `mathri_expf_p0` is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_expf_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program and gives the same bits on every target.

## Correct rounding

`mathri_expf_cr` rests on `Mathri.TMD.expf_tmd` in [`Mathri/Exp/F32/CR/TMD.lean`](../Mathri/Exp/F32/CR/TMD.lean): its 2 hard inputs and the margin `13·2^-55·e^x` around every other input in `(-150·log 2, 128·log 2)` were decided for all binary32 inputs with MPFR by [`tools/tmd_expf.c`](../tools/tmd_expf.c). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.
