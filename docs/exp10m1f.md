# `mathri_exp10m1f_*`: binary32 `10^x - 1`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. The system libm has no `exp10m1f`. The programs use no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_exp10m1f_cr` | 62.2 / 8.4<br>(62.1 / 8.4) | 62.2 / 8.4<br>(62.0 / 8.4) | 62.1 / 8.4<br>(62.2 / 8.4) | 62.2 / 8.4<br>(62.2 / 8.4) |
| `mathri_exp10m1f_cr_x4` | 83.5 / 10.6<br>(84.0 / 10.6) | 83.5 / 10.6<br>(83.0 / 10.6) | 83.3 / 10.7<br>(83.4 / 10.7) | 83.0 / 10.7<br>(84.0 / 10.7) |
| `mathri_exp10m1f_cr_x8` | 125 / 10.3<br>(125 / 10.3) | 125 / 10.3<br>(125 / 10.3) | 125 / 10.3<br>(125 / 10.4) | 125 / 10.3<br>(125 / 10.4) |
| `mathri_exp10m1f_cr_x16` | 198 / 10.1<br>(199 / 10.2) | 198 / 10.2<br>(197 / 10.2) | 198 / 10.3<br>(197 / 10.2) | 199 / 10.2<br>(197 / 10.2) |
| `mathri_exp10m1f_p0` | 61.8 / 9.1<br>(61.8 / 9.1) | 73.8 / 9.9<br>(73.7 / 9.9) | 73.8 / 9.9<br>(73.6 / 9.9) | 73.8 / 9.9<br>(73.6 / 9.9) |
| `mathri_exp10m1f_p0_x4` | 82.0 / 10.3<br>(81.9 / 10.4) | 95.1 / 13.0<br>(94.6 / 13.0) | 94.6 / 13.1<br>(94.8 / 13.0) | 94.7 / 13.0<br>(94.7 / 13.0) |
| `mathri_exp10m1f_p0_x8` | 117 / 9.8<br>(118 / 9.8) | 141 / 12.3<br>(141 / 12.3) | 141 / 12.4<br>(140 / 12.3) | 141 / 12.3<br>(141 / 12.3) |
| `mathri_exp10m1f_p0_x16` | 192 / 10.3<br>(189 / 10.2) | 221 / 12.3<br>(222 / 12.3) | 220 / 12.3<br>(221 / 12.3) | 220 / 12.3<br>(222 / 12.3) |

`mathri_exp10m1f_cr` is as fast as the `p0` program in round-to-nearest and faster in the other modes: `p0` pays for the test of the rounding mode and the rounding on the words, `cr` only for one hash lookup.

## Programs

Both programs evaluate `10^x - 1` in binary64 and round once to binary32 (`Mathri/Exp10m1/F32/Fn.lean`), with one kernel (`x1KerM`) of two paths:

    |x| < 2^-6:   y = x·LH + x·S(x)                          x·LH exact: LH has 29 significant bits
                  S(x) = s0 + s1·x + … + s7·x^7               s0 = RN(log 10 - LH) > 0
    otherwise:    t = x·IH                                    exact: IH has 29 significant bits
                  s = t + 1.5·2^46;  k = round(64t)           s - 1.5·2^46 = k/64
                  r = (t - (s - 1.5·2^46)) + x·IL             the first term exact, |r| ≤ 1/63
                  te = TH[k mod 64]·2^⌊k/64⌋
                  y = (te - 1) + te·(r·Q(r) + TL[k mod 64])    Q of degree 5

`LH` is `log 10` truncated to 27 fractional bits, so `x·LH` is exact and of the sign of `x`; with `s0 > 0`, `±0` give `±0` in every rounding mode. `s1 … s7` are the Chebyshev interpolant of `((10^z - 1)/z - log 10)/z` on `|z| ≤ 2^-6` (degree 6), `Q` that of `(2^r - 1)/r` on `|r| ≤ 1/63` (degree 5), each coefficient rounded to binary64. `IH + IL` is `log2 10`: `IH` rounded to 27 fractional bits, `IL` the binary64 value nearest to the rest, within `2^-80` of it. `TH` is the table `T0h` of the binary64 `exp2` ([exp2.md](exp2.md), `Mathri.Exp2.F64.Data`), and `TL[j]` the binary64 value nearest to `T0l[j]/T0h[j]`, so `TH[j]·(1 + TL[j])` is within `2^-104` of `T0h[j] + T0l[j] ≈ 2^(j/64)`. All come from [`tools/synth_exp10m1f.py`](../tools/synth_exp10m1f.py) (`Mathri/Exp10m1/F32/Data.lean`).

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode (`Mathri.F64.addM_err`, `mulM_err`):

- the small path is within `2^-51·|10^x - 1|` (`x1Small_spec`, `Mathri/Exp10m1/F32/Small.lean`): `x·(LH + S(x))` is within `2^-57·|x|` of `10^x - 1` by `interval`, against `|10^x - 1| ≥ 2|x|`;
- the table path within `2^-49·|10^x - 1|` (`x1Core_spec`, `Mathri/Exp10m1/F32/Core.lean` and `CoreErr.lean`), where `|x| ≥ 2^-6` keeps `|10^x - 1| ≥ 1/32`, so the rounding errors of `te - 1` and of the sum, relative to `te`, stay small against `10^x - 1`. The reduction (`x1RedM_spec`, `Red.lean`) gives `|r - (x·log2 10 - k/64)| ≤ 2^-52·|r| + 2^-70`.

`x1Ker_spec` (`Kernel.lean`) puts both together: `|y - (10^x - 1)| ≤ b(x)·|10^x - 1|`, `b(x) = 2^-51` for `|x| < 2^-6`, `2^-49` otherwise, for `x ≠ 0` and `-8 ≤ x < 0x1.344136p5`.

The ends: `x ≥ 0x1.344136p5` (the least binary32 with `10^x - 1 ≥ 2^128`) and `+∞` give `+∞` (`p0`), or `2^200` rounded in the caller's mode (`cr`, which raises overflow and gives the largest finite value in round-down and toward zero); `x < -8`, where `10^x - 1` lies in `(-1, -1 + 2^-25)`, gives `-1` (`p0`) or `-(1 - 2^-40)` rounded in the caller's mode (`cr`); `-∞` gives `-1`, NaN NaN. Below `0x1.344136p5`, `10^x - 1 ≤ 2^128·(1 - 2^-21)` (`x1_below`, `Range.lean`), so the kernel never overflows the binary32 range.

The program has no FMA: the same program serves the ladder with FMA and the FMA-free one.

## `p0`

The `p0` program is the kernel with the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, the rounding on the words in the other modes, as in `mathri_expf_p0`, [expf.md](expf.md#directed-rounding-modes)): faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Exp10m1.F32.P0.Gen.any`; `x1P0Fn_spec` in `Mathri/Exp10m1/F32/P0/Spec.lean`). It serves no public name: `mathri_exp10m1f_cr` is as fast in round-to-nearest and faster in the other modes, so `mathri_exp10m1f_p0` … `_p22` and their SPMD versions run `cr` (`Mathri.Registry.exp10m1f`).

## Correct rounding

`mathri_exp10m1f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_expf_cr` ([expf.md](expf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the kernel lies within `b(x)·|10^x - 1|` of `10^x - 1`, and the axiom says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `10^x - 1` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at the listed inputs, which are exceptions returning a binary64 inside their cell. At the integers `1 … 7`, `10^x - 1` is a binary32, and the program returns it exactly (exceptions too). The exceptions are read through a perfect hash of their words (`tools/exhash.py`).

`Mathri.Exp10m1.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`Exp10m1Spec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`x1Spec32CR_of_RM`), and `Gen.isRound` states the directed modes as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.exp10m1f_cell`.

### The axiom

`Mathri.TMD.exp10m1f_cell` ([`Mathri/Exp10m1/F32/CR/TMD.lean`](../Mathri/Exp10m1/F32/CR/TMD.lean)): every finite binary32 `x ≠ 0` in `[-8, 0x1.344136p5)` but `1 … 7` has `10^x - 1 ± b(x)·|10^x - 1|` inside one cell of the 25-bit grid, but the inputs it lists with the cell of `|10^x - 1|`, as [`tools/tmd_exp10m1f_cell.c`](../tools/tmd_exp10m1f_cell.c) `49 51` decided with MPFR. The tool encloses `10^x - 1` as `expm1(x·log 10)` with `log 10` at 192 bits and `expm1` rounded outward at 160 bits (MPFR's `exp10m1` was about ten times slower).

The scan lists 26 inputs: 8 positive (from `0x1.72b5bp-44` up to `0x1.16bebap5`) and 18 negative, among them `-0x1.2a33bcp-52` and `-0x1.2a33bcp-51`, where `10^x - 1 ≈ x·log 10` repeats its pattern from one binade to the next. With the integers `1 … 7` the program has 33 exceptions (perfect hash of 6 bits). The scan took about an hour on a loaded 10-core M4 (about 1.5 µs per input).

### The modules

Under [`Mathri/Exp10m1/`](../Mathri/Exp10m1):

- `Spec`, `Promise`: the promises (`Exp10m1Spec32`, `Exp10m1Spec32CR`, `Exp10m1Spec32RM`) and the family.
- `Real`: `10^x`, `log 10` to 256 bits, and the lower bounds of `|10^x - 1|`. `Horner`: Horner's scheme in binary64 in any mode, against its real value (a candidate for `Mathri.F64`).
- `F32/Fn`: the programs as MathriIR and their models; `F32/Data` (generated) the words.
- `F32/Poly`, `Small`, `Red`, `CoreErr`, `Core`, `Kernel`: the kernel's error; `F32/Range`: the ends.
- `F32/Cert` (generated by [`tools/gen_exp10m1f.py`](../tools/gen_exp10m1f.py)): the data checked, the polynomials by `interval`.
- `F32/CR/TMD`, `CR/Spec`, `CR/Shell`, `CR/Gen` (generated): `mathri_exp10m1f_cr`; `F32/P0/Spec`, `P0/Gen`: the `p0` program.

To rerun the generators: `.venv/bin/python tools/synth_exp10m1f.py` (the words), `.venv/bin/python tools/gen_exp10m1f.py cert cr` (the checks, the exceptions and their hash, from the list of `CR/TMD.lean`).

## Tests

The C printed from both programs (scalar and `_x4`, `_x8`, `_x16`) was tested outside `tools/check_c.py`, which does not know the function yet, on all 2<sup>32</sup> input words in round-to-nearest, down, up and toward zero, against CORE-MATH's `cr_exp10m1f` (MPFR on a mismatch): `mathri_exp10m1f_cr` bit-exact, 0 differences in each mode; `mathri_exp10m1f_p0` faithful (one of the two directed roundings of `10^x - 1`), 0 failures in each mode; every SPMD lane equal to the scalar function in each mode. The flags of the scalar `mathri_exp10m1f_cr` in the four modes follow Annex F on every word: no invalid but for signaling NaNs (unspecified), no divide-by-zero, overflow exactly for finite `x ≥ 0x1.344136p5`, underflow wherever the result is nonzero and below `2^-126`. The code has no FMA: built with `-DMATHRI_NO_FMA` it is the same machine code.
