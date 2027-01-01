# `mathri_erf_*`: binary64 `erf`

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude. The program uses no FMA: the FMA-free build runs the same code.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erf.ryzen-9700x.svg" alt="erf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erf.apple-m4.svg" alt="erf on Apple M4" width="49%"></a>
</p>

The timings of `mathri_erf_cr` come from a later run than the others. Some single runs of its throughput were up to twice the minimum; these are the minimum. It runs `p0`'s kernel, then Ziv's test, and calls the accurate path where the test fails.

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `erf`: [`erf_tmd`](../Mathri/Erf/F64/CR/TMD.lean#L47)

## Programs

`mathri_erf_p0` (`Mathri/Erf/F64/Fn.lean`, `Mathri.Erf.e64IR`) has four paths on `a = |x|`, read off the word of `x`:

    a < 2^-30:          the integer path                       erf x = 2/√π·x (1 + O(x²))
    2^-30 ≤ a < 1/16:   w = x·x,  y = c1·x + x·R(w)            c1 = c1h + c1l, R of degree 6
    1/16 ≤ a < 95/16:   i = ⌊16a⌋                              (mantissa + 2^52) >> (1071 - exponent)
                        z = a - (2i + 1)/32                    exact, |z| ≤ 1/32
                        y = c0 + c1·z + z·Q_i(z)               c0 = c0h + c0l, c1 = c1h + c1l, Q_i of degree 8
    95/16 ≤ a:          ±1

The last two paths give `y` as a double-double `s + l`, by the shared head `Mathri.F64.hddM` (`Mathri/F64/HornerDD.lean`): `z` is split into `zh` (its upper 26 bits) and `z - zh`, so that `zh·c1h` is exact for the 27-bit `c1h`; `s = c0h + zh·c1h` and its error recovered as `(c0h - s) + zh·c1h`; the rest, `c0l + (z - zh)·c1h + z·(c1l + z·Q_i(z))`, goes into `l`. This program uses no FMA (with FMA, see [below](#with-fma)), and every operation rounds in the caller's mode. The last step is the only one that depends on the mode:

- in round-to-nearest, `s + l`;
- outside it (`mathri_erf_p0_any`, run by `MATHRI_RM_ALT64` on every finite input with no change of mode, `Mathri.Erf.F64.P0.Gen.alt`), `Mathri.F64.fixDD`: `y = s + l`, `e = (s - y) + l`, `y + (e + e)`, faithful when `s + l` is within `(2^-54 - 2^-60)·|v|` of `v` (`fixDD_faithful`).

The integer path computes `T ≈ m·C/2^53` for the significand `m` of `x` and `C = 2/√π·2^63` rounded to nearest, in four 26 × 32-bit products, and rounds `T/2^(10 + j)` (`j = 1` when `T ≥ 2^63`) to nearest as the significand of the result, with `x`'s sign and exponent: the same in every mode (`Mathri.Erf.e64Tiny_spec`, `Mathri/Erf/F64/Tiny.lean`, from `|erf a - 2/√π·a| ≤ a·2^-61` for `a ≤ 2^-30`). Zero and subnormals take it too, and `±0` gives `±0`.

## Proof

`Mathri.Erf.e64Ker_spec` (`Mathri/Erf/F64/Kernel.lean`) gives, in every mode, for finite `2^-30 ≤ |x| < 95/16`: `s` and `l` finite, `|s + l - erf x| ≤ (2^-54 - 2^-60)·|erf x|`, `|l| ≤ |s|/4` and `2^-1000 ≤ |s| ≤ 2^1000`:

- `hddM_spec` and `hddM_spec0` bound the head's error in any mode in terms of bounds on `|c0h|`, `|c0l|`, `|c1h|`, `|z|`, the tail `r` and its error (`Mathri.F64.rm_add`, `rm_mul`: `2u|v| + 2η` per operation; exact sums and products where the operands are on a common grid);
- the tail `c1l + z·Q_i(z)` (`Mathri.Erf.tail_spec`, `Mathri/Erf/F64/Poly.lean`) by `Mathri.Exp10m1.hornerM_err`;
- the cells (`ECell64.ok_spec`): `c0 + c1·z + z·Q_i(z)` against `erf (c_i + z)` by the certificates of the binary32 `erf` (`Mathri.Erf.abs_sub_erf_le_cellErr`, `Mathri/Real/Erf.lean`), Taylor degree `M = 12` of the integrand, `m = 4` pieces; the worst cell, `i = 1`, at `2^-58.5` relatively, the others down to `2^-80`;
- the small path (`small64_spec`): `erf x/x` against `c1 + w·R(w)` by the alternating series (`abs_sub_erf_div_le`), `2^-58.7` relatively.

All coefficients and centers, and the parameters of the checks, come from [`tools/gen/erf/gen_erf64.py`](../tools/gen/erf/gen_erf64.py) (`Mathri/Erf/F64/Data.lean`); the kernel checks the 94 cells (`decide +kernel`, `Mathri/Erf/F64/Cert/Cells<k>.lean`, 4 cells each) and the small path (`Mathri/Erf/F64/Cert.lean`), and that the tables read at `i` give cell `i`'s words.

From `95/16` on, `1 - 2^-54 < erf |x| < 1` (`Mathri.Erf.erf_big64`, `Mathri/Erf/F64/Range.lean`, from `erfc x ≤ e^(-x²)/(x√π)`), so `±1` is within an ulp. `±∞` give `±1`, NaN gives NaN.

`Mathri/Erf/F64/P0/Spec.lean` puts it together: `e64_rn_spec` (round-to-nearest, `Mathri.F64.faithful`: `|s + l - erf x| ≤ ulp/2`), `e64_dir_spec` (the directed modes, `fixDD_faithful`, with `|erf x| ≥ erf 2^-30 ≥ 2^-1000`), and `erf_alt64_spec` (`ErfSpec64 … 0` for `runAlt64` in every mode of C).

## `mathri_erf_p4`

Within `2^4` ulp of `erf x` on every finite input, in every rounding mode: the same program in all of them (`mathri_erf_p4` for round-to-nearest, `mathri_erf_p4_any` for `MATHRI_RM_ALT64`; `Mathri.Erf.F64.P4.Gen`, `Mathri.Erf.F64.P4.GenFma`). It is `erf_p0` with the cells of `1/16 ≤ a < 95/16` replaced (`Mathri/Erf/F64/P4/Fn.lean`, `Mathri.Erf.e64QFn`): no double-double, one rounding polynomial in doubles,

    z = a - (2i + 1)/32,   z4 = (z·z)·(z·z)
    lo = c1 + z·(c2 + z·(c3 + z·c4)),   hi = c5 + z·(c6 + z·(c7 + z·c8))
    y = z·(z4·hi + lo) + c0,   c0 = erf((2i + 1)/32) rounded to double

with `x`'s sign, and `s + l` last as `(y, ±0)`. The tiny path and the small path (`a < 1/16`) are `erf_p0`'s, `s + l` rounded in the mode. With FMA (`GenFma`) each `u·v + w` is one `fma` (`Mathri.Exp10m1.hornerFM`), without (`Gen`) a product and a sum: the same coefficients, two proofs by one parameter (`nf`) of `Mathri.Erf.maM`.

The error in every mode (`Mathri/Erf/F64/P4/Poly.lean`, `e64QEval_spec`): `2^-52` per operation (`Mathri.F64.rm_mul`, `rm_add`, `rm_fma`), `|c_k| ≤ 8` and `|z| ≤ 1/32` bound the Horner errors (`hornerBE_le`), `z4` carries `z4_spec`, and the cell's check (`ECellQ.ok`, `Mathri/Erf/F64/P4/Cell.lean`) adds this to `erfCellErr` (Taylor `M = 8`, a few pieces): at most `2^-49` relatively on every cell (the worst, `i = 1`, `2^-49.15`), i.e. `2^4` ulp. [`tools/gen/erf/gen_erf64q.py`](../tools/gen/erf/gen_erf64q.py) writes the coefficients (`Data.lean`) and the checks (`Cert/Cells<k>.lean`, `decide +kernel`). `Mathri/Erf/F64/P4/Spec.lean` puts it together (`e64Q_spec`, `erfQ_alt64_spec`); `Pair.lean` gives the kernel as a pair `(s, l)` for `erfc_p5`.

## `mathri_erf_cr`

`mathri_erf_cr` (`Mathri/Erf/F64/CR/Fn.lean`, `Mathri.Erf.ecrIR`) is correctly rounded in every rounding mode, on the axiom `Mathri.TMD.erf_tmd` (`Mathri/Erf/F64/CR/TMD.lean`). It runs in the caller's mode and is printed without the rounding-mode guard (`crModes64`; the FMA variant below as well). This program uses no FMA. On `a = |x|`:

    x = ±0:              x
    0 < a < 2^-30:       the accurate path; underflow is raised on a subnormal result
    2^-30 ≤ a < 95/16:   the kernel of mathri_erf_p0 gives s + l; Ziv's test:
                           lb = s + (l - e),  ub = s + (l + e)   (rounded in the caller's mode)
                           lb when lb = ub, else the accurate path
    95/16 ≤ a:           ±1 ∓ 2^-60 rounded in the caller's mode
    ±∞ → ±1, NaN → NaN

The bound `e` of Ziv's test is a table word `zE[i]` per cell (`i = ⌊16a⌋`) and `fl(a·Ks)` on the small path, each the least 8-bit binary64 past `ET + L/2^52 + 2^-1074` over `1 - 2^-52`, where `ET` bounds the kernel's error on the cell (`Mathri.Erf.e64KerET`, from the cell checks of `erf_p0`, `2^-60.6` to `2^-82.5`; `a·2^-58.56` on the small path) and `L` bounds `|l|` (`2^-11` on the cells, `a/2^7` on the small path). When the two ends agree, `erf x` rounded lies between them (`Mathri.Erf.ziv_spec`).

The accurate path is the cold C function `erf_accurate`, straight-line 64-bit integer code (`Mathri/Erf/F64/CR/Acc.lean`, the word programs `gSmall` and `gCell` of `LinSmall.lean` and `LinCell.lean`):

- `a < 1/16`: `erf(a)/a·2^127` by the series `Σ C_k·a^(2k)` (12 terms) in 128-bit fixed point, times the significand of `a`;
- `1/16 ≤ a < 95/16`: on the cell `[i/16, (i + 1)/16)`, a polynomial `P_i` of degree 18 in `v = a - i/16`, coefficients signed multiples of `2^-126`, by Horner's scheme in 128-bit two's complement; `P_i` is within `2^-127` of `erf` on the cell (checked by the kernel: `Mathri.Erf.ACell64.ok`, the enclosures of `Mathri/Real/ErfK.lean`).

Both give the index `n` of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) holding `|erf x|`, or `0` when the value is too close to a point of the grid to decide; `0` reaches a `fail` node. Otherwise the output word is `n/2`, moved up or not by the caller's mode, read from two probes `1 ± 2^-60` (`Mathri.Erf.eaOutW`), with `x`'s sign.

### Proof

`Mathri/Erf/F64/CR/Spec.lean`: `ecr_round` (in every mode, on a finite nonzero `x`, `erf x` rounded in the mode), `ecr_isRound` (the directed modes, for `crModes64`), `ecr_spec` (round-to-nearest, `ErfSpec64CR`) and `ecr_noFail` (no run fails):

- the accurate path: by the axiom, `|erf x|` is more than `2^-119·|erf x|` from every point of the grid, so the word programs decide its cell (`ea_cell`), with `n ≥ 2`, and the output rounds it (`Mathri.Erf.eaOut_round`, `acc_round`);
- Ziv's test (`fast_round`): `Mathri.Erf.e64Ker_specLE` bounds the kernel's error by `ET` and `|l|` by `L`; the certificates `FastCert` check `zE` and `Ks` against them;
- from `95/16`, `1 - 2^-54 < |erf x| < 1` (`Mathri.Erf.erf_big64`): `±(1 - 2^-60)` rounds as `erf x` in every mode (`big_round`);
- `ecr_noFail`: a run fails only where the accurate path finds `n = 0` (`Mathri.Erf.ecrFn_fails`), which `ea_cell` excludes.

The axiom: for finite `x` with `0 < |x| < 6`, no point of the grid lies within `2^-119·|erf x|` of `|erf x|`. It rests on CORE-MATH's list of hard cases (`erf.wc`, BaCSeL, 43 bits); `tools/tmd/tmd_erf64.c` recomputes them with MPFR: the closest are `0x1.51f3182edb17ap-36`, at `2^-114.22·|erf x|` from a midpoint, 4.8 bits clear of the bound, and `0x1.8430fefa15ceap-54`, at `2^-110.78·|erf x|` from a binary64.

Data and certificates come from [`tools/gen/erf/gen_erf64cr.py`](../tools/gen/erf/gen_erf64cr.py): `AccData.lean` (the 94 cells × 19 coefficients, the small path's 12), `AccCert/Cells<k>.lean` (one cell each, about 14 s of kernel time per module, 22 minutes in all), `FastData.lean` and `FastCert/Part<k>.lean` (`--fast`: 12 cells each, about 19 s per module).

## With FMA

With FMA, `mathri_erf_p0` and `mathri_erf_cr` run variants (`Mathri.Erf.F64.P0.GenFma`, `Mathri.Erf.F64.CR.GenFma`; the kernel in `Mathri/Erf/F64/Fma/`) with the same promises, the same certificates and the same axiom. The head of a cell computes `p1 = z·c1h` and its error `pe = fma(z, c1h, -p1)` exactly (`Mathri.Erf.hddF`, `twoProd400`) instead of splitting `z`, and the tail `c1l + z·Q_i(z)` takes one `fma` per Horner step (`Mathri.Exp10m1.hornerFM`), within the bound of the two-rounding scheme (`hornerFM_err`). The small path's head has `c0 = 0` (`hddF_spec0`). `mathri_erf_p0_any` (`Mathri.Erf.F64.P0.GenFma.alt`) runs the FMA kernel too. The accurate path, the tiny path and the rounding test are those of the FMA-free program; on the M4 the latency drops by 14–18% (scalar and `_x2`).

## The first stage of `_cr`

The tiny and the huge inputs of `_cr` with FMA take a rounding test on `c·x` or a constant result, chosen by selects, in front of the slow path ([optimizing.md](optimizing.md#inputs-of-every-magnitude), `Mathri/Erf/F64/CR/Trivial.lean`, `QuickInst.lean`).

`mathri_erf_cr` in round-to-nearest first tries one table row and a rounding test, for `2^-30 ≤ a = |x| < 95.5/16` (`Mathri.Erf.F64.CR.Row.Gen` with FMA, written by [`tools/gen/erf/gen_erf_row.py`](../tools/gen/erf/gen_erf_row.py)):

    s = a + 1.5·2^48,  j = the low half of the word of s      the cell centred on j/16, j < 96
    z = a - (s - 1.5·2^48)                                    exact, |z| ≤ 1/32
    p + pe = z·c1h,  s + e = h0 + p                           exact (h0 + h1 ≈ erf (j/16), c1h + c1l ≈ its derivative)
    l = z²·q(z) + (e + (pe + (z·c1l + h1)))                   q of degree 7
    y = s + l,  returned with the sign of x if fma(l - (y - s), C[j], y) = y

A row has 16 words, `C[j]` among them. An input that the test rejects and every input outside the range run the program above, the first as a cold function (`erf_cr_slow`), the others as `erf_cr_far` (with FMA, the work version `mathri_erf_cr_all`). The other modes have a [program of their own](#the-directed-modes-of-_cr) with FMA (`erf_cr_dir`), and without it run the program above. The certified constants reject 0.19% of the inputs on average over the 96 cells.

Without FMA (`Mathri.Erf.F64.CR.Row.NoFma`) the same table serves: each `fma` is a product and a sum, but for `pe`, which is Dekker's product (`Mathri.F64.dkP`, `Mathri.Erf.rowOpsN`), and the rounding test accepts `y` when `(l - (y - s))·C[j] + y = y`. The certificates bound the rounding errors of both forms, and `C[j]` allows for the larger (`Mathri.Erf.rowKerOK2`).

What the test accepts is proved to be `erf x` rounded without any axiom (`Mathri.Erf.erfRow_acc`); `Mathri.TMD.erf_tmd` stays necessary for the rejected inputs. For each row the kernel of Lean checks

- the rounding errors of `l`, by the interval analysis of [`Mathri/IR/SL/`](../Mathri/IR/SL) (`Mathri.Erf.rowKerOK2`);
- the polynomial against a Taylor polynomial of `erf` around `j/16` (`Mathri.Erf.polyOK`), by Chebyshev coefficients;
- that `C[j]` is large enough for the sum of both (`Mathri.Erf.rowOK`, `Mathri.Erf.RowVal.round`).

The row at zero has `h0 = h1 = 0` and an odd polynomial, and the same three checks relative to `|z|` (`Mathri.Erf.zeroOK`).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erf` | 69.8 / 25.8 | 68.2 / 23.2 | 40.1 / 15.1 |

The SPMD versions run the same program. A lane that the test rejects runs the program for every input by itself (`erf_cr_slow`, scalar); for a lane outside the range of the rows, and outside round-to-nearest, they run that program on all lanes at once (`erf_cr_dir`, `Mathri.Erf.dirCall`). On the same cloud machine, latency of a call / throughput per element, the minimum of six runs, three in each of two link orders; most cells had runs more than 15% above the minimum. Round-to-nearest (RN) and round-up (RU):

| Lanes | RN, `cr_all` | RN, `cr` | RU, `cr_all` | RU, `cr` |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 82.6 / 22.7 | 55.4 / 19.9 | 88.9 / 33.2 | 82.8 / 23.3 |
| 4 | 108.9 / 19.0 | 74.5 / 13.1 | 117.9 / 23.6 | 109.2 / 19.4 |
| 8 | 146.4 / 15.0 | 104.3 / 10.1 | 156.6 / 16.0 | 145.6 / 15.1 |

The printed C agrees with MPFR and CORE-MATH in round-to-nearest on `tests/random_cm64.c`'s inputs, 10<sup>8</sup> of each of its seven classes.

## The directed modes of `_cr`

With FMA, `mathri_erf_cr` runs `Mathri.Erf.erfAnyDirFn` ([`Mathri/Erf/F64/AnyMode/`](../Mathri/Erf/F64/AnyMode/)) outside round-to-nearest, in the caller's mode. On `a = |x|`:

    2^-30 ≤ a < 95/16     the rows of the first stage, the index j and z = a - j/16 from the bits of a + 8 + 1/32, a without
                          its 9 lowest bits: that sum is exact, so j is the nearest integer to 16·a in every mode;
                          h + l near erf a, and lb = h + (l - w), ub = h + (l + w), w = h·k, k from the row's constant
    2^-950 ≤ a < 2^-30    lb, ub = fma(ch, x, lo·x), fma(ch, x, hi·x),  ch + lo < erf x/x < ch + hi
    95/16 ≤ a < ∞         ±(1 - 2^-56), by the operations of the line above

The result is `lb` where `lb` and `ub` have the same bits. The rest, and `a < 2^-950`, take the program of every mode as a cold function. The last two lines are one piece of code, whose operands selects choose: no branch depends on whether `x` is tiny or huge. What the test accepts is right without an axiom (`Mathri.Erf.naPair_round`); the kernel is that of the FMA-free program of the caller's mode ([below](#mathri_erf_in)), with a flag for the FMA, and its rows are checked again for it (`Mathri/Erf/F64/AnyMode/Cert/`, by [`tools/gen/erf/gen_nofma_rows.py`](../tools/gen/erf/gen_nofma_rows.py)).

## `_p0`, `_p4` and `_in`

The other accuracies stand on the same kind of tables as `_cr`, in round-to-nearest, with FMA (the modules `Row.Gen`) and without (`Row.NoFma`), by the same certificates. None of what follows needs an axiom, but for the program that `_in` keeps.

Outside the tables, `2^-30 ≤ |x| < 95.5/16`, the results are `±1` or `x·RN(2/√π)`, NaN included (`Mathri.Erf.erfTail`): no older program is left in `_p0` and `_p4`, and the SPMD versions choose between the two without a branch. The product takes `0` for `x` where its value is not the result, so that a huge `x` raises no overflow.

* **`mathri_erf_p0`** (`Mathri.Erf.F64.P0.Row.Gen`) is the first stage of `_cr` without its rounding test: `s + l` with the sign of `x`. The checks of the rows bound `|s + l - erf |x||` by `2^-54·erf |x|` (`Mathri.Erf.RowVal`), so the sum is faithful (`RowVal.faithful`).
* **`mathri_erf_in`** (`Mathri.Erf.F64.IN.Row.Gen`) takes the ends from the same kernel value by the neighbour test ([optimizing.md](optimizing.md)): `lo = s + (l - w)`, `hi = s + (l + w)`, with `w` a little less than half a unit of the binade of `s`; when `lo` and `hi` are neighbours in one binade they enclose `erf |x|` strictly (`RowVal.nbr`), and `[-hi, -lo]` encloses `erf x` for `x < 0`. How much less is the row's own, `w = 2^i·(1 - 3/2·(C - 1))` with the constant `C` of the row's rounding test: one integer subtraction from the exponent of `s`. From `95.5/16` on the ends are constants, `[1 - 2^-53, 1]` and its negative (`Mathri.Erf.erfInOut`). A tiny input takes a rounding test on `c·x` for both ends ([optimizing.md](optimizing.md#inputs-of-every-magnitude), `Mathri/Erf/F64/IN/Tiny.lean`). An input that fails a test takes the program below, `mathri_erf_in_full`, the only part that needs `Mathri.TMD.erf_tmd`; the SPMD versions run its SPMD version, not one lane after the other.
* **`mathri_erf_p4`** (`Mathri.Erf.F64.P4.Row.Gen`) evaluates the scheme of degree 7 of `mathri_erff_cr` ([erff.md](erff.md#the-cells-of-_cr)) on a table of its own, 96 rows of 8 words for `|x|` (written by [`tools/gen/erf/gen_erf_p4row.py`](../tools/gen/erf/gen_erf_p4row.py)): the rows of `mathri_erff_cr` end at `3.9`, where `erf` is still `3·10^-8` from `1`. It is within `2^-50` of `erf x`, relative, below 8 ulp (`Mathri.Erf.erfP4K_spec`).

Outside round-to-nearest `_p0` and `_p4` run `mathri_erf_p0_any` and `mathri_erf_p4_any` as before.

## `mathri_erf_in`

`mathri_erf_in` (`Mathri/Erf/F64/IN/Fn.lean`, `Mathri.Erf.erf64InG`) gives a strict enclosure of `erf x`, on the axiom `erf_tmd` alone: as the axiom is on the 54-bit grid, it already says that `erf x` is no binary64, which the other binary64 interval versions needed an axiom of their own for. It runs `erf_cr`'s kernel and bound `e`, then a test that does not depend on the mode: with `y = s + l` and `d = (s - y) + l`, `|d| > e` makes `y` a nearest binary64 to `s + l`, nearer to it than `erf x` is, with `d` on the side of `erf x` (`Mathri.Erf.erf_near`, `Mathri/Erf/F64/IN/Near.lean`); the ends are `y` and its neighbour toward `d` (`Mathri.F64.endsSF`). Otherwise, and below `2^-30`, the cold function `erf_accurate_in` returns the cell `n` of the 54-bit grid holding `|erf x|` (the word programs of `erf_cr`'s accurate path), and the ends are the words `⌊n/2⌋` and `⌊n/2⌋ + 1` with the sign of `x` (`Mathri.F64.cellInW`, `Mathri/F64/CellIn.lean`). From `95/16`: `±[1 - 2^-53, 1]`; `±0` give `[x, x]`, `±∞` `[±1, ±1]`, NaN `[NaN, NaN]`.

This program is the slow path of the one [above](#_p0-_p4-and-_in): `Mathri.Erf.F64.IN.GenFma` with FMA, `Mathri.Erf.F64.IN.Gen` without. The proofs hold in round-to-nearest, as for the other binary64 interval versions: with FMA the C keeps the rounding-mode guard. Without FMA, outside round-to-nearest, `_in` runs a program of the caller's mode ([`Mathri/Erf/F64/AnyMode/NoFma/`](../Mathri/Erf/F64/AnyMode/NoFma/)): the FMA-free rows of `_cr` for `2^-30 ≤ |x| < 95/16` and `c·x - (c/3)·x³`, `c = 2/√π`, below, as pairs `h + l` with a two-ended test, and the integer accurate path where it does not decide; `_cr` there first tries its rounding test on the same pairs.
