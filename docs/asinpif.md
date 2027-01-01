# `mathri_asinpif_*`: binary32 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): `±0` give `±0`, `±1` give `±1/2`, every other input outside `[-1, 1]`, `±∞` and NaN give NaN (invalid).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asinpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asinpif.ryzen-9700x.svg" alt="asinpif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asinpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asinpif.apple-m4.svg" alt="asinpif on Apple M4" width="49%"></a>
</p>

The M4 timings of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `asinpif` | 25.5 / 5.8 | 62.9 / 13.5 | 26.3 / 7.4 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p7`, before | 12.3 / 2.43 | 14.1 / 0.83 | 14.2 / 0.44 | 19.4 / 0.37 |
| `_p3`, before | 12.1 / 2.96 | 14.3 / 0.96 | 14.1 / 0.53 | 19.6 / 0.43 |
| `_p3` | 10.0 / 2.32 | 10.5 / 0.66 | 10.6 / 0.39 | 13.6 / 0.30 |
| `_p0`, before (`_cr`) | as `_cr` | 38.9 / 2.93 | 55.2 / 2.77 | 73.5 / 2.64 |
| `_p0` | as `_cr` | 15.4 / 0.94 | 22.0 / 0.86 | 30.3 / 0.86 |
| `_in`, before | 35.3 / 10.04 | 43.0 / 3.60 | 59.2 / 3.00 | 79.2 / 2.87 |
| `_in` | 16.1 / 5.14 | 23.6 / 3.01 | 30.8 / 2.30 | 44.5 / 2.02 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x4` |
|---|---|---|
| `_p3` | 18.2 / 4.52 | 21.4 / 2.62 |
| `_p0`, before (`_cr`) | 31.4 / 5.98 | 38.8 / 5.23 |
| `_p0` | 16.9 / 4.77 | 20.0 / 2.71 |

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `asinpif`: [`asinpif_cell`](../Mathri/Atanpi/F32/CR/AsinTMD.lean#L282); proved by [`MathriTMD`](../MathriTMD.lean)

## The program

`mathri_asinpif_cr` (`Mathri/Atanpi/F32/CR/AsinFn.lean`) works on `a = |x|` in binary64, puts the sign of `x` back and rounds once to binary32, every operation in the caller's rounding mode:

    if 0 < |x| < 1                        (bits(x) & 0x7fffffff) - 1 < 0x3f7fffff, unsigned
      |x| ≥ 2^-12:  y = asinK(a) · RN(1/π)                 asinK: mathri_asinf_cr's kernel without FMA
      |x| < 2^-12:  y = a · (RN(1/π) + (a·a) · RN(1/(6π)))
      return exception(x) or round(±y)    5 exceptions, found by a perfect hash
    x = ±0:   x
    x = ±1:   round(±1/2) = ±1/2
    else:     NaN, raising invalid

`asinK` uses the [FMA-free square-root kernel](atanf.md#the-square-root-kernel-without-fma) of `mathri_asinf_cr`. It evaluates a quotient of two quartics on `[0,1/4]` and stays within `2^-49` relative of `arcsin a` (`Mathri.Atan.asqAsinKer_acc`). With `RN(1/π)` (within `2^-55` of `1/π`) and one rounding of the product, the result is within `10·2^-52·asinpi a` (`Mathri.Atanpi.aspAbs_acc`, `Mathri/Atanpi/F32/CR/AsinKer.lean`). Below `2^-12`, which the kernel's proof leaves out, two terms of the series do: `a/π + a³/(6π) ≤ asinpi a ≤ a/π + a³/(6π) + a⁵/(10π)` (`Mathri.Real.arcsin_taylor3`, `Mathri/Real/ArcsinTaylor.lean`), and four roundings of normal binary64 values keep the result within `5·2^-52` relative (`aspTiny_acc`); on the subnormals `a ≥ 2^-149` keeps every intermediate above `2^-1022`.

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr` (`Mathri.Registry.asinpif`).

## The `_pN` programs

With FMA `mathri_asinpif_p3` (`Mathri/Atanpi/F32/ArcFn.lean`, `ArcInst.lean`) serves scalar and SPMD code from `_p3` on. It works in binary32 on every `a = |x| ≤ 1`, chooses the two arcs by selects and has `1/π` in the coefficients; scalar code has a branch for a tiny `x`, SPMD code (`…V`) a select:

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = 1/2 - a/2,  m = -√(2 - 2a),  C = 1/2
    fma(m, G(w), C)

`G ≈ arcsin(√w)/(π·√w)` has degree 4 ([`tools/gen/atrig/gen_asinpif_poly.py`](../tools/gen/atrig/gen_asinpif_poly.py) writes it with the check of its distance from the polynomial of `asin_p0`). In units of `2^-24` the value before the last rounding is within `1.7·|m|`, which is below 8 ulp of the result with that rounding (`Mathri/Atanpi/F32/ArcSpec.lean`). Over every input the largest difference from `_cr` is 5 ulp.

`mathri_asinpif_p0` (`Mathri/Atanpi/F32/P0/Cast.lean`) is the binary64 `mathri_asinpi_p26` ([asinpi.md](asinpi.md)) at the binary32 input, rounded: 2<sup>26</sup> ulp of binary64 is less than half an ulp of binary32, so it is faithful. It serves the SPMD versions of `_p0` to `_p2`; in scalar code `_cr` is as fast.

Neither uses an axiom. Outside round-to-nearest they run `mathri_asinpif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`), faithful in every mode, and so do the tiers without FMA:

| name | kernel | proved | FMA |
|---|---|---|---|
| `mathri_asinpif_p3` | the FMA-free `mathri_asinf_p0` kernel in binary64, rounded to binary32, times `RN(1/π)` (`Mathri/Atanpi/F32/P3/NoFma.lean`, `NoFmaShell.lean`) | 3 | no |
| `mathri_asinpif_p0` | the FMA-free binary64 `mathri_asinpi_p27` ([asinpi.md](asinpi.md)), rounded to binary32; in scalar code with a branch for `|x| < 2^-12`, `x·RN(1/π)` (`Mathri/Atanpi/F32/P0/NoFma.lean`, `CastTiny.lean`) | 0 | no |

## Correct rounding in every mode

The proof is that of [atanpif.md](atanpif.md) (`Mathri.Atanpi.F32.CR.Odd`): the axiom `Mathri.TMD.asinpif_cell` (`Mathri/Atanpi/F32/CR/AsinTMD.lean`) says that for every binary32 `0 < x < 1`, `asinpi x` is at least `2^-48·asinpi x` away from the 25-bit grid, but for 232 listed `x`, for which it gives the cell of the grid that holds `asinpi x`. The kernel's `10·2^-52` is below `2^-48`, so its result lies in the cell of `asinpi x` and rounds as `asinpi x` in every mode. The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/AsinRun/`), round as the cell for each sign, or the signed input is an exception whose binary64, the centre of the cell, does: 5 signed words (`Mathri/Atanpi/F32/CR/AsinData.lean`, `AsinGen.lean`, written by [`tools/gen/atrig/gen_atanpif_cr.py`](../tools/gen/atrig/gen_atanpif_cr.py)` asinpif`). `Mathri.Atanpi.aspFn_spec` (`Mathri/Atanpi/F32/CR/AsinSpec.lean`) gives the rounding of `asinpi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd/tmd_atanpif.c`](../tools/tmd/tmd_atanpif.c) over every word of `(0, 1)`: CORE-MATH's correctly rounded binary64 `cr_asinpi` filters the inputs far from the grid (in 6 s on 3 threads), MPFR decides the 577 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif asinpif 1 48 | diff - <(sed -n '/^-- BEGIN asinpifCellNear/,/^-- END asinpifCellNear/p' \
      Mathri/Atanpi/F32/CR/AsinTMD.lean)

## Rows

With FMA, `mathri_asinpif_cr` in scalar code runs, in every rounding mode, the row program of `mathri_asinf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-6</sup> ≤ |x| < 1, with the 96 rows of `arcsin/π` (`Mathri/Atanpi/F32/CR/ArcRow/`): one square root and one polynomial of degree 5. Below 2<sup>-6</sup> it is `RN32(x·(1/π + s·(…)))` by a polynomial of degree 3 in `s = x²`, with `1/π` in two parts (`ArcRow/Small.lean`, `SmallSpec.lean`): the constants are such that every input that the axiom lists rounds right in each mode ([`tools/gen/atrig/gen_asinf_small.py`](../tools/gen/atrig/gen_asinf_small.py)). The program above is its slow path, called for `|x| ≥ 1` and NaN only, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.asinpif_cell`: the rows are within its margin of 2<sup>-48</sup>, relatively. The former program, with the slow path in the directed modes, was checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes, and the present one against that: 0 differ.

## Interval version

With FMA, `mathri_asinpif_in` (`Mathri/Atanpi/F32/IN/AnyRow.lean`, `RowInst.lean`; theorem `Mathri.Atanpi.F32.IN.RowInst.asinpifSpec`) runs one program in every rounding mode on `2^-122 ≤ |x| < 1`: `y` is the value of the kernel of `mathri_asinpif_cr` before its last rounding, from the [rows](#rows) or, below `2^-6`, from its short path, within `2^-48` of the function in every mode. The low 28 bits of `y` tell its place in a cell of the 25-bit grid. Where they are at least 64 from both ends of the cell, `y` and the function lie in one cell, and the ends are the binary32 cut from the word of `y` and the next one (`Mathri/F32/EndsNormal.lean`, [`Mathri/Atan/F32/IN/AnyRow.lean`](../Mathri/Atan/F32/IN/AnyRow.lean)): no operation that rounds follows the kernel, and no axiom is needed. The program below is the slow path, called cold, for about one input in `2^21`, and it is the program without FMA. Checked against the program before over every input of `[-1, 1]` in the four modes of the hardware.

The program before:

`mathri_asinpif_in` returns a strict enclosure `[lo, hi]` of `asinpi x` in every rounding mode (`AsinpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.aspInFn_spec` in [`Mathri/Atanpi/F32/IN/AsinSpec.lean`](../Mathri/Atanpi/F32/IN/AsinSpec.lean), instance in [`Mathri/Atanpi/F32/IN/AsinGen.lean`](../Mathri/Atanpi/F32/IN/AsinGen.lean)), with no axiom beyond that of `mathri_asinpif_cr` (`Mathri.TMD.asinpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_asinpif_cr`, or the binary64 that `asinpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `asinpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x33f3b47b`, `0x364365e8` and `0x3d82ffe0`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]` and `±1` `[±1/2, ±1/2]`; the tiny arm gives `[+0, 2^-149]` (with the sign of `x`); NaN outside `[-1, 1]`.
