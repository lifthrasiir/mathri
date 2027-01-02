# `i0f`, `i1f`

The modified Bessel functions of the first kind `I₀(x) = Σ (x/2)^(2k)/k!²` and
`I₁(x) = Σ (x/2)^(2k+1)/(k!·(k+1)!)`, in binary32. `I₀` is even and at least 1, `I₁` is odd. From
`|x| ≈ 91.9` on (the words `0x42b7cd32` and `0x42b7d002`) they are at least `2^128` and the functions return
`+∞` (`I₀`) or `±∞` (`I₁`). `±∞` give the same limits, NaN gives NaN, `mathri_i1f` returns `±0` on `±0`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0f.ryzen-9700x.svg" alt="i0f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0f.apple-m4.svg" alt="i0f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1f.ryzen-9700x.svg" alt="i1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1f.apple-m4.svg" alt="i1f on Apple M4" width="49%"></a>
</p>

## Accuracy

- `_p0`, with no axiom: within an ulp of the exact value.
- `_cr` and `_in`, under `Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`. `_in` is
  proved in every mode and runs in the caller's; the directed modes of `_cr` come from it.

There is no binary64 version: its range, up to `|x| ≈ 713`, would take hundreds of terms, with coefficients
below the smallest normal number and an error of many ulps.

## Programs

With `h = x/2` and `t = h²`, both exact in binary64, the series

    I₀(x) = Σ t^k/k!²            I₁(x) = h·Σ t^k/(k!·(k+1)!)

then one rounding to binary32. `_cr` evaluates it by Horner's scheme in `t`. `_p0` and `_in` take four
coefficients at a time, a step of Horner's scheme in `t⁴`:

    r ← r·t⁴ + ((c₃·t + c₂)·t² + (c₁·t + c₀))

which is a shorter chain of dependent operations. Where the coefficients above the point at which a row enters
the chain (below) are not a multiple of four, the top ones are taken by Horner's scheme in `t`. `_cr` keeps
Horner's scheme, as four at a time costs it throughput.

The SPMD versions of `_p0`, and with hardware FMA those of `_in`, run Horner's scheme in `t` as well
(`…P0.Inst.i0f_p0Spmd`, `…IN.Inst.i0f_inSpmd`). Four at a time keeps `t`, `t²`, `t⁴` and the parts of a group
live at once, which for the 8 and 16 lanes of NEON (4 and 8 registers a value) is more than the registers hold:
the throughput of `_p0` would be up to 58% worse on 16 lanes. Without FMA the lanes of `_in` run the scalar
program, which is faster there.

The number of terms depends on `|x|`:

| `\|x\| <`    | 2  | 8  | 16 | 32 | 64 | overflow |
|--------------|----|----|----|----|----|----------|
| `i0f`, `_p0` | 9  | 16 | 24 | 38 | 62 | 81       |
| `i1f`, `_p0` | 8  | 16 | 24 | 37 | 61 | 80       |
| `i0f`, `_cr` | 12 | 21 | 30 | 45 | 71 | 92       |
| `i1f`, `_cr` | 11 | 20 | 30 | 45 | 71 | 91       |

One chain serves every row (`Mathri.Special.BesselI.segIR`): a row enters it at the coefficient where its own polynomial
starts, and the tests are nested in it, the longest polynomial innermost. The value is that of a chain per row
(`segIR_eval`). The groups of four of `_p0` and `_in` start at the coefficient where the row enters. A chain per row evaluates several of them where the lanes of a vector disagree, and takes a stack
frame past a page on 16 lanes.

The scheme is a chain, so the time grows with `|x|`. An asymptotic form for large `|x|`,
`e^x·p(1/x)/√x`, would be faster there, but needs an enclosure of the function that the series does not give.

`_cr` rounds, and `_in` takes the ends of, a binary64 in the cell of the function on the 25-bit grid
(binary32's values and their midpoints):

- `|x| < 2^-12`: `1 + 2^-40` for `I₀`, `h·(1 + 2^-28)` for `I₁`;
- the inputs the axioms list, and their negatives: the binary64 listed for the word of `x`, behind a perfect
  hash;
- otherwise the series.

Below `2^-13` and from the overflow threshold on, which is most of the domain on a logarithmic scale, `_p0` takes one pass without
a branch (`Mathri.Special.BesselI.spIR`): `1` or `x/2`, or the infinity or NaN, is selected by the word of `x`. The SPMD versions keep
the tests of `_cr`: a few lanes in the middle of the domain would make them run both.

Outside round-to-nearest, `mathri_i0f_p0` and `mathri_i1f_p0` run `…_p0_any`: the series of the SPMD `p0` programs in binary64
in the caller's mode, times `1 ± 2^-25` against the direction of the mode, and the hardware's conversion to binary32
([`Mathri/Special/F32/DirRnd.lean`](../Mathri/Special/F32/DirRnd.lean), described in [besselk.md](besselk.md#outside-round-to-nearest)). `i1f`
takes the series at `|x|` and has the sign of `x` in that factor. They are within an ulp in every mode, with no axiom
([`Mathri/Special/BesselI/F32/P0/Any.lean`](../Mathri/Special/BesselI/F32/P0/Any.lean)).

## Proof

- **Rounding** (`Mathri.Special.BesselI.horn_est`, `segGoQ_est`), in every rounding mode. All the coefficients
  and `t` are positive, so nothing cancels, and each rounding adds a relative error to the terms it holds only.
  With `u = 2^-53`, `S` the sum of the terms and `W` their sum weighted by the index, the series is within
  `u·(11·S + 9/2·W)`, by Horner's scheme or four coefficients at a time, with an FMA or without. Since
  `W ≤ √t·S`, the binary64 that is rounded is within `(14 + 9/4·|x|)·u` of the function, plus the truncation
  (`besErr`). No interval certificate is needed.
- **Truncation** (`Mathri.Special.BesselI.ser_tail`). The first term left out, against a term `m` that is kept, grows with
  `t`, so its bound is needed at the end of the range only, a comparison of integers (`tailOK`). The later
  terms at least halve. What is left out is below `2^-30` (`_p0`) or `2^-50` (`_cr`) of the sum.
- **Overflow** (`BesOK.lo`, `BesOK.hi`). The functions are monotone on `x ≥ 0`. At the last finite input the
  polynomial, evaluated on rationals, stays below `2^128·(1 - 3·2^-24)`; at the next it is at least `2^128`.
- **Correct rounding** (`Mathri.Special.BesselI.bes_cell`). The kernel of `_cr` is within `2^-47` of the function,
  relatively, for `|x| < 8` and within `2^-45` from there on (`besK_err`), the margins of the axioms.

`tools/gen/bessel/gen_besseli.py` writes the coefficients (`Mathri/Special/BesselI/F32/Data.lean`) and the exceptions
(`Mathri/Special/BesselI/F32/CR/Data.lean`); the proofs check each one.

## Axioms

`tools/tmd/tmd_besseli_cell.c` decides them with MPFR for every binary32 from `2^-12` to the overflow
threshold: 80 inputs of `I₀` and 81 of `I₁` lie within the margin of the grid. The two searches took about 5
minutes, side by side on the 4 CPUs of a cloud machine.

## Tests

`tests/ext_besseli.c` compares the public names with the series summed in MPFR (`tools/check_ext.py`), the
listed inputs included.
