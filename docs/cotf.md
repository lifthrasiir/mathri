# `mathri_cotf_*`, `mathri_cscf_*`, `mathri_secf_*`: binary32 `cot`, `csc`, `sec`

`cot(x) = cos(x)/sin(x)`, `csc(x) = 1/sin(x)`, `sec(x) = 1/cos(x)`, correctly rounded for every finite binary32 in every rounding mode, with their interval versions. `cot` and `csc` have a pole at 0: ±0 give ±∞ (division by zero), and `0 < |x| ≤ 2^-128` overflows. `sec(±0) = 1`, and `|sec x| < 2^61` at every binary32. NaN and ±∞ give NaN. The binary64 functions are in [cot.md](cot.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cotf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotf.ryzen-9700x.svg" alt="cotf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cotf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotf.apple-m4.svg" alt="cotf on Apple M4" width="49%"></a>
</p>

## The program

The three functions are one quotient `N/D` (`Mathri.Special.Cot.Kind`), and share their programs and proofs (`Mathri/Special/Cot/F32/CR`). Each computes a binary64 `y` in round-to-nearest without FMA (`coreIR`):

    ax = bits(|x|)
    ax listed               the listed binary64, with the sign of x for cot and csc
    |x| ≤ 2^-128            ±2^200                                  (cot, csc)
    |x| < 2^-12             r = 1/x;  r - (x/3 + 2^-50·r)           (cot)
                                      r + (x/6 + 2^-50·r)           (csc)
                            1 + 2^-30                               (sec)
    otherwise               crKer(t, i + 64) / crKer(t, i)          (cot)
                            1 / crKer(t, i)                         (csc)
                            1 / crKer(t, i + 64)                    (sec)

`t` and `i` come from the reductions of [`mathri_sinf_cr`](sinf.md) (Cody–Waite below `2^20`, 128-bit Payne–Hanek above), and `crKer` is its table kernel, `sin x` at the entry `i` and `cos x` at `i + 64`. `_cr` returns `round(y)`; `_in` returns the ends of `y`, by one comparison and two selects. The directed modes of `_cr` take the end of `_in` that the mode selects. There `_in` first tries a shorter program [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan), with no axiom (`Mathri/Special/Cot/F32/IN/AnyMode.lean` and its like for `csc` and `sec`).

With FMA, in round-to-nearest, a shorter path comes first where `2^-12 ≤ |x| < 2^20` ([`Mathri/Special/Cot/F32/CR/Front.lean`](../Mathri/Special/Cot/F32/CR/Front.lean)): a kernel on rows within `2^-42` of the function, and a test of the low 29 bits of its word, which tell whether a midpoint (for `_in`, a binary32) is that close. About one input in 65536 fails it and runs the program above, as does every input outside the range; the path itself needs no axiom.

## The proof

Take the 25-bit grid: the binary32 values and their midpoints. When `y` and `f(x)` lie strictly inside the same cell of the grid, `y` rounds like `f(x)` in every mode, and has its ends (`Mathri.F32.Cell`). `coreF_out` proves that they do.

* **From `2^-12` on**, `y` is within `b(x) = 2^-48·|f(x)| + 2·h(x)·(1 + |f(x)|)/|D(x)|` of `f(x)`, with `h` the error of the reductions (`ndMain_spec`, by the bound of a quotient behind `mathri_tanf_cr`). The axiom says that the cell of `f(x)` holds everything within `b(x)`, or lists `x`.
* **Between `2^-128` and `2^-12`**, `1/x - x/3 - x³/8 ≤ cot x ≤ 1/x - x/3` and `1/x + x/6 ≤ csc x ≤ 1/x + x/6 + x³/8` (`Mathri.Special.Cot.F32.CR.Small`). At a power of two `1/x` is itself a binary32, so an error to either side is not harmless: the term `2^-50·r` puts `y` on the side of `1/x` where the function is, within `2^-49` of it. The axiom's margin is one-sided there, `[cot x - 2^-49·cot x, cot x]` and `[csc x, csc x + 2^-49·csc x]`.
* **`sec` below `2^-12`** needs no axiom: `1 < sec x < 1 + 2^-24`, one cell.

## The axioms

`Mathri.TMD.cotf_cell`, `Mathri.TMD.cscf_cell` and `Mathri.TMD.secf_cell`. `tools/tmd/tmd_rcptrigf_cell.c` decides them for every binary32 above `2^-128` (`sec`: from `2^-12` on) with MPFR: 2 136 997 887 inputs of `cot` and of `csc`, of which 221 and 264 are listed, and 1 174 405 120 of `sec`, 248 listed. It takes about 28 minutes of CPU time. Within a run of 4096 words it steps `sin` and `cos` by the addition formulas at 256 bits, and decides again from scratch, with directed 700-bit enclosures, every input whose distance from the grid is not clearly above the margin. Negative inputs follow by parity.

A listed input takes the middle of its cell. `tools/gen/trig/gen_rcptrigf_cr.py` writes these exceptions with a perfect hash, and Lean checks them against the axiom's list.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
