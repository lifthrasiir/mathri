# `mathri_dawsonf_*`: binary32 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. It is odd, about `x` near `0`, with a maximum of `0.541…` at `x = 0.924…`, and about `1/(2x)` for large `x`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#dawsonf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/dawsonf.ryzen-9700x.svg" alt="dawsonf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#dawsonf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/dawsonf.apple-m4.svg" alt="dawsonf on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_dawsonf_cr` is correctly rounded, in every rounding mode, for every finite binary32 (`Mathri.Special.Dawson.F32.CR.Gen.spec`), and `mathri_dawsonf_in` gives the strict enclosure (`Mathri.Special.Dawson.F32.IN.Gen.spec`). `±0` give `±0`, `±∞` give `±0`, NaN gives NaN. Every name `mathri_dawsonf_p0`, `_p1`, … runs `mathri_dawsonf_cr`.

Besides Lean's three axioms, the theorems use `Mathri.TMD.dawsonf_cell` ([below](#correct-rounding)). The work version `p0`, the same kernel without the exceptions, is proved within an ulp in round-to-nearest with no axiom (`Mathri.Special.Dawson.F32.P0.Gen.p0`).

## The program

On `a = |x|`, in binary64, with the sign of `x` put back before the one rounding to binary32 (`Mathri/Special/Dawson/F32/Fn.lean`):

    0 < a < 2^-13:          y = a·(1 - 2^-40)
    a < 7/16:               y = a·Q(a·a)            13 terms of Σ_k (-2)^k a^(2k)/(2k+1)!!
    7/16 ≤ a < 10.0625:     y = P_i(a - c_i)        i = ⌊16a⌋ - 7, c_i = (2i + 15)/32, degree 8
    a ≥ 10.0625:            y = (1/2)/a·A(32/(a·a)) 13 terms of Σ_k (2k-1)!!/(2a²)^k,
                                                    the first 1 + 2^-52 for 1

The cells are laid out as those of `erfcf` ([erfcf.md](erfcf.md)) and share its table of centres. `P_i` interpolates `F` at 9 Chebyshev nodes ([`tools/gen/erf/gen_dawsonf.py`](../tools/gen/erf/gen_dawsonf.py)). The program has no FMA: the same code serves both ladders.

Every binary64 operation is bounded in every rounding mode: from `a = 2^-13` on, `y` is within `2^-49·F(a)` of `F(a)` (`Mathri.Special.Dawson.val_spec`). The program runs without the rounding-mode guard.

## The proof

`F` is known only through its differential equation `F' = 1 - 2x·F`, `F(0) = 0`, so no enclosure of a transcendental function is needed. A barrier (`Mathri.Special.Dawson.barrier`) turns the residual `p' - 1 + 2x·p` of any approximation `p` into a bound of `p - F`, as the derivative of `e^(x²)·(B ± (p - F))` is `e^(x²)·(B' + 2x·B ± residual)`:

- the series near `0` leaves the single term `2·c_n·x^(2n+2)` (`abs_small_sub_le`);
- on each cell, a Taylor polynomial `T_i` of degree 17 has a residual below `2^-76`, and meets that of the cell before it within `2^-76`: from `7/16` on, `T_i` stays within `2^-67` of `F` (`tay_spec`). `P_i` is compared with `T_i` on 4 pieces of the cell. All of it is a check on rationals (`decide +kernel`, `Mathri/Special/Dawson/F32/Cert/`, 50 to 80 s per module on a shared cloud machine);
- the asymptotic expansion leaves its last term; its bound `2^-55/(2x)`, checked at `10.0625` against the last cell, holds from there on (`abs_asym_sub_le`).

## Correct rounding

The axiom `Mathri.TMD.dawsonf_cell` (`Mathri/Special/Dawson/F32/CR/TMD.lean`) says that `[F(x) - 2^-49·F(x), F(x) + 2^-49·F(x)]` lies in one cell of the 25-bit grid (binary32's values and their midpoints), which rounds as `F(x)` does in every mode, except at 28 listed inputs. These are exceptions returning a binary64 inside the cell, read through a perfect hash of the word of `|x|` ([`tools/gen/erf/gen_dawsonf_cr.py`](../tools/gen/erf/gen_dawsonf_cr.py)). It covers `x ≥ 2^-13` but the powers of two from `2^24` on. The rest is proved (`Mathri/Special/Dawson/F32/CR/Grid.lean`):

- below `2^-13`, `F(x)` and `y` lie in the cell just below `x` (`cell_near`);
- at `x = 2^k`, `k ≥ 24`, `F(x) = 1/(2x)·(1 + 1/(2x²) + …)` lies above the grid point `1/(2x)` by less than any fixed margin. `F(x) > 1/(2x)` follows from the differential equation (`gt_real`), and `y > 1/(2x)` in every mode since the expansion starts from `1 + 2^-52` (`cell_pow`).

The axiom comes from [`tools/tmd/tmd_dawsonf_cell.c`](../tools/tmd/tmd_dawsonf_cell.c) `49`, which decides every binary32 of that range with MPFR: 1182793728 inputs, 28 listed, in 330 s on a cloud virtual machine with 4 cores (2 threads, shared with a build). An input is enclosed at 64 bits, by a Taylor polynomial of `F` around the centre of its block of 512 neighbours (`x < 12`; the remainder is bounded by Cauchy's estimate) or by the asymptotic expansion, and again at 400 bits or more where that enclosure, widened by the margin, meets the grid. The first input of every block is enclosed both ways, and the two are compared.

## Interval version

`mathri_dawsonf_in` runs the same kernel and exceptions on `|x|`, takes the binary32 ends of the binary64 in the caller's mode (`Mathri.Erfc.erfcEnds`, as `mathri_erfcf_in`), and negates and swaps them for `x < 0` (`Mathri/Special/Dawson/F32/IN/Spec.lean`). `±0` give `[x, x]`, `+∞` `[+0, +0]`, `-∞` `[-0, -0]`, NaN NaN.

## Tests

`tests/ext_dawson.c` compares the printed C with MPFR on random inputs, on every input the axiom lists, on every power of two and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/runcap.py python3 tools/mini_emit.py build/mini Dawson && tools/check_ext.py --c build/mini dawson
