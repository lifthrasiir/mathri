# CellPoly: one polynomial for every rounding mode (sketch)

This is a sketch of where the binary32 `_cr` functions could go. Nothing in it is proved yet, and
nothing in `c/` uses it. It consists of a generator in [`tools/cellpoly/`](../tools/cellpoly), the
program it prints for `exp2f`, and an exhaustive test,
[`tests/exhaustive_cellpoly.c`](../tests/exhaustive_cellpoly.c).

## Why

Today a binary32 `_cr` function is built like a binary64 one: a kernel accurate to about 2<sup>-50</sup>,
a TMD axiom that no rounding boundary lies closer to f(x) (with a few hard inputs as exceptions),
and a single rounding at the end. That rounding is only proved in round-to-nearest. In the other
modes `_cr` runs `_in` with round-to-nearest set for the call ([DEVELOPING.md](../DEVELOPING.md#rounding-modes)).
The mode switch dominates its cost: `mathri_exp2f_cr` takes 50 cycles of latency in RN and 177 in RD
on the M4 ([exp2f.md](exp2f.md#timings)).

The RLIBM papers go the other way. They do not approximate f; they approximate the correctly
rounded result. Each input gets the interval of values that round to the right result. A linear
program finds a polynomial that lies within every interval, and the polynomial is checked on every
input. With round-to-odd at two extra bits, one polynomial serves every rounding mode
(RLIBM-ALL). For binary32 that gives a kernel of low degree with no TMD axiom and no exceptions,
in which the last step is the hardware's conversion in the caller's mode.

## Sources

Only the papers were read; no RLIBM code. The generator and the programs here are written from
scratch and are public domain like the rest of mathri. The LP solver, SoPlex (Apache 2.0, through
the `soplex-rs` bindings), is only a tool of the generator and none of its code ends up in the C.

- Jay P. Lim, Mridul Aanjaneya, John Gustafson and Santosh Nagarakatte. **An Approach to Generate
  Correctly Rounded Math Libraries for New Floating Point Variants.** POPL 2021. Rounding
  intervals, reduced intervals from the output compensation, LP, and counterexample-guided sampling.
- Jay P. Lim and Santosh Nagarakatte. **High Performance Correctly Rounded Math Libraries for 32-bit
  Floating Point Representations.** PLDI 2021 (RLIBM-32). Piecewise polynomials by bit patterns of the
  reduced input, and the binary32 domain.
- Jay P. Lim and Santosh Nagarakatte. **One Polynomial Approximation to Produce Correctly Rounded
  Results of an Elementary Function for Multiple Representations and Rounding Modes.** POPL 2022
  (RLIBM-ALL). Round-to-odd at n + 2 bits.
- Mridul Aanjaneya, Jay P. Lim and Santosh Nagarakatte. **Progressive Polynomial Approximations for
  Fast Correctly Rounded Math Libraries.** PLDI 2022.
- Mridul Aanjaneya and Santosh Nagarakatte. **Fast Polynomial Evaluation for Correctly Rounded
  Elementary Functions using the RLIBM Approach.** CGO 2023. Evaluation schemes (Estrin's scheme, FMA),
  with their rounding errors taken into the constraints.

## The program

For `exp2f` (`mathri_cellpoly_exp2f`, printed by the generator):

    -150 < x < 128:
      k = (int)(64·x)                     truncation: the same in every mode
      r = x - k/64                        exact in every mode, |r| < 1/64
      v = 1 + r·(c1 + r·(c2 + … + r·c5))  Horner's scheme in binary64, in the caller's mode, no FMA
      y = T[k mod 64]·v                   in the caller's mode, T[j] = RN(2^(j/64))
      return (float)(y·2^⌊k/64⌋)          exact scaling; the conversion in the caller's mode
    otherwise: NaN, ±inf, and 2^200 or 2^-200 converted in the caller's mode (overflow, underflow)

There is no rounding-mode guard, no mode switch, no exception list, and no second path. The
reduction is exact in every mode by construction, so the remaining parts that depend on the mode
are Horner's scheme, one product, and the final conversion.

## How the coefficients are found

[`tools/cellpoly`](../tools/cellpoly) (`tools/cellpoly/run.sh exp2f --deg 5 --out FILE.c`) follows RLIBM's loop.

The changes made for mathri:

1. **The oracle is the reference tables.** Every binary32 function already has a table of `RN(f(x))`
   and the side of f(x) for every input ([tests/reftab.h](../tests/reftab.h)), and that gives the
   result in every mode. No MPFR pass is needed. The generator reads the table through
   `reftab.h` itself (`tools/cellpoly/shim.c`).
2. **The intervals come from the program, mode by mode.** RLIBM-ALL rounds to odd at 26 bits and
   asks the polynomial to land in that interval in one fixed mode. Here the program runs in the
   caller's mode throughout. So for each input x and each mode m, the generator finds the binary64
   values v of the polynomial for which the program returns f(x) rounded in m. That set is an
   interval, because the compensation and the conversion are monotone, and the generator finds it
   by bisection on the program's own arithmetic in m. Inputs with the same r intersect their
   intervals.
3. **Rounding modes are emulated, not switched.** Every binary64 operation in mode m is the
   round-to-nearest result corrected by the sign of its exact error (`two_sum`, `two_prod`), and the
   conversion likewise (`src/fp.rs`). The generator never touches the floating-point environment.
   The C test runs the printed C in the hardware's modes, so the two check each other.
4. **The evaluation error goes into the constraints, per mode.** For the real value P(r), the
   constraint at r is the intersection over modes of `[lo_m - δ_m, hi_m - δ_m]`. Here `δ_m` is
   Horner's error at r in mode m with the current coefficients, emulated exactly, as CGO 2023 does
   for round-to-nearest. An r that fails again after joining the sample is shrunk further.
5. **The LP is posed for a floating-point solver.** The interval widths (about 2<sup>-25</sup>) are far below
   SoPlex's tolerances. So the unknowns are scaled corrections to the previous coefficients,
   `ck = ak + δk·2^-26/R^k`, each row is divided by its width, and the residuals `lo - A(r)` are
   computed in double-double. The objective is the smallest margin, weighted by `min(1, 4|r|/R)`.
   Rows with `|r| < 2^-22·R` are left out: there only `c0 = 1` and the sign of `c1` matter, and the
   check covers them. The `soplex-rs` build has no exact rational mode (`soplex-sys` turns GMP and
   Boost off), and none is needed: every candidate is checked on all 2<sup>32</sup> inputs in all four modes.
6. **Cost.** A check of all inputs in four modes takes about a minute on 16 threads. The LP is the
   part that runs on one thread, so at most 1000 failing inputs join the sample per iteration.

## Results

`exp2f` at degree 5 (`tools/cellpoly/run.sh exp2f --deg 5 --out …`, sample of 4000 inputs, seed 1) converges
in 9 iterations with 8136 reduced inputs in the sample. Each iteration takes about a minute, almost
all of it the check of every input. The program is
[`tools/cellpoly/generated/exp2f.c`](../tools/cellpoly/generated/exp2f.c):

    c1 = 0x1.62e42fefa3d14p-1   c2 = 0x1.ebfbdff8908d4p-3   c3 = 0x1.c6b08b7451f6bp-5
    c4 = 0x1.3b2a97b43a68ep-7   c5 = 0x1.619e86c5614abp-10

[`tests/exhaustive_cellpoly.c`](../tests/exhaustive_cellpoly.c) runs it compiled (GCC, `-frounding-math`) in
the hardware's four modes on all 2<sup>32</sup> words: 0 wrong in RN, RD, RU and RZ. The same program
with Taylor's coefficients is wrong on 4 words (6 results: 3 in RN, 1 in each other mode). Two of
them, `0x3b429d37` and `0xbcf3a937`, are hard cases of `exp2f_tmd`. The LP's coefficients stay
close to Taylor's (`c1` is 805 ulps above ln 2, `c3` 3.7·10<sup>-9</sup> below (ln 2)<sup>3</sup>/6). They make every input right
with no list of exceptions.

Throughput on an AMD Ryzen 7 9700X (x86-64, GCC 15 `-O2 -march=native`), ns per call over
`x ∈ [0, 16)`, `exhaustive_cellpoly THREADS=0`, the minimum of three alternating runs (`*`: the runs
differ by more than 15%):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_exp2f_cr` | 2.09* | 22.4 | 23.2* | 22.9 |
| `mathri_exp2f_p0` (faithful) | 1.56 | 2.70 | 2.71* | 2.65* |
| `mathri_cellpoly_exp2f` (correctly rounded) | 2.47 | 2.49* | 2.52 | 2.46 |

The prototype costs the same in every mode, about 9 times less than `_cr` outside round-to-nearest.
In round-to-nearest it is 0.4 ns slower than `_cr`. Its Horner chain has no FMA, and its special
cases are not yet as cheap as the printed programs' (`_cr` with FMA is not used here either: the
exp2f `_cr` core has no FMA). The M4 figures of the README need the Mac.

## Toward a proof

The tests here are exhaustive, but mathri needs a theorem. A plan that reuses what the binary32
proofs already have:

1. **The rounding lemma.** If y and f(x) lie in the same open cell of the grid at 26 bits (binary32's
   grid refined by 4), or are equal, they round to the same binary32 in every mode, with
   binary32's subnormals and overflow. This is RLIBM-ALL's theorem for one format, a statement
   about FloatLib's rounding with no function in it.
2. **The program's error in any mode.** `|y_m(x) - T[j]·P(r)·2^n| ≤ ε·2^x` for every mode, as the
   `anyModes32` proofs already bound their kernels (`e2KerM_spec` and its relatives). The reduction
   is exact in every mode, which is easier than the current `e2RedM`.
3. **The per-input check replaces the TMD axiom.** For every input, `T[j]·P(r)·2^n ± ε·2^x` and
   `2^x` lie in one cell of the 26-bit grid. For fixed `(j, n)`, r runs along an arithmetic
   progression, so `P(r)` can be computed exactly in lanes by finite differences in integer
   arithmetic. `2^x` is enclosed by the existing geometric lanes (`Mathri.LaneGeo`,
   `Mathri/F32/GeoReal.lean`). The cost should be close to the current `exp2f_tmd_proved`
   (about 10 minutes of kernel time).
4. **What the bound cannot decide.** The LP's margin is smaller than ε at some inputs: those where
   the generator relies on the exact rounding of Horner's scheme. These inputs are listed, and the
   program is run on each of them in all four modes by `decide`, as `hard_ok` does in
   `Mathri/Exp2/F32/IN/Gen.lean`. The generator can output the list, and keep it short by raising
   the margin objective where it is cheap.

The result would be a binary32 `_cr` function whose proof rests on Lean's three axioms alone,
without the TMD axiom, and which belongs in `anyModes32` with no guard.

## Next steps

- FMA: Horner's scheme with FMA, and Estrin's scheme (CGO 2023), need an exact emulation of FMA in
  the directed modes (the sign of `a·b + c - RN(a·b + c)`).
- The other functions. `logf`, `log2f`, `sinhf` and the others need a reduction that is exact in
  every mode. `sinf`, `cosf` and `tanf` also need Payne–Hanek reduction in every mode.
- Piecewise polynomials, split by bits of r (RLIBM-32), for the functions where one polynomial is
  not enough.
- SPMD versions: the program has no branch on the main path besides the special inputs.
