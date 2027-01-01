# CellPoly: one polynomial for every rounding mode (sketch)

This is where the binary32 `_cr` functions are going; `mathri_exp2f_cr` is the first, then
`mathri_expf_cr` ([expf.md](expf.md#correct-rounding)), `mathri_log2f_cr` and `mathri_logf_cr`
([log2f.md](log2f.md#correct-rounding), [logf.md](logf.md#correct-rounding)), `mathri_atanf_cr`,
`mathri_asinf_cr` and `mathri_acosf_cr` ([atanf.md](atanf.md#correct-rounding)),
`mathri_{asinh,acosh,atanh}f_cr` ([asinhf.md](asinhf.md#cellpoly)), and, outside
round-to-nearest-even, `mathri_{sin,cos,tan}pif_cr` ([pif.md](pif.md#cellpoly)) and
`mathri_{sinh,cosh,tanh}f_cr` ([sinhf.md](sinhf.md#every-rounding-mode)), whose SPMD versions run
CellPoly in every mode. It
consists of a generator in [`tools/cellpoly/`](../tools/cellpoly), the program it prints for `exp2f`, an
exhaustive test, [`tests/exhaustive_cellpoly.c`](../tests/exhaustive_cellpoly.c), and the proof that the
program is correctly rounded in every rounding mode, under one TMD axiom ([The proof](#the-proof)).

## Why

The other binary32 `_cr` functions are built like a binary64 one: a kernel accurate to about
2<sup>-50</sup>, a TMD axiom that no rounding boundary lies closer to f(x) (with a few hard inputs as
exceptions), and a single rounding at the end. That rounding is only proved in round-to-nearest. In
the other modes `_cr` runs `_in` with round-to-nearest set for the call
([DEVELOPING.md](../DEVELOPING.md#rounding-modes)). The mode switch dominates its cost: the previous
`mathri_exp2f_cr`, built that way, took 50 cycles of latency in RN and 177 in RD on the M4
([exp2f.md](exp2f.md#timings)).

The RLIBM papers go the other way. They do not approximate f; they approximate the correctly
rounded result. Each input gets the interval of values that round to the right result. A linear
program finds a polynomial that lies within every interval, and the polynomial is checked on every
input. With round-to-odd at two extra bits, one polynomial serves every rounding mode
(RLIBM-ALL). For binary32 that gives a kernel of low degree, in which the last step is the
hardware's conversion in the caller's mode.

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

For `exp2f` (`mathri_cellpoly_exp2f`, printed by the generator; its Lean model is
`Mathri.Exp2.e2CPF` in [`Mathri/Exp2/F32/CR/Fn.lean`](../Mathri/Exp2/F32/CR/Fn.lean)):

    |x| < 2^-26:        (float)(1 + x)
    x ≥ 128, x < -150:  2^200 or 2^-200 converted in the caller's mode (overflow, underflow)
    ±inf, NaN:          +inf, +0, NaN
    x listed:           (float)z, z a binary64 inside the cell of 2^x (an exception)
    otherwise:
      s = x + 1.5·2^46                    k = 64x rounded in the caller's mode (⌊64x⌋ or ⌈64x⌉)
      r = x - (s - 1.5·2^46)              exact in every mode, |r| ≤ 1/64
      q = r·(c1 + r·(c2 + … + r·c5))      Horner's scheme in binary64, in the caller's mode, no FMA
      te = T[k mod 64]·2^⌊k/64⌋           T[j] = RN(2^(j/64)), exact scaling
      return (float)(te + te·q)           in the caller's mode, the conversion included

At `x = -150` the kernel runs and is exact (`r = 0`, `y = T[0]·2^-150`): `2^-150` is the
midpoint between +0 and the least subnormal, which only itself rounds like in every mode. To
nearest-away, `2^-200` rounds to +0, so an underflow branch that took `-150` would be wrong there.

There is no rounding-mode guard, no mode switch and no second path. This is the kernel of the
other binary32 `exp2f` programs (`Mathri.Exp2.e2KerM`), so the proof reuses its reduction and its
error analysis. The conversion of every result happens in the caller's mode; the theorem covers
FloatLib's six modes (the hardware's four, ties away from zero and away from zero).

## The criterion

RLIBM's intervals come from the program's own arithmetic: the set of values of the polynomial for
which the program returns the right result. That is exact, but a proof would have to redo it input
by input. Here the generator asks for less arithmetic and more room. Call `Q = te·(1 + P(r))` the
kernel's real result, with P's real value. In any mode, the program's binary64 `y` satisfies
`|y - Q| ≤ ε·Q` with `ε = 2^-51` (`Mathri.Exp2.e2CPKer_spec`). If `Q·(1 ± ε)` both lie in the open cell
of 2^x on the 25-bit grid (binary32's values and their midpoints), then y lies there too, and y
and 2^x round to the same binary32 in every mode (`Mathri.F32.roundAt_cell`). That is the
criterion. It holds for both reductions, `k = ⌊64x⌋` and `k = ⌈64x⌉`, which the modes choose between.

Two kinds of inputs cannot meet it:

- **Hard inputs**: 2^x lies within `4ε·2^x` of the grid, so `Q·(1 ± ε)` cannot fit in its cell. For these the
  generator falls back to RLIBM's exact constraint. For each mode, it finds by bisection the binary64
  values of q for which the program returns the right result, and subtracts Horner's error in that mode.
  The proof runs the program on these inputs, mode by mode. Its `y` may also land on the end of
  the cell that rounds like the interior: the lower end rounding down or toward zero, the upper
  end rounding up or away (`Mathri.F32.roundAt_cell_closed`).
- **Exceptions**: hard inputs where the exact interval leaves out the target `2^x/te - 1`, or holds it
  within 0.5 U of an end (U = 2^-50). Here 2^x lies within half a binary64 ulp of a binary32
  midpoint. `te + te·q` then rounds to the midpoint itself for every q near the target, and the
  final rounding to nearest goes by the midpoint's tie rule, not by the side of 2^x. No polynomial
  fixes that near r = 0, where `P(r) ≈ c1·r` cannot move. The program returns, for these inputs, a
  binary64 inside the cell of 2^x. That value rounds right in every mode.

## How the coefficients are found

[`tools/cellpoly`](../tools/cellpoly) (`tools/cellpoly/run.sh exp2f --deg 5 --out FILE.c`) follows RLIBM's loop.

The changes made for mathri:

1. **The oracle is the reference tables.** Every binary32 function already has a table of `RN(f(x))`
   and the side of f(x) for every input ([tests/reftab.h](../tests/reftab.h)). That gives the result in
   every mode and the cell of f(x). No MPFR pass is needed. The generator reads the table through
   `reftab.h` itself (`tools/cellpoly/shim.c`).
2. **The rows.** Most rows come from the criterion: the interval of P(r) for which `Q·(1 ± ε)` lies in
   the cell. Inputs with the same r intersect their intervals. Hard inputs add one exact row per mode
   (see above), or become exceptions.
3. **Rounding modes are emulated, not switched.** Every binary64 operation in mode m is the
   round-to-nearest result corrected by the sign of its exact error (`two_sum`, `two_prod`), and the
   conversion likewise (`src/fp.rs`), for all six modes. The generator never touches the
   floating-point environment. The C test runs the printed C in the hardware's modes, so the two
   check each other.
4. **The LP is posed for a floating-point solver.** The rows must be met to about 2<sup>-50</sup>, far below
   SoPlex's tolerances. So the unknowns are corrections to the previous coefficients in units of
   `U = 2^-50` at the edge of the domain, `ck = ak + δk·U/R^k`, and so are the rows. The residuals
   `lo - A(r)` are computed in double-double. The objective is the smallest margin, weighted by
   `4|r|/R` within [1/16, 1]. Near 0 the polynomial can move by only about |r|/R of a unit. Without
   the floor, one row near 0 that no polynomial meets loosens every other row by up to 1/ω units.
   That is how the exceptions were found: an LP margin of -180 U, against -0.06 U for a plain
   Chebyshev fit on the same rows (`CELLPOLY_PROBE=c1,…,c5` prints a polynomial's margins).
   The `soplex-rs` build has no exact rational mode, and none is needed: every candidate is
   checked on every input in all six modes.
5. **Cost.** A check of all inputs in six modes takes about 45 s on 16 threads. The LP is the part
   that runs on one thread, so at most 1000 failing inputs join the sample per iteration, evenly
   spread over the sorted list of all failures.
6. **Determinism.** The rows go to the LP in the order of their reduced input, and the failures are
   collected whole before the sample grows, so the output does not depend on the threads' schedule:
   two runs print the same C.
7. **The domain** leaves out `x = -150`: the reference table holds `RN(f)` and the side of f, which
   cannot express that f is a midpoint. The kernel is exact there whatever the polynomial.

## Results

`exp2f` at degree 5 (`tools/cellpoly/run.sh exp2f --deg 5 --out …`, sample of 4000 inputs, seed 1) converges
in 5 iterations with 11398 reduced inputs, at an LP margin of 0.60 U (each iteration about 45 s). The
program is [`tools/cellpoly/generated/exp2f.c`](../tools/cellpoly/generated/exp2f.c):

    c1 = 0x1.62e42fefa3deap-1   c2 = 0x1.ebfbdff7f778bp-3   c3 = 0x1.c6b08c713a0bcp-5
    c4 = 0x1.3b2b42d00b0c7p-7   c5 = 0x1.5ef1437c9e91bp-10

- `|P(r) - (2^r - 1)| ≤ 2^-50.19` (on `|r| ≤ 1/64`, 3.51·2<sup>-52</sup> against the Taylor
  polynomial), and `|Q/2^x - 1| ≤ 2^-50.06` on the inputs with the table's error.
- 2 hard inputs (`b50a7fae bc768e1a`), where the program is right in every mode without meeting
  the criterion.
- 10 exceptions: `3a07857c 3b429d37 3c02a9ad 3ea7097a b52d1f9a b6a477af b8d3d026 baec2b40
  bcf3a937 bf2c7b43`.
- 27 inputs with 2^x within 2<sup>-49</sup>·2^x of the grid (1656 within 2<sup>-44</sup>), the hard inputs and the
  exceptions among them.

[`tests/exhaustive_cellpoly.c`](../tests/exhaustive_cellpoly.c) runs it compiled (GCC, `-frounding-math`) in
the hardware's four modes on all 2<sup>32</sup> words: 0 wrong in RN, RD, RU and RZ.

Throughput on an AMD Ryzen 7 9700X (x86-64, GCC 15 `-O2 -march=native`), ns per call over
`x ∈ [0, 16)`, `exhaustive_cellpoly 0 1`, the minimum of three alternating runs (`*`: the runs differ
by more than 15%, here from a slow first run):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| previous prototype (truncated k, no exceptions) | 2.48* | 2.45* | 2.45* | 2.51* |
| `mathri_cellpoly_exp2f` | 1.52* | 1.56 | 1.58 | 1.55 |

`mathri_exp2f_cr` took 2.1 ns in RN and 22–23 ns in the directed modes on the same machine.

## The proof

`Mathri.Exp2.F32.CR.Gen.spec`, for each of FloatLib's six modes m: on every finite x the program
run in m returns the rounding of 2^x in m (`F32.IsRound`: overflow, and the sign of a zero, as
IEEE 754 has them), and NaN, +inf and -inf give NaN, +inf and +0. It depends on Lean's three axioms
and `Mathri.TMD.exp2f_cell`, which the optional target `MathriTMD` proves in the kernel
([docs/exp2f.md](exp2f.md#correct-rounding)): there `MathriTMD.exp2f_cr` rests on Lean's axioms
alone.

- **The axiom** ([`CR/TMD.lean`](../Mathri/Exp2/F32/CR/TMD.lean)): for finite non-integer x with
  `-150 < x < 128` and `2^-26 ≤ |x|`, 2^x lies in a cell of the 25-bit grid with a margin of
  2<sup>-49</sup>·2^x, unless x is listed with its cell (37 inputs). `tools/tmd/tmd_exp2f cell 1 49`
  decides it with MPFR. It lists more inputs than the generator's 27 within
  2<sup>-49</sup>: it counts both ends of the interval and rounds outward.
- **The rounding lemma** ([`Mathri/F32/Cell.lean`](../Mathri/F32/Cell.lean)): a real strictly inside
  the cell `n` rounds in the mode m to `g25 (cellSel m n)`; rounding down or toward zero so does the
  lower end, up or away the upper end. Rounding a positive binary64 to binary32 in any mode is
  `IsRound` when it rounds like a positive v ([`Mathri/F64/ModeRound.lean`](../Mathri/F64/ModeRound.lean)).
- **What every CellPoly program shares** ([`Mathri/F32/CellPoly.lean`](../Mathri/F32/CellPoly.lean)):
  the exceptions behind a perfect hash, as MathriIR and as a model, and the rational checks of a
  generated instance (an exception's `z` in its cell, a hard input's result in each mode).
  A slot of the hash holds a key and, where the hash has 1024 slots or more, a number of 8 or 16 bits:
  the index of its `z` in a dense table (`cpValIR`), which only a listed input reads.
- **The kernel** (`CR/Fn.lean`, `CR/Err.lean`): the MathriIR program runs as its model, and
  `|y - Q| ≤ 2^-51·Q` in every mode for both reductions, with `y = Q` at `r = 0`.
- **The accuracy of Q** (`CR/Poly.lean`): `|Q - 2^x| ≤ 19·2^-54·2^x`, from the polynomial within
  2<sup>-50</sup> of the Taylor polynomial of degree 9 of `exp(r·ln2Lo)` (FloatLib's `interval`, on the
  polynomial expanded into monomials), the Taylor remainder, and the table. With the kernel's error,
  `|y - 2^x| ≤ 7·2^-52·2^x`, inside the axiom's margin.
- **The listed inputs** (`CR/Near.lean`, `CR/Spec.lean`): a rational check that `Q·(1 ± 2^-51)`
  lies in the listed cell for both reductions; the hard inputs' `y` in six modes, by evaluation
  (`float_decide`) and against the cell; the exceptions' z in the cell.
- **The rest** (`CR/Tiny.lean`, `CR/Spec.lean`): `rnd(1 + x)` for `|x| < 2^-26`, the integers
  (`y = 2^x` exactly, as `T[0] = 1`), overflow and underflow in each mode, and the non-finite inputs.
- **The instance** ([`Gen.lean`](../Mathri/Exp2/F32/CR/Gen.lean)) is written by
  `tools/gen/exp/gen_exp2f_cr.py` from the C, whose header lists the hard inputs with their six `y`. The
  kernel checks every word in it; it compiles in about 12 s.

## Next steps

- The generator does not bound `|P(r) - (2^r - 1)|`, which the proof needs below 2<sup>-50</sup> (here
  3.51·2<sup>-52</sup>). Rows for it would keep a new polynomial inside the proof's budget; today only
  the instance's `interval` check would catch it.

- FMA: Horner's scheme with FMA, and Estrin's scheme (CGO 2023), need an exact emulation of FMA in
  the directed modes (the sign of `a·b + c - RN(a·b + c)`).
- The other functions. `sinhf` and the others need a reduction that the proof bounds in every
  mode, as for `expf` (rounded in the caller's mode) and `log2f` (exact in every mode). `sinf`,
  `cosf` and `tanf` also need Payne–Hanek reduction in every mode.
- Piecewise polynomials, split by bits of r (RLIBM-32), for the functions where one polynomial is
  not enough.
- SPMD versions: the program has no branch on the main path besides the special inputs.
