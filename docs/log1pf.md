# `mathri_log1pf_*`: binary32 `log(1 + x)`

C23 also names it `logp1f`: every `mathri_log1pf_<a>` is also exported as `mathri_logp1f_<a>`, the same program (`MathriEmit.aliases`).

## Programs

Every operation of the kernels below is binary64 and rounds in the caller's mode. `X` is `x` in
binary64, `ux` the word of `x`, `a = |x|`.

### `mathri_log1pf_cr` (CellPoly, one program for every mode, no FMA)

`Mathri/Log1p/F32/CR/Fn.lean`:

    a < 2^-25:          rnd(X·(x > 0 ? 1 - 2^-26 : 1 + 2^-26))       exact product
    -1 < x < ∞:         K ≈ |log(1 + x)|, ±rnd(K) with the sign of x, behind the exceptions
        a < 2^-13:      K = |X + X²·(-1/2 + X·(C3 + X·(-1/4)))|      C3 = RN(1/3)
        otherwise:      K = L(u),  u = x > 0 ? X : -X/(1 + X)
    +∞: +∞;  -1: x / +0 = -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

The SPMD versions compute both arms of `K` and select between them.

* `L` is the logarithm of the CellPoly `atanhf` ([asinhf.md](asinhf.md#cellpoly);
  `Mathri.Asinh.cpLogM`), with its tables and polynomial (`atanhfW`). Nothing is copied.
* For `x < 0`, `1 + u = 1/(1 + x)`, so `log(1 + u) = |log(1 + x)|`. `1 + X` is exact.
* The sign comes from the sign word `s = 0 - (ux >> 31)`: `ux < s` exactly when `x < 0`.
  `Mathri.Asinh.cp_main` then runs on the key `ux`, with `s` in the role of `ux`.
* The exceptions are keyed on the whole word, since `log1p` is not odd: a 64-slot perfect hash.

**Error.**

* **Tiny path** (`Mathri/Log1p/F32/CR/Tiny.lean`). For `x > 0`,
  `x(1 - 2^-25) < log(1 + x) < x`; for `x < 0`, `|x| < |log(1 + x)| < |x|(1 + 2^-25)`. In each
  case the cell of the 25-bit grid next to `|x|` holds both `|log(1 + x)|` and the exact product,
  so the conversion rounds as `log(1 + x)` does (`lpTiny_pos`, `lpTiny_neg`).
* **Polynomial** (`CR/Small.lean`, `lpPolyM_spec`). On `2^-25 ≤ |x| < 2^-13` it is within
  `4·2^-52·|x|` of `log(1 + x)`:
  - the series to `x⁴` is within `2|x|⁵` (`Mathri.Log1p.log1p_ser4`);
  - the last addition is within `(1 + 2^-13)·2^-52·|x|`;
  - the other six roundings are within about `2^-52·x²`.
* **Log path**. `u` is within `3·2^-52` of `|log(1 + x)|`, relatively (`argM_spec`), and `L` adds
  `6.5·2^-52` (`cpLog_spec`).
* Both bounds stay within the axiom's margin `3·2^-50·|log(1 + x)|` (`lpKer_ok`).

**The axiom** `Mathri.TMD.log1pf_cell : Log1pfCell log1pfCellNear`.

* The statement is in `Mathri/Log1p/F32/CR/Cell.lean`, the list in `CR/TMD.lean`.
* It covers every finite `x > -1` with `|x| ≥ 2^-25`: either `|log(1 + x)|` lies inside a cell
  of the 25-bit grid with a margin of `3·2^-50·|log(1 + x)|`, or `x` is listed by its whole word
  with its cell. 219 inputs are listed.
* [`tools/tmd_log1pf_cell.c`](../tools/tmd_log1pf_cell.c) `3 50` decides it with MPFR: a 64-bit
  filter, then 128-bit directed enclosures. It also stops if `log(1 + x)` is exact or on the grid.
* The axiom is not proved in `MathriTMD`.

**The generator** [`tools/gen_log1pf_cr.py`](../tools/gen_log1pf_cr.py) `near.txt` writes
`CR/TMD.lean` and `CR/Gen.lean`. It evaluates the kernel at each listed input in the six modes, with
MathriIR's evaluator in a temporary Lean file:

* 188 listed inputs whose results lie strictly inside the listed cell are evaluated inputs
  (`log1pfEv`);
* the other 31 are exceptions, each with a binary64 a quarter of the way into its cell (`log1pfE`).

The kernel checks all of it: `cpExcOKS`, `cpEvalOK`, `cpEvalRun` (by `float_decide`), `cpCover` and
`cpHashOK`. `CR/Gen.lean` takes about 90 s, almost all of it in these kernel checks.

### `mathri_log1pf_p0` (FMA) and its FMA-free variant

`Mathri/Log1p/F32/P0/Fn.lean`:

    a < 2^-25:          x
    a < 2^-13:          X + (X·X)·(X·C3 - 1/2)
    otherwise:          ±|rndB(L(u))|,  u = x > 0 ? X : -X/(1 + X)

* `L` is the `log(1 + u)` of the binary32 `asinh` family (`Mathri.Asinh.lpGIR`), around `log2`'s
  binary64 kernel: with FMA `Mathri.Asinh.l64fKerIR`, without it `Mathri.Log2.l64nKerIR`.
* `rndB` is `Mathri.F32.rndBIR`, a binary32 at least as close as RN in any mode.
* The program is faithful in every mode, with no mode switch.
* The ends are as in `_cr` but return the constants, raising no flags.
* Error:
  - the small path is within `2^-28·|log(1 + x)|` (`P0/Small.lean`);
  - the main path is within `2^-28·|log(1 + x)|` (`kerG_ok`);
  - `x` itself, below `2^-25`, is within an ulp (`tiny_faithful`).

## Theorems

* `Mathri.Log1p.F32.CR.Gen.log1pf_spec m : Log1pSpec32RM m (log1pfFn.runM m)`: the rounding of
  `log(1 + x)` in each mode on every finite nonzero `x > -1`, and the ends. It depends on the axiom
  alone (`log1pfCRFn_spec`, `CR/Spec.lean`). `log1pf_cr` gives the family's `.cr` from it
  (`CR/Nearest.lean`).
* `Mathri.Log1p.F32.P0.Inst.log1pf_p0_any m` and `log1pf_p0NoFma_any m`:
  `Log1pSpec32 (….fn.runM m) 0`, with no axiom.

## Tests

Run in `~/scratch/c23/log1p`, through the printed C (`Mathri.Emit`).

* All 2^32 inputs in RN, RD, RU and RZ:
  - `_cr` against libm `log1p` in binary64, with MPFR within 2^-46 of the grid;
  - `_p0` against CORE-MATH's `cr_log1pf`, with MPFR on any disagreement.
* The scalar function against the x4, x8 and x16 SPMD versions in every mode.
* Each program built with and without `-DMATHRI_NO_FMA`.
* Flags of `_cr` on every word in the four modes:
  - invalid exactly where a non-NaN input gives NaN;
  - divide-by-zero exactly at `-1`;
  - no overflow;
  - underflow on the nonzero subnormals.

| program | wrong (RN/RD/RU/RZ) | lanes | max error |
|---|---|---|---|
| `log1pf_cr` | 0/0/0/0 | 0 | 0.5 ulp RN, 1 ulp directed |
| `log1pf_p0` (FMA) | 0/0/0/0 | 0 | 0.5 ulp |
| `log1pf_p0` (FMA-free) | 0/0/0/0 | 0 | 0.5 ulp |

## Timings

Apple M4, `~/scratch/c23/log1p/bench.c`. The figures are in ns per call: the minimum over 200
repetitions of 4096 inputs `x ∈ [-0.75, 4)` (`1 + x` for `logf`), over two alternating runs.

| function | throughput | latency |
|---|---|---|
| `log1pf_cr` | 6.1 | 33.2 |
| `log1pf_p0` (FMA) | 8.3 | 42.7 |
| `log1pf_p0` (FMA-free) | 9.3 | 42.7 |
| libm `log1pf` | 2.9 | 17.1 |
| `mathri_logf_cr` | 3.7 | 28.3 |
| `mathri_logf_p0` | 3.2 | 19.0 |
| libm `logf` | 2.4 | 14.2 |

`_cr` is faster than `_p0`: `_p0` runs the binary64 `log2` kernel in double-double, where `_cr`
needs only CellPoly's single binary64 polynomial and its exceptions. `_cr` has no FMA, so it could
serve every public name in both ladders.
