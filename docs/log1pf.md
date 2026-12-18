# `mathri_log1pf_*`: binary32 `log(1 + x)`

C23 also names it `logp1f`: every `mathri_log1pf_<a>` is also exported as `mathri_logp1f_<a>`, the same program (`MathriEmit.aliases`).

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `_cr` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `log1pf` | 42.3 / 7.0 | 41.9 / 7.0 | 41.9 / 7.0 | 41.9 / 7.0 |
| `mathri_log1pf_cr` | 57.6 / 9.1<br>(57.6 / 9.1) | 58.0 / 9.1<br>(57.6 / 9.0) | 57.9 / 9.1<br>(57.5 / 9.1) | 58.0 / 9.0<br>(57.6 / 9.1) |
| `mathri_log1pf_cr_x4` | 73.1 / 7.6<br>(72.7 / 7.7) | 73.1 / 7.7<br>(73.2 / 7.6) | 73.1 / 7.5<br>(73.3 / 7.6) | 73.5 / 7.7<br>(73.2 / 7.6) |
| `mathri_log1pf_cr_x8` | 107 / 7.7<br>(106 / 7.5) | 105 / 7.5<br>(105 / 7.5) | 106 / 7.6<br>(107 / 7.7) | 105 / 7.5<br>(107 / 7.6) |
| `mathri_log1pf_cr_x16` | 147 / 7.7<br>(147 / 7.5) | 148 / 7.4<br>(147 / 7.6) | 146 / 7.4<br>(146 / 7.5) | 146 / 7.4<br>(147 / 7.4) |
| `mathri_log1pf_p0` | 47.8 / 7.0<br>(51.6 / 7.5) | 60.3 / 8.0<br>(63.7 / 9.1) | 60.3 / 8.0<br>(63.7 / 9.0) | 60.3 / 8.0<br>(63.7 / 9.1) |
| `mathri_log1pf_p0_x4` | 63.3 / 5.5<br>(66.0 / 6.1) | 75.5 / 7.9<br>(80.2 / 8.7) | 75.2 / 8.0<br>(80.0 / 8.7) | 75.9 / 7.9<br>(80.4 / 8.7) |
| `mathri_log1pf_p0_x8` | 87.7 / 5.7<br>(91.4 / 5.9) | 110 / 7.6<br>(116 / 8.4) | 110 / 7.6<br>(115 / 8.4) | 110 / 7.7<br>(114 / 8.3) |
| `mathri_log1pf_p0_x16` | 111 / 5.3<br>(123 / 5.9) | 142 / 7.3<br>(151 / 7.7) | 143 / 7.3<br>(151 / 7.8) | 143 / 7.3<br>(152 / 7.8) |

## Programs

Every operation of the kernels below is binary64 and rounds in the caller's mode. `X` is `x` in
binary64, `ux` the word of `x`, `a = |x|`.

### `mathri_log1pf_cr` (CellPoly, one program for every mode, no FMA)

`Mathri/Log1p/F32/CR/Fn.lean`:

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction below, then
                        r = (m - tj)·IT[j],  kd = e
                        s = r + r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·c6)    Estrin
                        K = (kd·L2H + LH[j]) + ((kd·L2L + LL[j]) + s)
                        rnd(K), behind the exceptions
    a < 2^-25:          rnd(X·(x > 0 ? 1 - 2^-26 : 1 + 2^-26))       exact product
    +∞: +∞;  -1: x / +0 = -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **The reduction** (`Mathri/Log1p/F32/FastRed.lean`, `lpFastRed_spec`), shared with `p0`, has no
  division: `z = 1 + X` (exact below `2^52`), `ur = bits(z) + 2^44` gives `e` and the 7-bit index
  `j`, `m = z·2^-e` and `tj = 1 + j/128`; `m - tj` is exact (Sterbenz) and `r` within
  `2·2^-52` of `(m - tj)/tj`, relatively. For `e = j = 0`, `r = x` exactly and the table terms are 0,
  so small `x` needs no branch of its own.
* The tables `IT`, `LH`, `LL`, `L2H`, `L2L` and the coefficients are those of the CellPoly `atanhf`
  ([asinhf.md](asinhf.md#cellpoly); `atanhfW`). Nothing is copied.
* The exceptions are keyed on the whole word, since `log1p` is not odd: a 64-slot perfect hash
  (`Mathri.Asinh.cpExcS`).

**Error.**

* **Tiny path** (`Mathri/Log1p/F32/CR/Tiny.lean`). For `x > 0`,
  `x(1 - 2^-25) < log(1 + x) < x`; for `x < 0`, `|x| < |log(1 + x)| < |x|(1 + 2^-25)`. In each
  case the cell of the 25-bit grid next to `|x|` holds both `|log(1 + x)|` and the exact product,
  so the conversion rounds as `log(1 + x)` does (`lpTiny_pos`, `lpTiny_neg`).
* **Main path**: `K` is within the axiom's margin `3·2^-50·|log(1 + x)|` (`lpKer_ok`,
  `CR/Spec.lean`).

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

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction of _cr, then
                        s = r + r²·((-1/2 + r·C3) + r²·(-1/4))       C3 = RN(1/3)
                        rndB((kd·L2H + LH[j]) + s)
    a < 2^-25:          x
    the ends as in _cr, returning the constants and raising no flags

* With FMA the polynomial and `kd·L2H + LH[j]` are FMAs; the FMA-free variant rounds each product.
* `rndB` is `Mathri.F32.rndBIR`, a binary32 at least as close as RN in any mode.
* The program is faithful in every mode, with no mode switch.
* Error:
  - the main path is within `2^-28·|log(1 + x)|` (`log1pfP0Fma_ok`, `log1pfP0Nf_ok` in
    `P0/Spec.lean`);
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
| `log1pf_p0` (FMA) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
| `log1pf_p0` (FMA-free) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
