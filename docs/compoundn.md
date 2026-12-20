# `mathri_compoundnf_*`: the compound interest

`compoundn(x, n)` of C23 (7.12.7.2, F.10.4.2) computes `(1 + x)^n` for an `int64_t n`. mathri has
it in binary32 (`compoundnf`). The binary64 `compoundn` is not yet available.

## What is proved

The promise is in `Mathri/Compoundn/Spec.lean`.

On the domain, a `_pN` program is within `2^p` ulp of `(1 + x)^n`. Where a value within `2^p` ulp
lies beyond the largest finite value, it returns `+∞` instead (`CompoundnSpec32`). The domain is a
finite `x > -1` with `x ≠ 0`, and `n ≠ 0`.

Every other input gets the value Annex F gives (`CompoundnEnds`), which is also what MPFR's
`mpfr_compound_si` returns:

- `n = 0` gives `1` for `x ≥ -1` and for a NaN;
- `x = ±0` gives `1`;
- `x = -1` gives `+∞` for `n < 0` (a pole, raising divide-by-zero) and `+0` for `n > 0`;
- `x = +∞` gives `+∞` for `n > 0` and `+0` for `n < 0`;
- `x < -1`, including `-∞`, gives a NaN, even for `n = 0`.

## No correctly rounded `compoundnf`

`compoundnf` has no `_cr`. Its `noCR` says so (`Family.noCR`), and `mathri.h` declares only
`p0` … `p22`.

A TMD axiom would have to come from a search of the hardest cases, and no such search is feasible.
- For tiny `x`, `(1 + x)^n` stays strictly between rounding to `1` and leaving the range whenever
  `2^-25 ≲ |n·x| ≲ 104`. For example, every `x` in `[2^-60, 2^-59)` with `n` from `2^35` to `2^63`
  qualifies.
- That gives about `2^88` pairs. Of those, about `2^13` are expected within `2^-100` of a midpoint.
  So an axiom of the precedents' strength is expected to be false, and no search could certify one.
- CORE-MATH's `compoundf` avoids this only because its exponent is a binary32 `y`, not an
  `int64_t n`.

The same holds for a binary64 `compoundn`, with no search at all.

## Programs

The programs are in `Mathri/Compoundn/F32`.

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`:

    L = log2(1 + x)      the arms of log2p1f_cr around the FMA-free kernel of log2f_cr
    t = RN((double)n · L)
    t < -151             → +0, raising underflow
    t ≥ 128              → +∞, raising overflow
    otherwise            → RN32(E), E ≈ 2^t

How the core is computed:
- `L` is within `2^-48·|log2(1 + x)|` of `log2(1 + x)` (`Mathri.Log2p1.lpCR_arm`).
- `(double)n` is within `2^-53` of `n` relatively, so `|t - n·log2(1 + x)| ≤ 2^-47·|n·log2(1 + x)| + 2^-190` (`cm_t_real`).
- In the middle range this is below `2^-39` (`cm_cases`).
- `E` comes from the FMA core of `powf_p0` (`Mathri.Pow.pqCoreF`, within `2^-35`). Without FMA it comes from the Estrin core of `powf` (`Mathri.Pow.pwE2Core`, within `3·2^-53`).
- `E` is within `2^-25` of `(1 + x)^n` relatively, which faithful rounding needs (`cmMag_p0`).

The arms are one C function (`compoundnf_log2p1`) and the kernel another (`compoundnf_ker`), each
with a `_nofma` twin in the FMA-free program.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0`;
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0NoFma`.

## Tests

- `tests/random_compoundn.c`, and `tests/random_compoundn64.c` for binary64: against MPFR's
  `mpfr_compound_si`. The pairs are random, plus aimed ones:
  - tiny `x` with large `n`, across the whole result range;
  - exact powers of two (`x = 2^k - 1`);
  - `x` near `-1`.
- `tests/flags_sample.c` with `-DCOMPOUND`, using `POLE=6` for the pole at `(-1, n < 0)`.
