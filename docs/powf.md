# `mathri_powf_*`, `mathri_pownf_*`, `mathri_powrf_*`: binary32 powers

`powf(x, y)`, `pownf(x, n)` (`n` a `long long`) and `powrf(x, y)` of C23 (F.10.4.5–F.10.4.7). No public names yet: `mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0` exist as work versions, and the public names will come with the correctly rounded programs.

## What is proved

`Mathri/Pow/Spec.lean`. The real value is `powR x y`: `|x|^y` (`Real.rpow`), negated for `x < 0` and `y` an odd integer. On its domain, a program is within `2^p` ulp of `powR x y` (`Close32`), or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite binary32. The domain is:

* `powf`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom32`);
* `pownf`: finite `x ≠ 0`, with `x^n` as a `zpow`;
* `powrf`: finite `x > 0` and `y` (`PowrDom32`).

Every other input gets the value Annex F gives (`PowEnds32`, `PownEnds32`, `PowrEnds32`), and the flags are checked by `tests/flags_sample.c`. `powr(+1, y)` is `1` for finite `y` only. So `powr(+1, NaN)` is NaN, where MPFR's `mpfr_powr` applies `pow`'s rule and returns `1`.

## Programs

`Mathri/Pow/F32/Fn.lean`. The three functions share one core, `pwMag`, which reads the word `ax` of `|x|` (finite, nonzero) and the exponent as a binary64 `yd`:

    L = log2|x|        the binary64 kernel of log2f (Mathri.Log2.l2KerF)
    t = RN(yd·L)
    t < -151           → +0, raising underflow
    t ≥ 128            → +∞, raising overflow
    otherwise          → E ≈ 2^t from the core of exp2f, then the tail on E

The faithful tail is `RN32(E)`. For `|yd| ≤ 2^128`, `|t - y·log2|x|| ≤ 2^-42` on the middle range (`pwT_spec` in `Kernel.lean`), and `E` is within `2^-41` of `|x|^y` relatively (`pwCore_spec`). Larger exponents only reach the two ends (`pwMag_big` in `PownBig.lean`): for `x ≠ 1`, `|log2 x| ≥ 2^-24`.

The shells (`Shell.lean`, `ShellN.lean`, `ShellR.lean`) handle the special values, the sign, and whether `y` is an integer and odd, from its word (`Word.lean`). `pownf` converts `n` to binary64. That conversion is exact for `|n| < 2^53`. Above it, the result is `0` or `±∞` whatever the rounding (`pwMag_big`).

`mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0` are faithful with no axiom (`Mathri/Pow/F32/P0/Spec.lean`, `Inst.lean`). They use the tables and coefficients of `log2f` and `exp2f` (`Mathri.Log2.F32.Inst`, `Mathri.Exp2.F32.Inst`).

`pownf` is the only function of a float and a `long long` (`IR.Fn2N`, `Kind.f32n`). Its body reads `n` as a 64-bit word, which the C function copies from its `long long` parameter. Its SPMD versions take `n` as `mathri_i64xL`, the vector of `L` `int64_t`, whatever the lanes of the float.

## Correct rounding (planned)

CORE-MATH's `powf` never fails. It rests on an exhaustive search for hard cases (`src/binary32/pow/worst.c`, logged in `powf.wc`): every `x`, and every `y` from about `-1.62·2^30` to `-2^-32/ln 2` and from about `1.24·2^-32` to `1.62·2^30`, listing every pair with 44 or more identical bits after the round bit. Smaller `|y|` give `|y·ln x| ≤ 2^-25` and round to `1`. Larger `|y|` give `0` or `±∞`. Both are left to proof. The correctly rounded program will rest on a TMD axiom from that search, as the other functions do. Exact and midpoint results are decided exactly, not by the axiom. `pownf` with `n` not a binary32, between `2^24` and about `2^31` in magnitude, lies outside the search.
