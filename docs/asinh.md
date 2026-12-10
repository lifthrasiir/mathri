# `mathri_asinh_*`, `mathri_acosh_*`, `mathri_atanh_*`: binary64 inverse hyperbolic functions

Only the faithful programs `mathri_asinh_p0`, `mathri_acosh_p0` and `mathri_atanh_p0` exist so far. They are work versions: [`MathriEmit.lean`](../MathriEmit.lean) prints them only with `MATHRI_IMPLS`, for tests and measurements, and a family whose ladder is empty has no public names until it has a program for every accuracy, a correctly rounded one included (`asinh`, `acosh` and `atanh` in [`Mathri/Registry.lean`](../Mathri/Registry.lean): "no public names until `asinh_cr`", and so on). There is no `_cr` function and no TMD axiom yet. The programs need an FMA and have no FMA-free variant: they exist only with hardware FMA.

## Programs

The three functions share one kernel, the logarithm of a double-double, and differ in the double-double they take it of. The result is faithful with no axiom (`asinh64F_faithful`, `acosh64F_faithful` and `atanh64F_faithful` in `Mathri/Asinh/F64/Spec.lean`, `AcoshSpec.lean` and `AtanhSpec.lean`, given the kernel data of the binary64 `log2`; the programs are `Mathri.Asinh.F64.Inst`). The promises are `AsinhSpec64`, `AcoshSpec64` and `AtanhSpec64` with `p = 0`.

### The kernel

`lnAddF x c ≈ log x + c` for a normal `x > 0` and a small `c` (`Mathri/Asinh/F64/Kernel.lean`) runs the kernel of the binary64 `log2_cr` ([log2.md](log2.md), `Mathri.Log2.l64Ker`), within `37·2^-69·|log2 x|` with `|l| ≤ 2^-12·|log2 x|`, multiplies it by `LH + LL ≈ log 2` as `mathri_log` does ([log.md](log.md), `Mathri.Log.lnHead`), and adds `c` to the low part:

    (h, l) = log2's kernel on x                  no scaling: x is normal
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    y  = rh + fma(l, LH, t + c)                  ≈ log x + c

`lnDD th tl = lnAddF th (tl/th)` is `log(th + tl)` for `th ≥ 1` and `|tl| ≤ 2^-48·th`. The result is `RN(v)` for a `v` within `|log x|/2^63 + 1.01·2^-52·|c| + 2^-1000` of `log x + c` (`lnAdd_spec`), and within `log th/2^63 + |tl/th|/2^46 + 2^-999` of `log(th + tl)` (`lnDD_spec`). The real part is `lnAdd_real` in `Err.lean`: the head `rh`, `A = l·LH` and `t` of `log` are within `43·2^-69·|ℓ|` of `ℓ` (`Mathri.Log.lnTail`), `m = RN(t + c)` and `d = RN(A + m)`; `lnDD_real` takes `c = RN(tl/th)`.

### `asinh`

With `a = |x|` and the sign of `x` put back at the end (`Mathri/Asinh/F64/Fn.lean`):

    a < 2^-26:     x                                  (±0 and subnormals included)
    a < 2^25:      lnDD (th, tl)                       th + tl ≈ a + √(1 + a²)
    otherwise:     lnAddF a LH                         log a + RN(log 2)

`asinh a = a·(1 - a²/6 + …)` is within `|asinh x|/2^53` of `x` below `2^-26` (`asinh_tiny_real` in `Core.lean`), and `asinh a = log(2a) + O(a^-2)`, with `arsinh a - log(2a) ≤ 1/(4a²)`, above `2^25` (`asinh_big_real`). The reduction `a + √(1 + a²)` as a double-double, for `2^-26 ≤ a ≤ 2^25` (`Red.lean`):

    a2h = a·a,  a2l = fma(a, a, -a2h)            a2h + a2l = a² exactly
    (bg, sm) = a2h < 1 ? (1, a2h) : (a2h, 1)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = 1 + a2h exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(1 + a²)
    th = r + a,  tl = (a - (th - r)) + rl        Fast2Sum: r ≥ a

`r = RN(√sh)` is within `q/2^50` of `q = √(1 + a²)` and `r + rl` within `q/2^99` (`asinhR_spec`, from `red_r`, `red_newton`, `red_rl` in `RedErr.lean`), and `th + tl` is within `t/2^98` of `t = a + q`, with `th ≥ 1` and `|tl| ≤ th/2^48` (`asinhT_spec`); `lnDD` then gives `log(th + tl)` with `tl/th` as its correction. Before its last rounding the result is within `arsinh a/2^54` of `arsinh a` (`asinh_mid_real`, `asinh_big_real`), which is faithful (`rn_faithful`). `±∞` and NaN return `x`. The largest error measured is 0.5888 ulp.

### `acosh`

On the word `ux` of `x` (`Mathri/Asinh/F64/AcoshFn.lean`):

    x < 1, -0, -∞, NaN:     NaN
    x = 1:                  +0
    1 < x < 2^25:           lnDD (th, tl)             th + tl ≈ x + √(x² - 1)
    2^25 ≤ x < ∞:           lnAddF x LH               log x + RN(log 2)
    x = +∞:                 +∞

`acosh x ≥ 2^-26` from `x = 1 + 2^-52` up (`arcosh_ge`), and `0 ≤ log(2x) - arcosh x ≤ 1/(x + √(x² - 1))²` above `2^25` (`acosh_big_real`). With `u = x - 1`, exact, and `x² - 1 = u² + 2u` (`AcoshRed.lean`):

    a2h = u·u,  a2l = fma(u, u, -a2h)            a2h + a2l = u² exactly
    v   = u + u                                  exact
    (bg, sm) = a2h < v ? (v, a2h) : (a2h, v)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = a2h + 2u exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(x² - 1)
    th = x + r,  tl = (r - (th - x)) + rl        Fast2Sum: x ≥ r

so that the cancellation of `x² - 1` near 1 is avoided. As for `asinh`, `th + tl` is within `t/2^98` of `t = x + √(x² - 1)`, `th ≥ 1`, `|tl| ≤ th/2^48` (`acoshT_spec`, for `1 + 2^-52 ≤ x ≤ 2^25`, with `q` as small as `2^-26`: `acosh_r`, `acosh_rl`, `acosh_t64` in `AcoshRedErr.lean`), and the result before its last rounding is within `arcosh x/2^54` (`acosh_mid_real`, `acosh_big_real` in `AcoshCore.lean`). The largest error measured is 0.5814 ulp.

### `atanh`

With `a = |x|` and the sign put back (`Mathri/Asinh/F64/AtanhFn.lean`):

    a < 2^-26:     x                                  (±0 included)
    a < 1:         lnDD (q, ql)·0.5                    q + ql ≈ (1 + a)/(1 - a)
    a = 1:         ±∞
    otherwise:     NaN                                 (a > 1, ±∞, NaN)

`atanh a = a + a³/3 + …` is within `|atanh x|/2^53` of `x` below `2^-26` (`atanh_tiny_real`), and `atanh a = log((1 + a)/(1 - a))/2`. The reduction, for `2^-26 ≤ a < 1` (`AtanhRed.lean`):

    nh = 1 + a,  nl = a - (nh - 1)               Fast2Sum: nh + nl = 1 + a exactly
    dh = 1 - a,  dl = (1 - dh) - a               1 - dh is exact
    q  = nh/dh
    r  = fma(-q, dh, nh)                         nh - q·dh
    ql = fma(-q, dl, r + nl)/dh                  ≈ ((1 + a) - q·(1 - a))/(1 - a)

`1 - RN(1 - a)` is exact (Sterbenz, or `RN(1 - a) = 1 - a` from `a = 1/2` up: `atr_one_sub_exact`). The remainder `N - q·D` is about `2^-52`, so each of its roundings costs about `2^-105` against `t ≥ 1/D`, and `q + ql` is within `t/2^98` of `t = (1 + a)/(1 - a)`, with `q ≥ 1` and `|ql| ≤ q/2^48` (`atanh_div_real`, `atanhT_spec`). The logarithm is within `log t/2^54` of `log t = 2·atanh a` before its last rounding, and the halving is exact (`atanh_mid_real`, `atanh_half_ulp`). The poles `±1` give `±∞` and every other input outside `(-1, 1)` a NaN. The largest error measured is 0.6667 ulp.

### Tests

`tests/random_hyp64.c`, run by `tools/check_c64.py`, checks each function against MPFR at 256 bits, with the error in ulps of the true value compared in MPFR: on every finite `x` in the domain where the result is finite, the result must be finite and within `2^p` ulp (`p = 0` here). Its input classes are random words, `2^[-30, 60]` log-uniform, `[-30, 30]`, `1 + [-2^-10, 2^-10]`, `|x| < 2^-20`, subnormals, a thousand words either side of the branch points (`1/8`, `26`, `2^28`, `2^-26`, `1/2`, `1`, `2` and the thresholds of `sinh` and `tanh`, both signs), and fixed cases. The special inputs are checked to the bit: `acosh(1) = +0`, `acosh` of every input below 1 a NaN, `atanh(±1) = ±∞`, every `|x| > 1` a NaN, `±∞`, `±0` and NaN. The largest errors measured are 0.5888 ulp for `asinh`, 0.5814 for `acosh` and 0.6667 for `atanh`.
