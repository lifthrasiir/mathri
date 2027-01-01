"""The cell tables of `asinhf` and `acoshf` (docs/asinhf.md): polynomials that interpolate the
function at the Chebyshev nodes of a cell, scaled by `1 - eps`, so that `r <= f <= r·(1 + 2·eps)`.

* asinh, `2^-4 <= a < 8`: 16 cells a binade, 7 binades, degree 5 in `d = a - ac`,
  eps = 2^-38;
* G(x) = acosh(x) / sqrt(x - 1), `1 <= x < 8`: 64 cells a binade, 3 binades, degree 3 in `d = x - xc`,
  eps = 2^-36.

`ac`, `xc` are the centres of the cells.
"""
import mpmath as mp

from log32_lk import hexf, rn  # noqa: F401

mp.mp.prec = 300
EPS_ASINH = mp.mpf(2) ** -38
EPS_ACOSH = mp.mpf(2) ** -36


def G(x):
    t = x - 1
    if t < mp.mpf(2) ** -90:
        return mp.sqrt(2)
    return 2 * mp.asinh(mp.sqrt(t / 2)) / mp.sqrt(t)


def interpolate(f, c, h, n):
    """The coefficients of the polynomial of degree `n - 1` in `d` through `f(c + d)` at the `n`
    Chebyshev nodes of `[-h, h]`."""
    xs = [h * mp.cos((2 * k + 1) * mp.pi / (2 * n)) for k in range(n)]
    A = mp.matrix(n, n)
    b = mp.matrix(n, 1)
    for i, x in enumerate(xs):
        for k in range(n):
            A[i, k] = (x / h) ** k
        b[i] = f(c + x)
    s = mp.lu_solve(A, b)
    return [s[k] / h ** k for k in range(n)]


def cells(e0, binades, per):
    """The (centre, half width) of the cells from `2^e0` on."""
    for e in range(binades):
        w = mp.mpf(2) ** (e0 + e) / per
        for j in range(per):
            yield mp.mpf(2) ** (e0 + e) + (j + mp.mpf(1) / 2) * w, w / 2


def asinh_rows():
    return [[rn((1 - EPS_ASINH) * c) for c in interpolate(mp.asinh, c, h, 6)] for c, h in cells(-4, 7, 16)]


def acosh_rows():
    return [[rn((1 - EPS_ACOSH) * c) for c in interpolate(G, c, h, 4)] for c, h in cells(0, 3, 64)]


if __name__ == '__main__':
    mp.mp.prec = 120
    for name, eps, f, rows, cs in (('asinh', EPS_ASINH, mp.asinh, asinh_rows(), cells(-4, 7, 16)),
                              ('acosh', EPS_ACOSH, G, acosh_rows(), cells(0, 3, 64))):
        worst = [mp.inf, -mp.inf]
        for row, (c, h) in zip(rows, cs):
            for i in range(-20, 21):
                d = h * i / 20
                p = sum(a * d ** k for k, a in enumerate(row))
                e = (f(c + d) / p - 1) / eps   # must lie in (0, 2)
                worst = [min(worst[0], e), max(worst[1], e)]
        print(name, len(rows), [mp.nstr(w, 4) for w in worst])
