#!/usr/bin/env python3
"""The tables of the uniform form of the binary32 `betainc_reg` for a, b >= 8 (docs/betainc_reg.md): writes
Mathri/Special/BetaincReg/UniData.lean.

With c = 1/a + 1/b, m = (b-a)/(a+b), w = (x b - y a)/(x b + y a), y = 1-x and E = a log(a/((a+b)x)) + b log(b/((a+b)y)):

    I_x(a, b) = erfc(sqrt E)/2 + e^-E sqrt(c/(2 pi)) S(c, m, w),   w <= 0.

sT   S for |w| <= 1/3, 2^80 times the binary64 coefficients of the program: sT[i][k][l] for c^i w^k m^l
yT   2^60 |w| sqrt(2/(c E)): yT[k][l] for w^k m^l
gT   2^50 G(r)/(G(a) G(b)), G(z) = Gamma(z) (e/z)^z sqrt(z/(2 pi)), r = a+b: gT[i][l] for c^i m^l
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/gamma/gen_betainc.py
"""
import mpmath as mp

mp.mp.dps = 40
W = mp.mpf(1) / 3
OUT = 'Mathri/Special/BetaincReg/UniData.lean'


def cf(a, b, x, n):
    """x^a y^b/(a B(a, b)) times this is I_x(a, b): the fraction DLMF 8.17.22 from its 2n-th term back."""
    f = mp.mpf(0)
    for k in range(2 * n, 0, -1):
        i = k // 2
        d = (i * (b - i) * x / ((a + 2 * i - 1) * (a + 2 * i)) if k % 2 == 0 else
             -(a + i) * (a + b + i) * x / ((a + 2 * i) * (a + 2 * i + 1)))
        f = d / (1 + f)
    return 1 / (1 + f)


def s_true(c, m, w):
    p, q = (1 - m) / 2, (1 + m) / 2
    a, b = 1 / (c * q), 1 / (c * p)
    o = a / b * (1 + w) / (1 - w)
    x, y = o / (1 + o), 1 / (1 + o)
    e = a * mp.log(p / x) + b * mp.log(q / y)
    d = mp.exp(a * mp.log(p) + b * mp.log(q) - mp.loggamma(a) - mp.loggamma(b) + mp.loggamma(a + b))
    n = int(60 + 12 * mp.sqrt(max(min(a, b), 20)))
    h = mp.exp(e) * mp.erfc(mp.sqrt(e)) / 2
    v = d / a * cf(a, b, x, n) - h if w <= 0 else h - d / b * cf(b, a, y, n)
    return v * mp.sqrt(2 * mp.pi / c)


def y_true(m, w):
    p, q = (1 - m) / 2, (1 + m) / 2
    if abs(w) < mp.mpf(10) ** -12:
        return mp.mpf(1)
    return abs(w) * mp.sqrt(2 / ((mp.log(1 - m * w) - mp.log(1 + w)) / q + (mp.log(1 - m * w) - mp.log(1 - w)) / p))


def star(u):
    """G(1/u)."""
    if u < mp.mpf(10) ** -12:
        return 1 + u / 12
    z = 1 / u
    return mp.exp(mp.loggamma(z) - (z - 0.5) * mp.log(z) + z) / mp.sqrt(2 * mp.pi)


def nodes(n):
    return [mp.cos(mp.pi * (k + 0.5) / n) for k in range(n)]


def cheb(f, ns):
    """The coefficients in products of Chebyshev polynomials on [-1, 1]^3."""
    xs = [nodes(n) for n in ns]
    t = {(i, j, k): f(xs[0][i], xs[1][j], xs[2][k]) for i in range(ns[0]) for j in range(ns[1]) for k in range(ns[2])}
    for ax, n in enumerate(ns):
        c = [[(1 if q == 0 else 2) * mp.cos(q * mp.pi * (k + 0.5) / n) / n for k in range(n)] for q in range(n)]
        t = {key: sum(c[key[ax]][k] * t[key[:ax] + (k,) + key[ax + 1:]] for k in range(n)) for key in t}
    return t


def powers(cs, lo, hi):
    """Chebyshev coefficients in t = (2x-lo-hi)/(hi-lo) to powers of x."""
    n = len(cs)
    al, be = 2 / (hi - lo), -(hi + lo) / (hi - lo)

    def lin(p, u, v):
        r = [v * z for z in p] + [mp.mpf(0)]
        for i, z in enumerate(p):
            r[i + 1] += u * z
        return r
    r = [mp.mpf(0)] * n
    t0, t1 = [mp.mpf(1)], [be, al]
    for c in cs:
        for i, z in enumerate(t0):
            r[i] += c * z
        t2 = lin(t1, 2 * al, 2 * be)
        for i, z in enumerate(t0):
            t2[i] -= z
        t0, t1 = t1, t2
    return r


def monomials(t, ns, iv):
    for ax, n in enumerate(ns):
        g = {}
        for key in {k[:ax] + (0,) + k[ax + 1:] for k in t}:
            r = powers([t.get(key[:ax] + (q,) + key[ax + 1:], mp.mpf(0)) for q in range(n)], *iv[ax])
            for q in range(n):
                if r[q] != 0:
                    g[key[:ax] + (q,) + key[ax + 1:]] = r[q]
        t = g
    return t


def prune(t, tol, ok):
    """Drop the smallest coefficients, their magnitudes up to tol in all."""
    acc, r = mp.mpf(0), dict(t)
    for v, k in sorted((abs(v), k) for k, v in t.items()):
        if ok(k):
            acc += v
            if acc > tol:
                break
        del r[k]
    return r


def row(r):
    r = list(r)
    while r and r[-1] == 0:
        r.pop()
    return r


def lean(name, doc, v):
    def show(x):
        return '[' + ', '.join(show(z) if isinstance(z, list) else str(z) for z in x) + ']'
    ty = 'ℤ'
    z = v
    while isinstance(z, list):
        ty = 'List %s' % (ty if ' ' not in ty else '(%s)' % ty)
        z = next(q for q in z if q != [])
    out, line = [], ''
    for tok in ('def %s : %s := %s' % (name, ty, show(v))).split(' '):
        if len(line) + len(tok) + 1 > 128:
            out.append(line)
            line = '  ' + tok
        else:
            line = line + ' ' + tok if line else tok
    return '/-- %s -/\n%s\n' % (doc, '\n'.join(out + [line]))


def main():
    one, q4 = mp.mpf(1), mp.mpf(1) / 4
    ns = (6, 13, 11)
    t = cheb(lambda c, m, w: s_true((1 + c) / 8, m, W * w + mp.mpf(10) ** -9), ns)
    t = monomials(prune(t, mp.mpf(2) ** -30, lambda k: (k[1] + k[2]) % 2 == 1), ns, ((0, q4), (-one, one), (-W, W)))
    t = {k: float(v) for k, v in t.items()
         if abs(v) * q4 ** k[0] * W ** k[2] > mp.mpf(2) ** -40 and (k[1] + k[2]) % 2 == 1}
    s = [[row(int(mp.mpf(t.get((i, l, k), 0)) * 2 ** 80) for l in range(13)) for k in range(11)] for i in range(6)]
    assert all(mp.mpf(v) * 2 ** 80 == int(mp.mpf(v) * 2 ** 80) for v in t.values())
    print('S: %d coefficients' % len(t))
    ns = (20, 20, 1)
    y = monomials(prune(cheb(lambda w, m, _: y_true(m, W * w), ns), mp.mpf(2) ** -37, lambda k: (k[0] + k[1]) % 2 == 0), ns,
                  ((-W, W), (-one, one), (-one, one)))
    n = max(k[0] for k in y) + 1
    yt = [row(int(mp.nint(y.get((i, l, 0), 0) * 2 ** 60)) if (i + l) % 2 == 0 else 0 for l in range(20)) for i in range(n)]
    ns = (10, 14, 1)
    g = monomials(prune(cheb(lambda c, m, _: star((1 + c) / 8 * (1 - m * m) / 4) / star((1 + c) / 8 * (1 + m) / 2)
                             / star((1 + c) / 8 * (1 - m) / 2), ns), mp.mpf(2) ** -36, lambda k: k[1] % 2 == 0), ns,
                  ((0, q4), (-one, one), (-one, one)))
    n = max(k[0] for k in g) + 1
    gt = [row(int(mp.nint(g.get((i, l, 0), 0) * 2 ** 50)) if l % 2 == 0 else 0 for l in range(14)) for i in range(n)]
    print('y: %d rows of %d, G: %d of %d' % (len(yt), max(map(len, yt)), len(gt), max(map(len, gt))))
    head = '''/-
Generated by `tools/gen/gamma/gen_betainc.py`; do not edit.
The tables of the uniform form of `I_x(a, b)`, `a, b ≥ 8`, in `c = 1/a + 1/b`, `m = (b-a)/(a+b)` and
`w = (x·b - (1-x)·a)/(x·b + (1-x)·a)`, `|w| ≤ 1/3`.
-/
module

public import Mathri.Special.BetaincReg.Dual

@[expose] public section

namespace Mathri.Special.BetaincReg

'''
    body = '\n'.join([
        lean('sT', '`2^80·S`: `c^i·w^k·m^l`.', s),
        lean('yT', '`2^60·|w|·√(2/(c·E))`: `w^k·m^l`.', yt),
        lean('gT', '`2^50·G(a+b)/(G(a)·G(b))`: `c^i·m^l`.', gt)])
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(head + body + '\nend Mathri.Special.BetaincReg\n')


if __name__ == '__main__':
    main()
