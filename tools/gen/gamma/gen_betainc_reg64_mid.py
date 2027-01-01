#!/usr/bin/env python3
"""The proof polynomials of the binary64 `betainc_reg` for one parameter at least 8 and the other at most 1: writes
Mathri/Special/BetaincReg/F64/MidData.lean, the tables of F(n, B, t) (Mathri/Special/BetaincReg/F64/MidCheck.lean) on the
intervals of t of TABLES, 2^130 times the coefficients of n^i B^j t^k, and Mathri/Special/BetaincReg/F64/Cert/Mid<Cell>.lean,
the check of each cell of CELLS by the kernel.

F is evaluated by the continued fraction of I_x at Chebyshev nodes, and the smallest coefficients of the expansion are dropped.
usage: python3 tools/gen/gamma/gen_betainc_reg64_mid.py   (needs mpmath; the tables are cached in build/betainc64/mid_*.json)
"""
import json
import os
import sys
from multiprocessing import Pool

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

DIR = 'Mathri/Special/BetaincReg/F64/'
CACHE = 'build/betainc64/'  # git ignores it; without the files the tables are computed again
NMAX = (1, 56)                       # n = 1/lambda^2 <= 4/225 for A >= 8, B > 0
# name: (t0, t1 in hundredths, bits kept, nodes in n, B, t)
TABLES = {'mA': (0, 12.75, 63, 19, 22, 36), 'mB': (12, 21, 64, 15, 22, 32), 'mC': (19, 37, 68, 15, 24, 34), 'mD': (34.5, 52, 68, 15, 26, 36),
          'mE': (49, 69, 71, 15, 28, 36)}
# name: (table, t0, t1 with small numerators and denominators, bits B of a coefficient)
CELLS = {'A1': ('mA', (0, 1), (1, 16), 450), 'A2': ('mA', (1, 16), (1, 8), 450), 'B': ('mB', (1, 8), (1, 5), 440),
         'C': ('mC', (1, 5), (5, 14), 510), 'D': ('mD', (5, 14), (1, 2), 590), 'E': ('mE', (1, 2), (21, 31), 710)}
# the points where one table follows another
JUMPS = {'AB': ('mA', 'mB', (1, 8), 490, 55), 'BC': ('mB', 'mC', (1, 5), 440, 58), 'CD': ('mC', 'mD', (5, 14), 510, 58), 'DE': ('mD', 'mE', (1, 2), 590, 58)}
E = 54
P = 320                              # all numbers are integers over 2^P
ONE = 1 << P


def mpf(x):
    from mpmath import mp
    mp.prec = P + 40
    return mp.mpf(x)


def fix(z):
    from mpmath import nint, ldexp
    return int(nint(ldexp(z, P)))


def nodes(t0, t1, n):
    from mpmath import cos, pi
    return [(mpf(t0) + t1) / 2 + (mpf(t1) - t0) / 2 * cos(pi * (i + mpf(1) / 2) / n) for i in range(n)]


def value(n, B, t):
    """F = (lambda/A)(1-x) h, h the continued fraction of A B(A,B) I_x/(x^A (1-x)^B), backwards from a fixed depth."""
    from mpmath import sqrt
    lam = 1 / sqrt(n)
    A = lam - (B - 1) / 2
    k = 2 * lam * t / (1 - t)
    x = (k - 1) / (k + 1)
    a, b, y = fix(A), fix(B), fix(x)
    h = ONE
    for m in range(400, 0, -1):
        M = m << P
        d = a + 2 * M
        h = ONE - ((a + M) * (a + b + M) >> P) * y // (d * (d + ONE) >> P) * ONE // h
        h = ONE + m * (b - M) * y // ((d - ONE) * d >> P) * ONE // h
    h = ONE - (a + b) * y // (a + ONE) * ONE // h
    return fix(lam / A * (1 - x)) * ONE // h


def plane(a):
    n, Bs, ts = a
    return [[value(n, B, t) for t in ts] for B in Bs]


def cheb(n):
    """The matrix from the values at the nodes to the Chebyshev coefficients."""
    from mpmath import cos, pi
    return [[fix(cos(pi * i * (k + mpf(1) / 2) / n) * (2 if i else 1) / n) for k in range(n)] for i in range(n)]


def mono(n, t0, t1):
    """The matrix from the Chebyshev coefficients on [t0, t1] to those of the powers."""
    al, be = 2 / (t1 - t0), -(t1 + t0) / (t1 - t0)
    C = [[mpf(0)] * n for _ in range(n)]
    C[0][0], C[1][0], C[1][1] = mpf(1), be, al
    for q in range(2, n):
        for p in range(q + 1):
            C[q][p] = 2 * (be * C[q - 1][p] + (al * C[q - 1][p - 1] if p else 0)) - C[q - 2][p]
    return [[fix(C[q][p]) for q in range(n)] for p in range(n)]


def along(F, ax, M):
    """The matrix M applied along one axis."""
    def f(v):
        return [sum(a * b for a, b in zip(r, v)) >> P for r in M]
    if ax == 2:
        return [[f(r) for r in p] for p in F]
    if ax == 1:
        return [[list(r) for r in zip(*map(f, zip(*p)))] for p in F]
    G = [[[0] * len(r) for r in p] for p in F]
    for j in range(len(F[0])):
        for k in range(len(F[0][0])):
            for i, z in enumerate(f([p[j][k] for p in F])):
                G[i][j][k] = z
    return G


def strip(v):
    while v and not v[-1]:
        v = v[:-1]
    return v


def table(name, pool):
    path = f'{CACHE}mid_{name}.json'
    key = [list(TABLES[name]), list(NMAX)]
    if os.path.exists(path):
        k, T = json.load(open(path))
        if k == key:
            return T
    t0, t1, bits, *N = TABLES[name]
    box = [(mpf(0), mpf(NMAX[0]) / NMAX[1]), (mpf(0), mpf(1)), (mpf(t0) / 100, mpf(t1) / 100)]
    X = [nodes(*b, n) for b, n in zip(box, N)]
    F = pool.map(plane, [(n, X[1], X[2]) for n in X[0]], chunksize=1)
    print(name, 'values', flush=True)
    for ax in range(3):
        F = along(F, ax, cheb(N[ax]))
    s = cut = 0
    for z in sorted(abs(z) for p in F for r in p for z in r):
        s += z
        if s > ONE >> bits:
            break
        cut = z
    F = [[[z if abs(z) > cut else 0 for z in r] for r in p] for p in F]
    print(name, sum(z != 0 for p in F for r in p for z in r), 'coefficients', flush=True)
    for ax in range(3):
        F = along(F, ax, mono(N[ax], *box[ax]))
    T = strip([strip([strip([((z >> (P - 131)) + 1) >> 1 for z in r]) for r in p]) for p in F])
    os.makedirs(CACHE, exist_ok=True)
    json.dump([key, T], open(path, 'w'))
    return T


def lit(T):
    return '[' + ',\n  '.join('[' + ',\n   '.join('[' + ', '.join(map(str, r)) + ']' for r in p) + ']' for p in T) + ']'


def main():
    # `mpf(0)` sets the precision of a process before it reads any argument
    with Pool(int(os.environ.get('JOBS', '4')), mpf, (0,)) as pool:
        Ts = {n: table(n, pool) for n in TABLES}
    out = ['/-\nGenerated by tools/gen/gamma/gen_betainc_reg64_mid.py; do not edit by hand.\n\n'
           '`2^130` times the coefficients of `n^i·B^j·t^k` in approximations of the function `F(n, B, t)` of\n'
           '`Mathri.Special.BetaincReg.F64.MidCheck`, `0 ≤ n ≤ 1/56`, `0 ≤ B ≤ 1`.\n-/\nimport Mathlib.Data.Int.Notation\n\n'
           'namespace Mathri.Special.BetaincReg.F64\n']
    for n, T in Ts.items():
        t = TABLES[n]
        out.append(f'set_option maxRecDepth 100000 in\n/-- `{t[0]}/100 ≤ t ≤ {t[1]}/100`. -/\ndef {n} : List (List (List ℤ)) :=\n  {lit(T)}\n')
    out.append('end Mathri.Special.BetaincReg.F64\n')
    open(DIR + 'MidData.lean', 'w', encoding='utf-8', newline='\n').write(as_module('\n'.join(out)))
    os.makedirs(DIR + 'Cert', exist_ok=True)
    def degs(*names):
        P = [p for n in names for p in Ts[n]]
        return max(len(r) for p in P for r in p) - 1, max(len(p) for p in P) - 1, max(len(Ts[n]) for n in names) - 1

    def cert(c, what, stmt, box):
        s = ('/-\nGenerated by tools/gen/gamma/gen_betainc_reg64_mid.py; do not edit by hand.\n\n' + what + ', by the kernel.\n-/\n'
             'import Mathri.Special.BetaincReg.F64.MidCheck\nimport Mathri.Special.BetaincReg.F64.MidData\n\n'
             'namespace Mathri.Special.BetaincReg.F64\n\nset_option maxRecDepth 100000 in\n'
             f'theorem k{c} : {stmt} ⟨{box}, ⟨1, 0, 1, 1⟩, ⟨0, {NMAX[0]}, 1, {NMAX[1]}⟩⟩ = true := by\n  decide +kernel\n\n'
             'end Mathri.Special.BetaincReg.F64\n')
        open(f'{DIR}Cert/Mid{c}.lean', 'w', encoding='utf-8', newline='\n').write(as_module(s))
    for c, (n, (a, p), (b, q), B) in CELLS.items():
        dt, db, dn = degs(n)
        D, EE, F = dt + 4, db + 3, dn + 2
        cert(c, f'The equation of `F` (`Mathri.Special.BetaincReg.F64.MidCheck`) for `{n}` and `{a}/{p} ≤ t < {b}/{q}`',
             f'mBox {n} {E} {D * EE * F}', f'{B}, {D}, {EE}, ⟨{a}, {b}, {p}, {q}⟩')
    for c, (n, m, (a, p), B, e) in JUMPS.items():
        dt, db, dn = degs(n, m)
        D, EE, F = dt + 1, db + 1, dn + 1
        cert(c, f'`{n}` and `{m}` agree at `t = {a}/{p}`', f'jBox {n} {m} {e} {D * EE * F}', f'{B}, {D}, {EE}, ⟨{a}, 0, {p}, 0⟩')


if __name__ == '__main__':
    main()
