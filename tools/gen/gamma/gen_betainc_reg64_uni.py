#!/usr/bin/env python3
"""The proof polynomials of the uniform form of the binary64 `betainc_reg` for a, b >= 32 (Mathri/Special/BetaincReg/F64/UniCheck.lean):
writes Mathri/Special/BetaincReg/F64/UniData.lean, the tables of G(c, m) and, on the cells of w of CELLS, of y(w, m) and
S(c, w, m), 2^100 times their coefficients, and Mathri/Special/BetaincReg/F64/Cert/Uni<Name>.lean, their checks by the kernel.

    G = Gamma*(a+b)/(Gamma*(a) Gamma*(b)),    y = |w| sqrt(2/(c E)),    S = sqrt(2 pi/c) (e^E I_x(a, b) - erfcx(sqrt E)/2),

with E from Mathri/Special/BetaincReg/Unif.lean. The functions are evaluated at Chebyshev nodes, and the smallest coefficients of
the expansions are dropped.
usage: python3 tools/gen/gamma/gen_betainc_reg64_uni.py [scan NAME[=B]...]   (needs mpmath; the tables are cached in build/betainc64/uni_*.json;
`scan` writes build/betainc64/UniScan.lean instead, which evaluates the named checks, with B bits a coefficient, without the kernel)
"""
import json
import os
import re
import sys
from fractions import Fraction
from multiprocessing import Pool

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402
from gen_betainc_reg64_mid import ONE, P, along, cheb, fix, mono, mpf, nodes, strip  # noqa: E402

DIR = 'Mathri/Special/BetaincReg/F64/'
CACHE = 'build/betainc64/'  # git ignores it; without the files the tables are computed again
CMAX = 0.0626                        # c <= 1/16
# cell: range of w of the fit, the interval of w checked, range of m of the fit, intervals of m for y and S, bits kept of y and S,
# exponents of the tolerance of y and S, bits of a coefficient in the checks of y and S
CELLS = {
    'A': ((-.305, .305), '⟨0, -3, 1, 10⟩', (-1, 1), 'pn', 'pn', 65, 61, 58, 54, 1000, 460),
    'B': ((-.41, -.29), '⟨-3, -2, 10, 5⟩', (-1, 1), 'pn', 'pn', 66, 64, 55, 53, 1000, 700),
    'CP': ((-.61, -.39), '⟨-2, -3, 5, 5⟩', (-.52, 1), 'h', 'pq', 64, 62, 52, 49, 1000, 600),
    'CM': ((-.61, -.39), '⟨-2, -3, 5, 5⟩', (-1, -.48), 'r', 'st', 64, 62, 52, 48, 1000, 600),
    'DP': ((-.76, -.59), '⟨-3, -3, 5, 4⟩', (-.52, 1), 'h', 'pq', 52, 50, 39, 36, 1000, 600),
    'DM': ((-.76, -.59), '⟨-3, -3, 5, 4⟩', (-1, -.48), 'r', 'st', 52, 50, 39, 36, 1000, 600),
    'EP': ((-.87, -.74), '⟨-3, -6, 4, 7⟩', (-.52, 1), 'h', 'h', 38, 34, 23, 20, 900, 600),
    'EM': ((-.87, -.74), '⟨-3, -6, 4, 7⟩', (-1, -.48), 'r', 'r', 42, 38, 23, 20, 1000, 600)}
# intervals of m
MS = {'p': '⟨0, 1, 1, 1⟩', 'n': '⟨0, -1, 1, 1⟩', 'h': '⟨-1, 1, 2, 1⟩', 'q': '⟨0, -1, 1, 2⟩', 'r': '⟨-1, -1, 2, 1⟩',
      's': '⟨-1, -3, 2, 4⟩', 't': '⟨-3, -1, 4, 1⟩'}
# the borders: cells, w, intervals of m, exponents for y and S
JUMPS = {'AB': ('A', 'B', (-3, 10), 'pn', 57, 55), 'BCP': ('B', 'CP', (-2, 5), 'h', 54, 50), 'BCM': ('B', 'CM', (-2, 5), 'r', 54, 50),
         'CDP': ('CP', 'DP', (-3, 5), 'h', 41, 37), 'CDM': ('CM', 'DM', (-3, 5), 'r', 41, 37),
         'DEP': ('DP', 'EP', (-3, 4), 'h', 25, 20), 'DEM': ('DM', 'EM', (-3, 4), 'r', 25, 20)}
G_BITS = 78
IC = '⟨1, 0, 16, 1⟩'
IZ = '⟨0, 0, 1, 0⟩'
KG = 8                               # terms of Stirling's series


def gamma_star(z):
    from mpmath import log, loggamma, pi
    return loggamma(z) - ((z - mpf(1) / 2) * log(z) - z + log(2 * pi) / 2)


def expo(c, w, m):
    """c E, with p, q = (1-m)/2, (1+m)/2."""
    from mpmath import log1p
    p, q = (1 - m) / 2, (1 + m) / 2
    return (log1p(-m * w) - log1p(w)) / q + (log1p(-m * w) - log1p(-w)) / p


def frac(a, b, x):
    """a B(a,b) I_x/(x^a (1-x)^b), backwards from a fixed depth."""
    from mpmath import sqrt
    A, B, y = fix(a), fix(b), fix(x)
    h = ONE
    for k in range(int(150 + 9 * sqrt(a if a < b else b)), 0, -1):
        M = k << P
        d = A + 2 * M
        h = ONE - ((A + M) * (A + B + M) >> P) * y // (d * (d + ONE) >> P) * ONE // h
        h = ONE + k * (B - M) * y // ((d - ONE) * d >> P) * ONE // h
    h = ONE - (A + B) * y // (A + ONE) * ONE // h
    return mpf(ONE) / h


def erfcx(s):
    from mpmath import erfc, exp, pi, sqrt
    if s < 12:
        return exp(s * s) * erfc(s)
    f = s
    for k in range(400, 0, -1):
        f = s + mpf(k) / (2 * f)
    return 1 / (sqrt(pi) * f)


def val_g(c, m, _):
    from mpmath import exp
    p, q = (1 - m) / 2, (1 + m) / 2
    return exp(gamma_star(1 / (c * p * q)) - gamma_star(1 / (c * q)) - gamma_star(1 / (c * p)))


def val_y(w, m, _):
    from mpmath import sqrt
    return abs(w) * sqrt(2 / expo(0, w, m)) if abs(w) > mpf(2) ** -100 else mpf(1)


def val_s(c, w, m):
    from mpmath import pi, sqrt
    if w > 0:
        return -val_s(c, -w, -m)
    p, q = (1 - m) / 2, (1 + m) / 2
    a, b = 1 / (c * q), 1 / (c * p)
    x = a * (1 + w) / (a * (1 + w) + b * (1 - w))
    I = val_g(c, m, 0) / sqrt(2 * pi * c) * frac(a, b, x) / a
    return (I - erfcx(sqrt(expo(c, w, m) / c)) / 2) / sqrt(c / (2 * pi))


def plane(a):
    f, x, ys, zs = a
    return [[fix(f(x, y, z)) for z in zs] for y in ys]


def fit(name, f, box, N, bits, pool, par=None):
    """Trilinear Chebyshev interpolation, cut to `bits`; `par`: the parity of the degrees in the last two variables."""
    path = f'{CACHE}uni_{name}.json'
    key = [[list(b) for b in box], list(N), bits]
    if os.path.exists(path):
        k, T = json.load(open(path))
        if k == key:
            return T
    box = [(mpf(a), mpf(b)) for a, b in box]
    X = [nodes(a, b, n) for (a, b), n in zip(box, N)]
    F = pool.map(plane, [(f, x, X[1], X[2]) for x in X[0]], chunksize=1)
    for ax in range(3):
        F = along(F, ax, cheb(N[ax]) if N[ax] > 1 else [[ONE]])
    s = cut = 0
    for z in sorted(abs(z) for p in F for r in p for z in r):
        s += z
        if s > ONE >> bits:
            break
        cut = z
    F = [[[z if abs(z) > cut else 0 for z in r] for r in p] for p in F]
    n = sum(z != 0 for p in F for r in p for z in r)
    for ax in range(3):
        F = along(F, ax, mono(N[ax], *box[ax]) if N[ax] > 1 else [[ONE]])

    def odd(i, j, k):
        return par and (j + k if N[2] > 1 else i + j) % 2 != par[0]
    T = strip([strip([strip([0 if odd(i, j, k) else ((z >> (P - 101)) + 1) >> 1 for k, z in enumerate(r)]) for j, r in enumerate(p)])
               for i, p in enumerate(F)])
    if N[2] == 1:
        T = strip([strip([r[0] if r else 0 for r in p]) for p in T])
    print(name, n, 'coefficients', flush=True)
    os.makedirs(CACHE, exist_ok=True)
    json.dump([key, T], open(path, 'w'))
    return T


def tables(pool):
    T = {'gA': fit('gA', val_g, ((0, .065), (-1, 1), (0, 1)), (18, 32, 1), G_BITS, pool)}
    T['gA'][0] = [1 << 100]          # G = 1 at c = 0
    for c, (w, _, m, _, _, by, bs, *_) in CELLS.items():
        T['y' + c] = fit('y' + c, val_y, (w, m, (0, 1)), (34 if c == 'A' else 28, 36, 1), by, pool, (0,) if c == 'A' else None)
        T['s' + c] = fit('s' + c, val_s, ((0, CMAX), w, m), (13, 30 if c == 'A' else 24, 32), bs, pool, (1,) if c == 'A' else None)
    return T


def lam():
    """The derivative of log G in c after KG terms of Stirling's series: (D, rows in c of integers over D in m)."""
    from mpmath import bernfrac
    m1, m2, m3 = [Fraction(1, 4), 0, Fraction(-1, 4)], [Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(-1, 2)]

    def mul(a, b):
        r = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return r
    rows = []
    for i in range(KG):
        k = Fraction(*bernfrac(2 * i + 2)) / (2 * i + 2)
        ps = []
        for p in (m1, m2, m3):
            r = [Fraction(1)]
            for _ in range(2 * i + 1):
                r = mul(r, p)
            ps.append(r)
        rows += [[k * (ps[0][j] - sum(p[j] if j < len(p) else 0 for p in ps[1:])) for j in range(len(ps[0]))], []]
    from math import lcm
    D = lcm(*(z.denominator for r in rows for z in r))
    return D, [[int(z * D) for z in r] for r in rows[:-1]]


def dy(Y):
    return len(Y) - 1, max(map(len, Y)) - 1


def ds(S):
    return len(S) - 1, max(map(len, S)) - 1, max(len(r) for p in S for r in p) - 1


def checks(T, over):
    """name: statement."""
    out = {}

    def put(name, what, B, D, E, F, args, w, m, c):
        B = over.get(name, B)
        out[name] = f'{what} {args} {D * E * F} ⟨{B}, {D}, {E}, {w}, {m}, {c}⟩ = true'
    g = dy(T['gA'])
    lD, lT = T['lam']
    l = dy(lT)
    for m in 'pn':
        put('G' + m, 'gBox gA lamT', 900, g[0] + l[0] + 1, g[1] + l[1] + 1, 1, 'lamD', '⟨0, 2, 1, 31⟩', MS[m], IZ)
    for n, (_, w, _, my, ms, _, _, ey, es, By, Bs) in CELLS.items():
        y, s = dy(T['y' + n]), ds(T['s' + n])
        for m in my:
            put('Y' + n + m, f'yBox y{n}', By, 3 * y[0] + 4, 3 * y[1] + 2, 1, ey, w, MS[m], IZ)
        for m in ms:
            put('S' + n + m, f'sBox s{n} y{n} gA', Bs, max(s[1] + 3, y[0] + 1) + 1, max(s[2] + 1, y[1], g[1] + 1) + 1, max(s[0], g[0]) + 2, es, w, MS[m], IC)
    for n, (a, b, (p, q), ms, ey, es) in JUMPS.items():
        y, z, s, t = dy(T['y' + a]), dy(T['y' + b]), ds(T['s' + a]), ds(T['s' + b])
        w = f'⟨{p}, 0, {q}, 0⟩'
        for m in {'pn': 'pn', 'h': 'pq', 'r': 'st'}[ms]:
            put('YJ' + n + m, f'yJ y{b} y{a}', 600, max(y[0], z[0]) + 1, max(y[1], z[1]) + 1, 1, ey, w, MS[m], IZ)
        for m in ms:
            put('SJ' + n + m, f'sJ s{b} s{a}', 500, max(s[1], t[1]) + 1, max(s[2], t[2]) + 1, max(s[0], t[0]) + 1, es, w, MS[m], IC)
    for a, m in (('EP', 'h'), ('EM', 'r')):
        s = ds(T['s' + a])
        put('S0' + a, f'sJ s{a} []', 400, s[1] + 1, s[2] + 1, s[0] + 1, 0, '⟨-6, 0, 7, 0⟩', MS[m], IC)
    return out


def lit(T):
    if isinstance(T, int):
        return str(T)
    return '[' + (', ' if not T or isinstance(T[0], int) else ',\n   ').join(map(lit, T)) + ']'


def main():
    # `mpf(0)` sets the precision of a process before it reads any argument
    with Pool(int(os.environ.get('JOBS', '4')), mpf, (0,)) as pool:
        T = tables(pool)
    T['lam'] = lam()
    scan = sys.argv[1:2] == ['scan']
    over = {a.split('=')[0]: int(a.split('=')[1]) for a in sys.argv[2:] if '=' in a}
    C = checks(T, over)
    ns = 'Mathri.Special.BetaincReg.F64'
    head = '/-\nGenerated by tools/gen/gamma/gen_betainc_reg64_uni.py; do not edit by hand.\n\n'
    if scan:
        want = [a.split('=')[0] for a in sys.argv[2:]]
        o = [f'import {ns}.UniCheck\nimport {ns}.UniData\n\nnamespace {ns}\n\nset_option maxRecDepth 100000\n\n'
             'def run (s : String) (f : Unit → Bool) : IO Unit := do\n  let t0 ← IO.monoMsNow; let q := toString (f ()); let n := q.length\n'
             '  let t1 ← IO.monoMsNow; IO.println s!"{s}: {q} {t1 - t0 + 0 * n} ms"\n']
        for n, s in C.items():
            if any(re.fullmatch(w, n) for w in want):
                o.append(f'#eval run "{n}" fun _ => {s[:-7]}')
        open(CACHE + 'UniScan.lean', 'w', encoding='utf-8', newline='\n').write('\n'.join(o) + f'\n\nend {ns}\n')
    lD, lT = T.pop('lam')
    o = [head + '`2^100` times the coefficients of the approximations of `Mathri.Special.BetaincReg.F64.UniCheck`: `gA` of `G` in `c^i·m^j`,\n'
         f'`y…` of `y` in `w^i·m^j`, `s…` of `S` in `c^i·w^j·m^k`; `lamT/lamD`: the derivative of `log G` in `c` after {KG} terms of Stirling\'s\n'
         f'series, in `c^i·m^j`.\n-/\nimport Mathlib.Data.Int.Notation\n\nnamespace {ns}\n', f'def lamD : Nat := {lD}\ndef lamT : List (List ℤ) :=\n  {lit(lT)}\n']
    for n, t in T.items():
        doc = '`G`' if n == 'gA' else f'`{CELLS[n[1:]][0][0]} ≤ w ≤ {CELLS[n[1:]][0][1]}`, `{CELLS[n[1:]][2][0]} ≤ m ≤ {CELLS[n[1:]][2][1]}`'
        ty = 'List (List (List ℤ))' if n[0] == 's' else 'List (List ℤ)'
        o.append(f'set_option maxRecDepth 100000 in\n/-- {doc}. -/\ndef {n} : {ty} :=\n  {lit(t)}\n')
    o.append(f'end {ns}\n')
    text = as_module('\n'.join(o))
    path = DIR + 'UniData.lean'
    if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
        open(path, 'w', encoding='utf-8', newline='\n').write(text)
    if scan:
        return
    os.makedirs(DIR + 'Cert', exist_ok=True)
    for n, s in C.items():
        what = ('import Mathri.Special.BetaincReg.F64.UniCheck\n', 'import Mathri.Special.BetaincReg.F64.UniG\n')[n[0] == 'G']
        t = as_module(head + 'A check of `Mathri.Special.BetaincReg.F64.' + ('UniG' if n[0] == 'G' else 'UniCheck') + f'` by the kernel.\n-/\n{what}'
                      f'import {ns}.UniData\n\nnamespace {ns}\n\nset_option maxRecDepth 100000 in\ntheorem c{n} : {s} := by\n  decide +kernel\n\nend {ns}\n')
        path = f'{DIR}Cert/Uni{n}.lean'
        if not os.path.exists(path) or open(path, encoding='utf-8').read() != t:
            open(path, 'w', encoding='utf-8', newline='\n').write(t)


if __name__ == '__main__':
    main()
