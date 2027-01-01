#!/usr/bin/env python3
"""The tables of the binary32 iv and kv and the certificates of their cells: `Mathri/Special/BesselV/F32/Data.lean` and
`Mathri/Special/BesselV/F32/Cert/*.lean`, listed in `F32/Cells.lean`.

The polynomials of `Mathri.Special.BesselV.{FarData,SmallData}`, whose errors are proved, are approximated on cells by smaller ones with
binary64 coefficients, relatively (`cellOK` of `F32/Cell.lean`): T of I_v on 8 cells of a = 3s/2 by 2 of u = p(2.6 - 0.6p), T of K_v on 4
cells of 3s by 8 of h, and H and G of the 8 rows of K_v for x <= 2 on the unit square. A cell has a rectangle of the coordinates (a, b) for
each piece of T, no larger than the program can reach. The boxes are on odd grids of the rectangle.

The tables: TI, 16 cells of 64; TK, 28 cells of 32 and from 896 on 8 rows of 80 + 64; LT, 64 pairs R, -log R, and LC, 1/R, of the
logarithm; ET, 2^(j/32).

--fit: the coefficients are fitted anew (Lawson's weights in binary64: the last digits depend on the machine), and LT is searched. Else
they are read from Data.lean, and only the boxes and the modules are written.

--cells: only `F32/Cells.lean`, the lists of the cells.

Usage: gen_bessel_v_tab.py [--fit | --cells]   Some minutes.
"""
import math
import re
import struct
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import gen_bessel_v_far as F  # noqa: E402
import gen_bessel_v_small as S  # noqa: E402
from leanmod import as_module  # noqa: E402

DIR = Path(__file__).resolve().parents[3] / 'Mathri/Special/BesselV/F32'
D = 729                                       # the denominator of the rectangles
d = Fr(1, 2**30)                              # what an argument may be off its cell
SH = {'I': [10, 10, 9, 9, 8, 7, 6, 5], 'K': [6, 6, 6, 5, 4, 3, 2], 'H': [9, 8, 8, 8, 7, 7, 6, 6, 6, 5, 4, 3, 2, 1],
      'G': [7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 1]}
SIZE = {'I': 64, 'K': 32, 'H': 80, 'G': 64}
ERR = {'I': (4, 10**10), 'K': (1, 10**9)}     # relative
KN = [Fr(0), Fr(1, 9), Fr(1, 3), Fr(1)]
HEAD = F.HEAD.replace('far.py', 'tab.py')


def f2w(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def w2q(w):
    return Fr(struct.unpack('<d', struct.pack('<Q', w))[0])


# ---- lists of lists, as in Pol.lean
def ax(c, p, q):
    n = max(len(p), len(q))
    p, q = p + [0] * (n - len(p)), q + [0] * (n - len(q))
    return [c * x + y for x, y in zip(p, q)]


def mul1(p, q):
    r = []
    for c in reversed(p):
        r = [0] + r if c == 0 else ax(c, q, [0] + r)
    return r


def ad2(c, P, Q):
    n = max(len(P), len(Q))
    P, Q = P + [[]] * (n - len(P)), Q + [[]] * (n - len(Q))
    return [ax(c, q, p) for p, q in zip(P, Q)]


def mul2(P, M):
    r = []
    for p in reversed(P):
        r = ad2(1, [mul1(p, m) for m in M], [[]] + r)
    return r


def cmpd(q, Dn, p):
    r = []
    for k, c in enumerate(reversed(p)):
        r = ax(c * Dn**k, [1], mul1(q, r))
    return r


def cmp2(qa, A, qb, B, m, M):
    r = []
    for k, p in enumerate(reversed(M)):
        r = ad2(1, [[A**k * x for x in cmpd(qb, B, p + [0] * (m - len(p)))]], mul2(qa, r))
    return r


def cube(k):
    return [[-1], [3 * k], [-3 * k * k], [k**3]]


Q = {k: F.read(k) for k in 'KI'}
SM = S.read()                                 # M, [(H, G)]
IP = [Q['I'][0]]
IP.append(ad2(1, IP[0], mul2(cube(9), Q['I'][1])))
IP.append(ad2(1, IP[1], mul2(cube(3), Q['I'][2])))


# ---- the rectangles
def fl(x):
    return Fr(math.floor(x * D), D)


def ce(x):
    return Fr(math.ceil(x * D), D)


def pinv(u):
    """the p of u, about"""
    return Fr((13 - math.sqrt(max(0., 169 - 60 * float(u)))) / 6)


def rects(kind):
    """(cell, piece, a0, a1, b0, b1)"""
    out = []
    if kind == 'I':
        for i in range(8):
            for j in range(2):
                for k in range(3):
                    lo, hi = max((i - d) / 8, KN[k]), min((i + 1 + d) / 8, KN[k + 1])
                    if lo >= hi:
                        continue
                    s = lo * 2 / 3
                    b0, b1 = max(pinv(j - d) if j else Fr(0), s / (2 * (1 - s))), Fr(1) if j else pinv(j + 1 + d)
                    if b0 < b1:
                        out.append((2 * i + j, k, max(fl(lo), KN[k]), min(ce(hi), KN[k + 1]), fl(b0), min(Fr(1), ce(b1))))
        return out
    for i in range(4):
        for j in range(8):
            lo, hi = max(Fr(0), (i - d) / 4), min(Fr(1), (i + 1 + d) / 4)
            b0, b1 = max(Fr(0), (j - d) / 8), min(Fr(1), (j + 1 + d) / 8)
            s = lo / 3
            if s > Fr(2, 11):
                m = Fr(math.sqrt((1 - 3 * s) / (1 + s))) + Fr(1, 10**9)
                if b0 >= m:
                    continue
                b1 = min(b1, m)
            hi = min(hi, max(Fr(6, 11), 3 * (1 - b0 * b0) / (3 + b0 * b0)))
            out.append((8 * i + j, 0, fl(lo), min(ce(hi), Fr(1)), fl(b0), min(Fr(1), ce(b1))))
    return out


# ---- the fits
def evx(M, X, Y):
    r = 0
    for row in reversed(M):
        q = 0
        for c in reversed(row):
            q = q * Y + c
        r = r * X + q
    return r


def samples(kind, rs, g=30):
    """places in the cell, values, weights"""
    T, U, V = [], [], []
    c = np.cos(np.pi * np.arange(g) / (g - 1))
    for r in rs:
        n, k, a0, a1, b0, b1 = r
        X, Y = [np.array([Fr(round(float((l + h) / 2 + (h - l) / 2 * Fr(float(x))) * 2**24), 2**24) for x in c], dtype=object) for l, h in ((a0, a1), (b0, b1))]
        X, Y = [z.ravel() for z in np.meshgrid(X, Y, indexing='ij')]
        if kind == 'I':
            V.append(evx(IP[k], X, Y) / Fr(3**36))
            T.append(8 * X - n // 2 - Fr(1, 2))
            U.append(Y * (13 - 3 * Y) / 5 - n % 2 - Fr(1, 2))
        elif kind == 'K':
            V.append(evx(Q['K'][0], X, Y) / Fr(3**32))
            T.append(4 * X - n // 8 - Fr(1, 2))
            U.append(8 * Y - n % 8 - Fr(1, 2))
        else:
            V.append(evx(SM[1][n][kind == 'G'], X, Y) / Fr(3**42))
            T.append(X - Fr(1, 2))
            U.append(Y - Fr(1, 2))
    return [np.concatenate(z).astype(float) for z in (T, U, V)]


def fit(a):
    """the coefficients of a cell, by rows of the powers of t, as words, and the largest error"""
    kind, rs = a
    sh = SH[kind]
    t, u, v = samples(kind, rs)
    wt = v if kind in 'IK' else 0 * v + 1
    from numpy.polynomial import chebyshev as Ch
    A = np.concatenate([Ch.chebvander(2 * t, len(sh) - 1)[:, k:k + 1] * Ch.chebvander(2 * u, m - 1) for k, m in enumerate(sh)], 1) / wt[:, None]
    b, w, best = v / wt, np.ones(len(v)), (9e9, None)
    for _ in range(60):
        q = np.sqrt(w)
        c = np.linalg.lstsq(A * q[:, None], b * q, rcond=1e-14)[0]
        e = np.abs(A @ c - b)
        if e.max() < best[0]:
            best = e.max(), c
        w *= e / e.max() + 1e-3
        w /= w.mean()
    C = np.zeros((len(sh), max(sh)))
    p = 0
    for k, m in enumerate(sh):
        C[k, :m] = best[1][p:p + m]
        p += m
    M = np.zeros_like(C)
    for k in range(len(sh)):
        for m in range(max(sh)):
            if C[k, m]:
                P = np.outer(Ch.cheb2poly([0] * k + [1]), Ch.cheb2poly([0] * m + [1]))
                M[:P.shape[0], :P.shape[1]] += C[k, m] * P * np.outer(2.0**np.arange(P.shape[0]), 2.0**np.arange(P.shape[1]))
    out = []
    for k, m in enumerate(sh):
        out += [f2w(float(x)) if abs(x) > 2.0**-60 else 0 for x in M[k, :m]]
    return out, best[0]


# ---- the logarithm and 2^(j/32)
def lnrow(i):
    """R near 1/z in the interval i, with -log R almost a binary64 and 1/R almost another"""
    from mpmath import mp, mpf, log
    mp.prec = 200
    lo, hi = [w2q(0x3fe66c0000000000 + (i + z) * 2**46) for z in (0, 1)]
    r0 = f2w(float(2 / (lo + hi)))
    for k in range(200000):
        r = r0 + (k + 1) // 2 * (-1)**k
        R = w2q(r)
        t = -log(mpf(R.numerator) / R.denominator)
        c = float(1 / R)
        if abs(mpf(float(t)) - t) <= mpf(2)**-60 and abs(Fr(c) * R - 1) <= Fr(1, 2**59):
            return r, f2w(float(t)), f2w(c)
    sys.exit('no row')


# ---- the boxes
def cel(kind, r):
    """a0 a1 A b0 b1 B t0 t1 T qu U"""
    n, k, a0, a1, b0, b1 = r
    if kind in 'HG':
        return 0, 1, 1, 0, 1, 1, -1, 2, 2, [-1, 2], 2
    x, y, z, w = [int(v * D) for v in (a0, a1 - a0, b0, b1 - b0)]
    if kind == 'K':
        i, j = divmod(n, 8)
        return x, y, D, z, w, D, 8 * x - (2 * i + 1) * D, 8 * y, 2 * D, [16 * z - (2 * j + 1) * D, 16 * w], 2 * D
    i, j = divmod(n, 2)
    # u - j - 1/2 = (26 b D - 6 b^2 - (10 j + 5) D^2)/(10 D^2), b = z + w s
    return (x, y, D, z, w, D, 16 * x - (2 * i + 1) * D, 16 * y, 2 * D,
            [26 * z * D - 6 * z * z - (10 * j + 5) * D * D, 26 * w * D - 12 * z * w, -6 * w * w], 10 * D * D)


def cert(a):
    """n k m m' and the boxes"""
    kind, r, ws, e1, e2 = a
    a0, a1, A, b0, b1, B, t0, t1, T, qu, U = cel(kind, r)
    Sc = {'I': 3**36, 'K': 3**32}.get(kind, 3**42)
    P = {'I': lambda: IP[r[1]], 'K': lambda: Q['K'][0]}.get(kind, lambda: SM[1][r[0]][kind == 'G'])()
    Qb = P if kind in 'IK' else [[Sc]]
    N, p = [], 0
    for m in SH[kind]:
        N.append([int(w2q(w) * 2**120) for w in ws[p:p + m]])
        p += m
    m, mp = max(map(len, P)), max(SH[kind])
    Ms = []
    for z in (1, -1):
        R = ad2(-z * e2, [[e1 * x for x in q] for q in Qb], P)
        X = cmp2([[t0], [t1]], T, qu, U, mp, N)
        Y = cmp2([[a0], [a1]], A, [b0, b1], B, m, R)
        G, H = z * e2 * Sc * T * U * A**len(R) * B**m, 2**120 * A * B * T**len(N) * U**mp
        Ms.append(ad2(H, [[G * x for x in q] for q in X], Y))
    n = len(Ms[0])
    k = max(max((i + 1 for i, x in enumerate(q) if x), default=0) for M in Ms for q in M)
    Ds = [np.array([(q + [0] * k)[:k] for q in M], dtype=object) for M in Ms]
    todo, out = [(0, 1)], []
    while todo:
        l, A = todo.pop(0)
        C = [F.bern(n, l, A).T.dot(M) for M in Ds]
        y, segs = Fr(0), []
        while y < 1:
            best = None
            for b in range(1, 28, 2):
                v = int(y * b)
                if not (best and Fr(v + 1, b) <= Fr(best[0] + 1, best[1])) and all(min(q.dot(F.bern(k, v, b)).ravel()) >= 0 for q in C):
                    best = v, b
            if best is None:
                break
            segs.append(best)
            y = Fr(best[0] + 1, best[1])
        if best is None:
            if A > 200:
                sys.exit(f'{kind} {r}: no margin at {l}/{A}, {float(y)}')
            todo = [(3 * l + i, 3 * A) for i in range(3)] + todo
        else:
            out.append((l, A, segs))
    return n, k, m, mp, out


def words(name, ws):
    L = ['0x%016x#64' % w for w in ws]
    return f'def {name} : List (BitVec 64) :=\n  [' + ',\n   '.join(', '.join(L[i:i + 5]) for i in range(0, len(L), 5)) + ']\n'


def cells(RI, RK):
    """`F32/Cells.lean`: the lists of the cells of `TI` and `TK` with their certificates."""
    s = HEAD + """The cells of `TI` and `TK`: the number of the cell, for `TI` the piece of `T`, and the rectangle, with the certificates.
-/
"""
    s += ''.join(f'import Mathri.Special.BesselV.F32.Cert.{k}{n}\n' for k, R in (('I', RI), ('K', RK)) for n in sorted({r[0] // 4 for r in R}))
    s += '\nnamespace Mathri.Special.BesselV.F32\n\nopen Mathri.Special.BesselN\n'
    for k, R in (('I', RI), ('K', RK)):
        s += f'\ndef L{k} : List (ℕ × ℕ × Cel) := [\n'
        s += ',\n'.join('    ({}, {}, ⟨{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}⟩)'.format(r[0], r[1], *cel(k, r)) for r in R) + ']\n'
        n, e, P = {'I': ('15 19 18 10', '4 (10 ^ 10) (3 ^ 36)', '(iPc e.2.1) (iPc e.2.1)'), 'K': ('17 17 17 6', '1 (10 ^ 9) (3 ^ 32)', 'kQ0 kQ0')}[k]
        s += f"""
theorem L{k}_ok : ∀ e ∈ L{k}, ∃ L, cellOK e.2.2 {n} {e} L (cwN sp{k} Data.T{k} ({SIZE[k]} * e.1)) {P} = true :=
"""
        for r in R:
            s += f'  List.forall_mem_cons.2 ⟨⟨_, Cert.{k}{r[0] // 4}.c{r[0]}_{r[1]}⟩,\n'
        s += '  fun _ h => nomatch h' + '⟩' * len(R) + '\n'
    F.write(DIR / 'Cells.lean', as_module(s + '\nend Mathri.Special.BesselV.F32\n'), set())


def main():
    RI, RK = rects('I'), rects('K')
    DIR.mkdir(exist_ok=True)
    if '--cells' in sys.argv:
        return cells(RI, RK)
    byc = {'I': [(n, [r for r in RI if r[0] == n]) for n in range(16)], 'K': [(n, [r for r in RK if r[0] == n]) for n in range(28)],
             'H': [(n, [(n, 0, Fr(0), Fr(1), Fr(0), Fr(1))]) for n in range(8)]}
    byc['G'] = byc['H']
    if '--fit' in sys.argv:
        W, E = {}, {}
        with Pool(4) as pool:
            for k in 'IKHG':
                todo = [(n, r) for n, r in byc[k] if r]
                W[k] = [[0] * SIZE[k] for _ in byc[k]]
                E[k] = [0] * len(byc[k])
                for (n, _), (w, e) in zip(todo, pool.map(fit, [(k, r) for _, r in todo])):
                    W[k][n], E[k][n] = w, e
                print(k, 'errors of the fit', ' '.join('%.1e' % e for e in E[k]), flush=True)
            L = pool.map(lnrow, range(64))
        TI = sum(W['I'], [])
        TK = sum(W['K'], []) + sum((h + g for h, g in zip(W['H'], W['G'])), [])
        LT, LC = [x for r in L for x in r[:2]], [r[2] for r in L]
        ET = [f2w(float(2**(j / 32))) for j in range(32)]
        eps = [[int(1.7e12 * e) + 1 for e in E[k]] for k in 'HG']
    else:
        s = (DIR / 'Data.lean').read_text(encoding='utf-8')

        def get(nm):
            return [int(x, 0) for x in re.findall(r'0x[0-9a-f]+|\b\d+\b', re.search(rf'def {nm} : [^=]*:=\s*\[(.*?)\]', s, re.S).group(1).replace('#64', ''))]
        TI, TK, LT, LC, ET, eps = get('TI'), get('TK'), get('LT'), get('LC'), get('ET'), [get('eH'), get('eG')]
    text = HEAD + """The tables of the binary32 `iv` and `kv` (`tools/gen/bessel/gen_bessel_v_tab.py`): `TI`, the 16 cells of `T` for `I_v`; `TK`, the 28 cells of `T` for
`K_v`, and from 896 on the 8 rows of `H` and `G` for `x ≤ 2`; `LT`, pairs `R`, `-log R`, and `LC`, `1/R`; `ET`, `2^(j/32)`. `eH` and `eG` are
the errors of `H` and `G`, in units of `10^-12`.
-/
import Mathlib.Data.Int.Notation

namespace Mathri.Special.BesselV.F32.Data

set_option maxRecDepth 100000

"""
    for nm, w in (('TI', TI), ('TK', TK), ('LT', LT), ('LC', LC), ('ET', ET)):
        text += words(nm, w) + '\n'
    text += f'def eH : List ℤ := {eps[0]}\n\ndef eG : List ℤ := {eps[1]}\n\nend Mathri.Special.BesselV.F32.Data\n'
    F.write(DIR / 'Data.lean', as_module(text), set())
    if '--data' in sys.argv:
        return
    jobs = [('I', r, TI[64 * r[0]:64 * r[0] + 64], *ERR['I']) for r in RI] + [('K', r, TK[32 * r[0]:32 * r[0] + 32], *ERR['K']) for r in RK]
    for q, (k, o) in enumerate((('H', 0), ('G', 80))):
        jobs += [(k, byc[k][n][1][0], TK[896 + 144 * n + o:896 + 144 * n + o + SIZE[k]], eps[q][n], 10**12) for n in range(8)]
    with Pool(4) as pool:
        res = []
        for (k, r, _, _, _), c in zip(jobs, pool.imap(cert, jobs)):
            res.append((k, r, c))
            print(k, r[0], r[1], 'boxes', sum(len(x[2]) for x in c[4]), 'size', c[:4], flush=True)
    old = set((DIR / 'Cert').glob('*.lean')) if (DIR / 'Cert').exists() else set()
    groups = {}
    for k, r, c in res:
        groups.setdefault(f'I{r[0] // 4}' if k == 'I' else f'K{r[0] // 4}' if k == 'K' else f'S{r[0]}', []).append((k, r, c))
    for nm, L in groups.items():
        k0 = L[0][0]
        what = {'I': 'The cells of `TI`', 'K': 'The cells of `TK`', 'H': 'A row of `TK` for `x ≤ 2`'}[k0]
        s = HEAD + what + """ against the polynomials they approximate (`cellOK`).
-/
import Mathri.Special.BesselV.F32.CellW
import Mathri.Special.BesselV.F32.Data
""" + {'I': 'import Mathri.Special.BesselV.FarIPc', 'K': 'import Mathri.Special.BesselV.FarData', 'H': 'import Mathri.Special.BesselV.SmallData'}[k0] + f"""

namespace Mathri.Special.BesselV.F32.Cert.{nm}

open Mathri.Special.BesselN

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
"""
        for k, r, (n, kk, m, mp, C) in L:
            a0, a1, A, b0, b1, B, t0, t1, T, qu, U = cel(k, r)
            e = {'I': '4 (10 ^ 10) (3 ^ 36)', 'K': '1 (10 ^ 9) (3 ^ 32)'}.get(k, f'(Data.e{k}.getD {r[0]} 0) (10 ^ 12) (3 ^ 42)')
            P = {'I': f'(iPc {r[1]}) (iPc {r[1]})', 'K': 'kQ0 kQ0'}.get(k, f's{k}{r[0]} [[3 ^ 42]]')
            t = {'I': f'(cwN spI Data.TI {64 * r[0]})', 'K': f'(cwN spK Data.TK {32 * r[0]})', 'H': f'(cwN spH Data.TK {896 + 144 * r[0]})',
                 'G': f'(cwN spG Data.TK {976 + 144 * r[0]})'}[k]
            th = f'c{r[0]}_{r[1]}' if k in 'IK' else k.lower()
            s += f"""
theorem {th} : cellOK ⟨{a0}, {a1}, {A}, {b0}, {b1}, {B}, {t0}, {t1}, {T}, {qu}, {U}⟩ {n} {kk} {m} {mp} {e}
    {S.wrapc(C)}
    {t} {P} = true := by decide +kernel
"""
        s += f'\nend Mathri.Special.BesselV.F32.Cert.{nm}\n'
        F.write(DIR / f'Cert/{nm}.lean', as_module(s), old)
    cells(RI, RK)
    for p in old:
        print('stale', p)


if __name__ == '__main__':
    main()
