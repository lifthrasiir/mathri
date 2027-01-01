#!/usr/bin/env python3
"""The polynomials of the scaled K_v and I_v of real order and their certificates: `Mathri/Special/BesselV/FarData.lean` and
`Mathri/Special/BesselV/Cert/{K,I}*.lean`.

K_v(x) = sqrt(pi/(2R)) e^-E T(3s, h) for x >= 2 or v >= 4, I_v(x) = e^E/sqrt(2 pi R) T(3s/2, p) for x > 0; v >= 0 (the variables are
those of `Mathri.Special.BesselV.Pre`). T is one polynomial for K, and for I a polynomial plus (9a - 1)^3 Q1 for a > 1/9 plus
(3a - 1)^3 Q2 for a > 1/3. The certificate: N |kL T| <= kW T (`FarK.lean`; iL, iW in `FarI.lean`), that is, the residual of Bessel's
equation is small, by the Bernstein coefficients on boxes with odd denominators. Exact, in integers, as `colsOK` does it.

--fit: T is fitted anew, by collocation of the equation with Lawson's weights in binary64 (numpy, scipy; the last digits depend on the
machine). Else it is read from FarData.lean, and only the boxes and the modules are written.

Usage: gen_bessel_v_far.py [--fit]   About a minute, three with --fit.
"""
import re
import sys
from fractions import Fraction as Fr
from functools import reduce
from math import comb, sqrt
from pathlib import Path

import numpy as np

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

DIR = Path(__file__).resolve().parents[3] / 'Mathri/Special/BesselV'
SM = {'K': Fr(1, 3), 'I': Fr(2, 3)}                      # a = s/SM
KN = {'K': [], 'I': [Fr(1, 9), Fr(1, 3)]}                # knots in a
SCALE = {'K': 3**32, 'I': 3**36}
N = {'K': 200000001, 'I': 700000001}
GRID = 9                                                 # columns of a, at first
CUT = {'K': [2], 'I': [1, 1, 1]}                         # modules for each piece (and sign, for K)


# ---- polynomials {(i, j): c}: c a^i b^j
def add(*Ps):
    r = {}
    for P in Ps:
        for k, c in P.items():
            r[k] = r.get(k, 0) + c
    return r


def mul(P, Q):
    r = {}
    for (i, j), c in P.items():
        for (k, l), d in Q.items():
            r[i + k, j + l] = r.get((i + k, j + l), 0) + c * d
    return r


def sc(c, P):
    return {k: c * v for k, v in P.items()}


def th(P, x):
    return {k: k[x] * v for k, v in P.items() if k[x]}


def pol(M):
    return {(i, j): c for i, r in enumerate(M) for j, c in enumerate(r) if c}


def prod(*Ps):
    return reduce(mul, Ps)


def res_k(T):
    """kL T, kW T of FarK.lean"""
    def X(P, Q):
        return add(mul(pol([[3, 0, -3], [-1, 0, 1]]), P), mul(pol([[3, 0, 3]]), Q))
    t, e = th(T, 0), th(T, 1)
    q2 = add(mul(pol([[0, 0, -36, 0, 36], [-3, 0, 21, 0, -21, 0, 3], [1, 0, -3, 0, 3, 0, -1]]), t),
             mul(pol([[3, 0, -6, 0, 3], [-1, 0, 2, 0, -1]]), X(th(t, 0), th(t, 1))),
             mul(pol([[3, 0, 0, 0, -3]]), X(th(e, 0), th(e, 1))))
    L = add(mul(pol([[18, 0, 36, 0, 18], [-3, -6, -30, -6, -3]]), X(t, e)), mul({(1, 0): 1}, q2),
            mul(pol([[], [0, -18, -45, 0, 45, 18]]), T))
    return L, mul(pol([[0, 27, 0, 81, 0, 81, 0, 27], [9, -9, 9, -27, -9, -27, -9, -9], [-6, 0, -6, 0, 6, 0, 6],
                       [1, 0, 1, 0, -1, 0, -1]]), T)


def res_i(T):
    """iL T, iW T of FarI.lean"""
    def X(P, Q):
        return add(mul(pol([[3], [-2]]), P), sc(3, Q))
    t, e = th(T, 0), th(T, 1)
    q2 = add(mul(pol([[], [-6], [4]]), t), mul(pol([[3], [-2]]), X(th(t, 0), th(t, 1))), sc(3, X(th(e, 0), th(e, 1))))
    L = add(mul(pol([[-36], [36, 12, -36]]), X(t, e)), mul(pol([[], [4, 0, -4]]), q2), mul(pol([[], [0, 36, -45]]), T))
    return L, mul(pol([[0, 54], [36, -36], [-48], [16]]), T)


def pieces(kind, Q):
    """T on each piece"""
    r = [pol(Q[0])]
    for M, k in zip(Q[1:], KN[kind]):
        L = {(0, 0): -k.numerator, (1, 0): k.denominator}
        r.append(add(r[-1], prod(L, L, L, pol(M))))
    return r


# ---- the fit
def basis(t, k, x, d=0):
    from scipy.interpolate import BSpline
    n = len(t) - k - 1
    return np.array([(BSpline(t, np.eye(n)[i], k).derivative(d) if d else BSpline(t, np.eye(n)[i], k))(x) for i in range(n)]).T


def fit(kind):
    ds, dw, M, NW = (15, 16, 50, 60) if kind == 'K' else (13, 17, 26, 44)
    kn = [float(k * SM[kind]) for k in KN[kind]]
    s1 = float(SM[kind])
    br = [0] + kn + [s1]

    def ch(a, b, n):
        return (a + b) / 2 - (b - a) / 2 * np.cos(np.pi * (np.arange(n) + .5) / n)
    s, w = [z.ravel() for z in np.meshgrid(np.concatenate([ch(a, b, M) for a, b in zip(br, br[1:])]), ch(0, 1, NW), indexing='ij')]
    R = 1 / s - 1
    if kind == 'I':
        p, c2 = w, 1 - w * w
        ok = p * R >= .5 - .15
    else:
        p, c = 2 * w / (1 + w * w), (1 - w * w) / (1 + w * w)
        c2 = c * c
        ok = (p * R >= 0) & ((c * R >= 1.75) | (p * R >= 4))
        c = c[ok]
    s, w, p, c2, R = [z[ok] for z in (s, w, p, c2, R)]
    t = np.r_[[0] * (ds + 1), np.repeat(kn, ds - 2), [s1] * (ds + 1)]
    tw = np.r_[[0] * (dw + 1), [1] * (dw + 1)]
    B, V = [basis(t, ds, s, d) for d in (0, 1, 2)], [basis(tw, dw, w, d) for d in (0, 1, 2)]

    def f(a, b):
        return (B[a][:, :, None] * V[b][:, None, :]).reshape(len(s), -1)

    def e(a):
        return a[:, None]
    T, Ts, Tw, Tss, Tsw, Tww = f(0, 0), f(1, 0), f(0, 1), f(2, 0), f(1, 1), f(0, 2)
    q, ns, nw = s * (1 - s), len(t) - ds - 1, dw + 1
    if kind == 'I':
        A, D, m = R - p / 2 - c2 / 2, e(q) * Ts + e(p) * Tw, p + q
        L = e(-2 * p * p - 2 * A) * D + e(p * (1 - 1.25 * p)) * T + e(c2) * (
            e(q) * (e(1 - 2 * s) * Ts + e(q) * Tss + e(p) * Tsw) + e(p) * (e(q) * Tsw + Tw + e(p) * Tww))
    else:
        A, D, m = -(R - p / 2) - c2 / 2, e(q * c) * Ts + e(w) * Tw, w + q * c
        thD = -e(q * c2) * (e((1 - 2 * s) * c) * Ts + e(q * c) * Tss + e(w) * Tsw) + e(q * c * p * p) * Ts \
            - e(w * c) * (e(q * c) * Tsw + Tw + e(w) * Tww)
        L = -e(p * p + 2 * A) * D - thD + e(c * p * (-1 - 1.25 * p)) * T
    L = L / e(R * m)
    # T(0, .) = 1; for I also dT/ds(0, 0) = 0, as in Debye's expansion: without it the corner has no margin
    fix, free = np.zeros(ns * nw), np.arange(nw, ns * nw)
    fix[:nw] = 1
    A, b, n0 = L[:, free], -L[:, :nw].sum(1), len(L)
    if kind == 'I':
        row = np.zeros(ns * nw)
        row[nw] = 1
        A, b = np.vstack([A, row[free]]), np.append(b, 1.)
    wt, best = np.ones(len(b)), (9, None)
    for _ in range(4):
        z = np.sqrt(wt)
        z[n0:] = 1e4
        x = np.linalg.lstsq(A * z[:, None], b * z, rcond=1e-15)[0]
        r = np.abs(A @ x - b)
        r[n0:] = 0
        if r.max() < best[0]:
            best = r.max(), x
        wt *= r / r.max() + 1e-3
        wt /= wt.mean()
    fix[free] = best[1]
    print(kind, 'largest residual of the fit %.2e' % best[0])
    return exact(kind, ds, dw, fix.reshape(ns, nw))


def ppoly(t, i, k, lo, hi):
    """the B-spline i of degree k between the neighbouring knots lo, hi, as a polynomial"""
    if k == 0:
        return [Fr(int(t[i] <= lo and hi <= t[i + 1]))]
    r = [Fr(0)] * (k + 1)
    for q, u, v in ((ppoly(t, i, k - 1, lo, hi), t[i], t[i + k]), (ppoly(t, i + 1, k - 1, lo, hi), t[i + k + 1], t[i + 1])):
        if u != v:
            for j, c in enumerate(q):
                if c:
                    r[j] += c * (-u) / (v - u)
                    r[j + 1] += c / (v - u)
    return r


def exact(kind, ds, dw, C):
    """T0, Q1, .., as integers over SCALE"""
    t = [Fr(0)] * (ds + 1) + [x for x in KN[kind] for _ in range(ds - 2)] + [Fr(1)] * (ds + 1)
    br, ns = [Fr(0)] + KN[kind] + [Fr(1)], len(t) - ds - 1
    Y = np.array([[Fr(comb(dw, j) * comb(j, l) * (-1)**(j - l)) if l <= j else Fr(0) for l in range(dw + 1)] for j in range(dw + 1)])
    C = np.array([[Fr(float(x)) for x in r] for r in C]).dot(Y.T)
    T = [np.array([ppoly(t, i, ds, lo, hi) for i in range(ns)]).T.dot(C) for lo, hi in zip(br, br[1:])]
    out = [T[0]]
    for k, A, B in zip(KN[kind], T, T[1:]):
        D = (B - A) / k.numerator**3
        cols = []
        for l in range(dw + 1):
            P = list(D[:, l])
            for _ in range(3):                     # P/(a/k - 1), without the remainder
                Q, c = [Fr(0)] * (len(P) - 1), Fr(0)
                for j in range(len(P) - 1, 0, -1):
                    c = (P[j] + c) * k
                    Q[j - 1] = c
                P = Q
            cols.append(P)
        out.append(np.array(cols).T)
    out = [[[round(x * SCALE[kind]) for x in r] for r in M] for M in out]
    out[0][0] = [SCALE[kind]] + [0] * dw
    return out


# ---- the boxes
def bern(n, l, D, memo={}):
    """from the coefficients of n powers to the Bernstein coefficients on [l, l+1]/D, times D^(n-1)"""
    if (n, l, D) not in memo:
        M = np.array([[Fr(0)] * n for _ in range(n)])
        for k in range(n):
            for i in range(k + 1):
                c = comb(k, i) * l**(k - i) * D**(n - 1 - k)
                for j in range(i, n):
                    M[k, j] += c * Fr(comb(j, i), comb(n - 1, i))
        memo[n, l, D] = M
    return memo[n, l, D]


def ends(kind, l, A):
    """the column [l, l+1]/A: a lower bound of b (`lb` in Lean) and an upper one"""
    if kind == 'I':
        return Fr(l, 3 * A - 2 * l), Fr(1)
    if 11 * l < 6 * A:
        return Fr(l, 4 * (3 * A - l)), Fr(1)
    return Fr(l, 4 * (3 * A - l)), Fr(sqrt((3 * A - 3 * l) / (3 * A + l))) + Fr(1, 10**9)


def cover(kind, T, lo, hi):
    L, W = (res_k if kind == 'K' else res_i)(T)
    Ps = [add(W, sc(z * N[kind], L)) for z in (1, -1)]
    n, m = [max(k[x] for P in Ps for k in P) + 1 for x in (0, 1)]
    Ds = []
    for P in Ps:
        D = np.array([[0] * m for _ in range(n)], dtype=object)
        for k, v in P.items():
            D[k] = v
        Ds.append(D)
    todo, out = [(l, GRID) for l in range(int(lo * GRID), int(hi * GRID))], []
    while todo:
        l, A = todo.pop(0)
        Q = [bern(n, l, A).T.dot(D) for D in Ds]
        y, e = ends(kind, l, A)
        segs = []
        while not segs or y < e:
            best = None
            for B in range(3, 83, 2):
                r = int(y * B)
                if r < B and not (best and Fr(r + 1, B) <= Fr(best[0] + 1, best[1])) and all(min(q.dot(bern(m, r, B)).ravel()) >= 0 for q in Q):
                    best = r, B
            if best is None:
                break
            segs.append(best)
            y = Fr(best[0] + 1, best[1])
        if best is None:
            if A > 1000:
                sys.exit(f'{kind}: no margin at a = {l}/{A}, b = {float(y)}')
            todo = [(3 * l + i, 3 * A) for i in range(3)] + todo
        else:
            out.append((l, A, segs))
    return n, m, out


# ---- output
def lit(M):
    return '[' + ',\n   '.join('[' + ', '.join(map(str, r)) + ']' for r in M) + ']'


def wrap(name, items, w=132):
    lines, cur = [], '  ['
    for k, x in enumerate(items):
        x += ']' if k == len(items) - 1 else ', '
        if len(cur) + len(x) > w:
            lines.append(cur.rstrip())
            cur = '   '
        cur += x
    return f'def {name} : List (ℤ × ℤ × List (ℤ × ℤ)) :=\n' + '\n'.join(lines + [cur]) + '\n'


HEAD = '/-\nGenerated by `tools/gen/bessel/gen_bessel_v_far.py`; do not edit.\n\n'


def write(path, text, old):
    path.parent.mkdir(exist_ok=True)
    if not path.exists() or path.read_text(encoding='utf-8') != text:
        path.write_text(text, encoding='utf-8', newline='\n')
        print('wrote', path.name)
    old.discard(path)


def read(kind):
    s = (DIR / 'FarData.lean').read_text(encoding='utf-8')
    r = []
    for k in range(len(KN[kind]) + 1):
        m = re.search(rf'def {kind.lower()}Q{k} : List \(List ℤ\) :=\s*(\[\[.*?\]\])', s, re.S)
        r.append([[int(v) for v in x.split(',')] for x in re.findall(r'\[([^\[\]]*)\]', m.group(1))])
    return r


def main():
    data = HEAD + """The polynomials of the scaled `K_v` (`kQ0`, over `3^32`) and `I_v` (`iQ0`, `iQ1`, `iQ2`, over `3^36`), and the boxes of their
certificates: columns `(l, A, [(r, B), …])`, the boxes `[l, l+1]/A × [r, r+1]/B`.
-/
import Mathlib.Data.Int.Notation

namespace Mathri.Special.BesselV

"""
    old = set((DIR / 'Cert').glob('*.lean')) if (DIR / 'Cert').exists() else set()
    mods = []
    for kind in 'KI':
        k = kind.lower()
        Q = fit(kind) if '--fit' in sys.argv else read(kind)
        for i, M in enumerate(Q):
            data += f'def {k}Q{i} : List (List ℤ) :=\n  {lit(M)}\n\n'
        br = [Fr(0)] + KN[kind] + [Fr(1)]
        for i, (T, lo, hi) in enumerate(zip(pieces(kind, Q), br, br[1:])):
            n, m, cols = cover(kind, T, lo, hi)
            print(kind, 'piece', i, 'boxes', sum(len(c[2]) for c in cols), 'columns', len(cols), 'size', n, m, flush=True)
            parts = CUT[kind][i]
            tot, cur, acc = sum(len(c[2]) for c in cols), 0, [[] for _ in range(parts)]
            for c in cols:
                acc[min(parts - 1, cur * parts // tot)].append(c)
                cur += len(c[2])
            for j, part in enumerate(acc):
                data += wrap(f'{k}C{i}{j}', [f"({l}, {A}, [{', '.join('(%d, %d)' % s for s in g)}])" for l, A, g in part]) + '\n'
                mods.append((kind, i, j, n, m))
    write(DIR / 'FarData.lean', as_module(data.rstrip() + '\n\nend Mathri.Special.BesselV\n'), old)
    # K: a module for each part and sign; I: a module for each piece
    groups = {}
    for kind, i, j, n, m in mods:
        for z, nm in ((1, 'p'), (-1, 'm')):
            groups.setdefault(f'K{j}{nm.upper()}' if kind == 'K' else f'I{i}', []).append((kind, i, j, n, m, z, nm))
    for name, ts in groups.items():
        kind = ts[0][0]
        k = kind.lower()
        T = 'kQ0' if kind == 'K' else f'(iPc {ts[0][1]})'
        s = HEAD + f"""The certificate of the residual of the scaled `{kind}_v`: `{k}W T {'±' if kind == 'I' else '+' if ts[0][5] > 0 else '-'} {N[kind]}·{k}L T ≥ 0` on boxes.
-/
import Mathri.Special.BesselV.{'FarK' if kind == 'K' else 'FarIPc'}
import Mathri.Special.BesselV.FarData

namespace Mathri.Special.BesselV.Cert.{name}

open Mathri.Special.BesselN

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
"""
        for _, i, j, n, m, z, nm in ts:
            s += f"""
theorem {nm}{i}{j} : colsOK {n} {m} {k}C{i}{j} ((ad2 {z * N[kind] if z > 0 else '(%d)' % (z * N[kind])} ({k}W {T}) ({k}L {T})).map (pad {m})) = true := by
  decide +kernel
"""
        write(DIR / f'Cert/{name}.lean', as_module(s + f'\nend Mathri.Special.BesselV.Cert.{name}\n'), old)
    for p in old:
        print('stale:', p)


if __name__ == '__main__':
    main()
