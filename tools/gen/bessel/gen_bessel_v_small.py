#!/usr/bin/env python3
"""The polynomials of K_v for x <= 2, v <= 4, and their certificates: `Mathri/Special/BesselV/SmallData.lean` and
`Mathri/Special/BesselV/Cert/{M,S0..S7}.lean`.

mQ: K_v(x) = sqrt(pi/2) e^-x/sqrt(x) T(2/x, 4v^2) for x >= 2, v <= 1 (`MidErr.lean`). Its values at x = 2 and the recurrence in v start the
rows. Row k: v = (k + a)/2, 0 <= a <= 1, n = (k + 1)/2; K_v(x)/g = (x/2)^-v (H(a, y) + y^n G(a, y) Phi), y = x^2/4, g = sqrt(pi)/2 e^-2
(`SmallK.lean`). Row 0 has (1 + v) dG/dy = G at y = 0 exactly. Everything is over 3^42.

--fit: fitted anew, by collocation of the equations with Lawson's weights in binary64 (numpy, scipy). Else read from SmallData.lean.

Usage: gen_bessel_v_small.py [--fit]
"""
import re
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import gen_bessel_v_far as F
from leanmod import as_module

DIR = F.DIR
S = 3**42
NM, NR, NJ = 10**10 + 1, 10**9 + 1, 10**9 + 1            # bounds 1/N: of the residual of mQ, of the rows, of the joins
DZ, DW, DA, DY = 16, 6, 13, 9


# ---- the fits
def cheb(m):
    return (1 - np.cos(np.pi * (np.arange(m) + .5) / m)) / 2


def B(x, deg, k):
    """the derivatives k of the Chebyshev polynomials of [0, 1]"""
    from numpy.polynomial import chebyshev as C
    return np.array([C.chebval(2 * x - 1, C.chebder(c, k) if k else c) * 2.0**k for c in np.eye(deg + 1)]).T


def ten(P, Q):
    return (P[:, :, None] * Q[:, None, :]).reshape(len(P), -1)


def lawson(M, b, out):
    wt, best = np.ones(len(b)), (9, None)
    for _ in range(10):
        s = np.sqrt(wt)
        x = np.linalg.lstsq(M * s[:, None], b * s, rcond=1e-15)[0]
        r = np.abs(M @ x - b)
        if r.max() < best[0]:
            best = r.max(), x
        wt *= r / r.max() + 1e-3
        wt /= wt.mean()
    print(out, 'fit %.1e' % best[0], flush=True)
    return best[1]


def mono(C):
    """Chebyshev coefficients on [0, 1]^2 to powers, exactly"""
    def T(n):
        t = [[Fr(1)], [Fr(-1), Fr(2)]]
        while len(t) < n:
            p, q = t[-1], t[-2]
            t.append([(4 * p[i - 1] if i else 0) - (2 * p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(len(p) + 1)])
        return np.array([r + [Fr(0)] * (n - len(r)) for r in t[:n]])
    C = np.array([[Fr(float(x)) for x in r] for r in C])
    return T(C.shape[0]).T.dot(C).dot(T(C.shape[1]))


def ints(P, e=1):
    return [[e * round(x * S / e) for x in r] for r in P]


def fit_mid():
    z, n = [a.ravel() for a in np.meshgrid(cheb(60), cheb(24), indexing='ij')]
    Q, N, e = [B(z, DZ - 1, k) for k in (0, 1, 2)], B(n, DW, 0), z[:, None]
    L = e * e * (2 * Q[1] + e * Q[2]) + (2 * e + 4) * (Q[0] + e * Q[1]) - (n - .25)[:, None] * e * Q[0]
    P = mono(lawson(ten(L, N), n - .25, 'mQ').reshape(DZ, DW + 1))
    return [[S] + [0] * DW] + ints([[c / 4**j for j, c in enumerate(r)] for r in P])


def fit_row(k):
    from scipy.special import kv
    n = (k + 1) // 2
    a, y = [x.ravel() for x in np.meshgrid(cheb(DA + 8), np.r_[0, cheb(DY + n + 8), 1], indexing='ij')]

    def e(x):
        return x[:, None]
    v, A = (k + a) / 2, B(a, DA, 0)
    H = [ten(A, B(y, DY, d)) for d in (0, 1, 2)]
    if n == 0:                                           # G = (1 + v + y) g1(a) + y^2 g2(a, y)
        g, Y = [B(y, DY - 2, d) for d in (0, 1, 2)], e(y)
        G = [np.hstack([f * A, ten(A, w)]) for f, w in zip((e(1 + v + y), 1 + 0 * Y, 0 * Y), (
            Y**2 * g[0], 2 * Y * g[0] + Y**2 * g[1], 2 * g[0] + 4 * Y * g[1] + Y**2 * g[2]))]
    else:
        G = [ten(A, B(y, DY, d)) for d in (0, 1, 2)]
    R1 = np.hstack([e(y) * H[2] + e(1 - v) * H[1] - H[0], -((n / 2 * e(y**(n - 1)) * G[0] if n else 0) + e(y**n) * G[1])])
    R2 = np.hstack([0 * H[0], (e(y) * G[2] + e(1 + v) * G[1] - G[0]) * e(np.where(y > 0, 1 / np.maximum(y, 1e-9), 0) if n == 0 else 1 + 0 * y)])
    ac = cheb(DA + 8)
    vc, o, Ac = (k + ac) / 2, 0 * ac + 1, B(ac, DA, 0)
    H1 = [ten(Ac, B(o, DY, d)) for d in (0, 1)]
    G1 = np.hstack([e(2 + vc) * Ac, ten(Ac, B(o, DY - 2, 0))]) if n == 0 else ten(Ac, B(o, DY, 0))
    c0 = np.sqrt(np.pi) / 2 * np.exp(-2)
    K, K1 = kv(vc, 2) / c0, kv(vc + 1, 2) / c0
    W = 2
    x = lawson(np.vstack([R1, R2 / 2, W * np.hstack([H1[0], 0 * G1]), W * np.hstack([2 * H1[1] - e(vc) * H1[0], -G1])]),
               np.concatenate([0 * a, 0 * a, W * K, W * (vc * K - 2 * K1)]), f'row {k}')
    nh = (DA + 1) * (DY + 1)
    Hi = ints(mono(x[:nh].reshape(DA + 1, DY + 1)))
    if n:
        return Hi, ints(mono(x[nh:].reshape(DA + 1, DY + 1)))
    g1 = [r[0] for r in ints(mono(x[nh:nh + DA + 1].reshape(DA + 1, 1)), 2)] + [0]
    g2 = ints(mono(x[nh + DA + 1:].reshape(DA + 1, DY - 1))) + [[0] * (DY - 1)]
    return Hi, [[g1[i] + (g1[i - 1] // 2 if i else 0), g1[i]] + g2[i] for i in range(DA + 2)]


# ---- the certificates: polynomials {(i, j): c}, as in the Lean definitions
def d(P, x):
    return {(k[0] - (x == 0), k[1] - (x == 1)): k[x] * c for k, c in P.items() if k[x]}


def mL(T):
    D = d(T, 0)
    return F.add(F.mul({(2, 0): 4}, d(D, 0)), F.mul({(0, 0): 16, (1, 0): 8}, D), F.mul({(0, 0): 1, (0, 1): -1}, T))


def sc4(P):
    return {(i, j): 4**j * c for (i, j), c in P.items()}


def rA(k, H, G):
    n, H1 = (k + 1) // 2, d(H, 1)
    return F.add(F.mul({(0, 1): 2}, d(H1, 1)), F.mul({(0, 0): 2 - k, (1, 0): -1}, H1), F.sc(-2, H), F.mul({(0, max(n - 1, 0)): -n}, G),
                 F.mul({(0, n): -2}, d(G, 1)))


def rB(k, G):
    G1 = d(G, 1)
    return F.add(F.mul({(0, 1): 2}, d(G1, 1)), F.mul({(0, 0): 2 + k, (1, 0): 1}, G1), F.sc(-2, G))


def pm1(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def ad1(*ps):
    return [sum(p[i] for p in ps if i < len(p)) for i in range(max(map(len, ps)))]


def cmp1(q, p):
    r = []
    for c in reversed(p):
        r = ad1([c], pm1(q, r)) if r else [c]
    return r


def jl(q, e, m):
    """2^m K_v(2)/g for v = m + (e + a)/2, a row in a"""
    if m == 0:
        return cmp1([e * e, 2 * e, 1], q)
    if m == 1:
        return ad1([2 * c for c in cmp1([(2 - e)**2, 2 * e - 4, 1], q)], pm1([e, 1], jl(q, e, 0)))
    return ad1([4 * c for c in jl(q, e, m - 2)], pm1([e + 2 * m - 2, 1], jl(q, e, m - 1)))


def at1(P, x):
    r = {}
    for k, c in P.items():
        r[k[1 - x]] = r.get(k[1 - x], 0) + c
    return [r.get(i, 0) for i in range(max(r) + 1)]


def joins(k, H, G, q):
    e, m = k % 2, k // 2
    h, h1, g = at1(H, 1), at1(d(H, 1), 1), at1(G, 1)
    j0, j1 = jl(q, e, m), jl(q, e, m + 1)
    val = ad1([2**m * c for c in h], [-c for c in j0])
    sl = ad1([2**m * c for c in ad1([4 * c for c in h1], [-c for c in pm1([k, 1], h)], [-2 * c for c in g])],
             [-c for c in pm1([k, 1], j0)], [2 * c for c in j1])
    return val, sl


def boxes(P, N, s, Y, low=None, n0=1):
    """|N P| <= s on [0, 1] x [0, Y], by columns [l, l+1]/A; or P >= low. n0: the rows that the list in Lean has, zeros with them"""
    n, m = [max(k[x] for k in P) + 1 for x in (0, 1)]
    n = max(n, n0)
    Ds = []
    for z in ((1, -1) if low is None else (1,)):
        D = np.array([[0] * m for _ in range(n)], dtype=object)
        for k, c in P.items():
            D[k] = z * N * c
        D[0, 0] += s if low is None else -low
        Ds.append(D)
    todo, out = [(0, 1)], []
    while todo:
        l, A = todo.pop(0)
        Q = [F.bern(n, l, A).T.dot(D) for D in Ds]
        y, segs = Fr(0), []
        while y < Y:
            best = None
            for b in range(1, 40, 2):
                r = int(y * b)
                if not (best and Fr(r + 1, b) <= Fr(best[0] + 1, best[1])) and all(min(q.dot(F.bern(m, r, b)).ravel()) >= 0 for q in Q):
                    best = r, b
            if best is None:
                break
            segs.append(best)
            y = Fr(best[0] + 1, best[1])
        if best is None:
            if A > 300:
                sys.exit(f'no margin at {l}/{A}, {float(y)}')
            todo = [(3 * l + i, 3 * A) for i in range(3)] + todo
        else:
            out.append((l, A, segs))
    return n, m, out


def lits(C):
    return '[' + ', '.join(f"({l}, {A}, [{', '.join('(%d, %d)' % s for s in g)}])" for l, A, g in C) + ']'


def wrapc(C, w=128):
    out, cur = [], ''
    for t in lits(C).split(', ('):
        t = t if not cur and not out else ', (' + t
        if len(cur) + len(t) > w:
            out.append(cur + ',')
            cur = t[2:]
        else:
            cur += t
    return '\n    '.join(out + [cur])


def read():
    s = (DIR / 'SmallData.lean').read_text(encoding='utf-8')

    def get(nm):
        m = re.search(rf'def {nm} : List \(List ℤ\) :=\s*(\[\[.*?\]\])', s, re.S)
        return [[int(v) for v in x.split(',')] for x in re.findall(r'\[([^\[\]]*)\]', m.group(1))]
    return get('mQ'), [(get(f'sH{k}'), get(f'sG{k}')) for k in range(8)]


HEAD = '/-\nGenerated by `tools/gen/bessel/gen_bessel_v_small.py`; do not edit.\n\n'


def main():
    if '--fit' in sys.argv:
        M, R = fit_mid(), [fit_row(k) for k in range(8)]
    else:
        M, R = read()
    data = HEAD + """The polynomials of `K_v` near `x = 2` (`mQ`) and for `x ≤ 2` (`sH`, `sG`: rows of `1/2` in `v`), over `3^42`.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

namespace Mathri.Special.BesselV

"""
    data += f'def mQ : List (List ℤ) :=\n  {F.lit(M)}\n\n'
    for k, (H, G) in enumerate(R):
        data += f'def sH{k} : List (List ℤ) :=\n  {F.lit(H)}\n\ndef sG{k} : List (List ℤ) :=\n  {F.lit(G)}\n\n'
    for c in 'HG':
        data += f'def s{c} : ℕ → List (List ℤ)\n' + ''.join(f'  | {k if k < 7 else "_"} => s{c}{k}\n' for k in range(8)) + '\n'
    F.write(DIR / 'SmallData.lean', as_module(data.rstrip() + '\n\nend Mathri.Special.BesselV\n'), set())

    def cert(name, doc, body):
        s = HEAD + doc + f"""
-/
import Mathri.Special.BesselV.SmallPol
import Mathri.Special.BesselV.SmallData

namespace Mathri.Special.BesselV.Cert.{name}

open Mathri.Special.BesselN

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
{body}
end Mathri.Special.BesselV.Cert.{name}
"""
        F.write(DIR / f'Cert/{name}.lean', as_module(s), set())

    def thm(nm, P, N, s, Y, expr, n0=1):
        n, m, C = boxes(P, N, s, Y, None, n0)
        print(nm, 'boxes', sum(len(c[2]) for c in C), 'size', n, m, flush=True)
        return f"""
theorem {nm} : ∃ n m C, fullOK 1 {Y} C = true ∧ absOK n m {N} (3 ^ 42) C ({expr}) = true :=
  ⟨{n}, {m}, {wrapc(C)},
    by decide +kernel, by decide +kernel⟩
"""
    T = F.pol(M)
    b = thm('res', sc4(mL(T)), NM, S, 1, '(mL mQ).map (sc4 1)')
    n, m, C = boxes(sc4(T), 10, 0, 1, 9 * S)
    b += f"""
theorem low : ∃ n m C, fullOK 1 1 C = true ∧ colsOK n m C ((ad2 10 [[-9 * 3 ^ 42]] (mQ.map (sc4 1))).map (cut m)) = true :=
  ⟨{n}, {m}, {wrapc(C)},
    by decide +kernel, by decide +kernel⟩
"""
    cert('M', '`mQ`: the residual (`MidErr.lean`), and `T ≥ 9/10`.', b)
    q = at1(T, 0)
    for k, (H, G) in enumerate(R):
        H, G = F.pol(H), F.pol(G)
        a, bb = rA(k, H, G), rB(k, G)
        if k == 0:
            bb = {x: c for x, c in bb.items() if c}
            assert all(j for _, j in bb)
            bb = {(i, j - 1): c for (i, j), c in bb.items()}
        val, sl = joins(k, H, G, q)
        b = thm('a', a, NR, S, 1, f'rA {k} (sH {k}) (sG {k})')
        b += thm('b', bb, NR, S, 1, f'rB\' {k} (sG {k})', 0 if k else DA + 3)
        s = 2**(k // 2)
        for nm, p, f in (('val', val, 1), ('slope', sl, 2)):
            n, m, C = boxes({(0, i): c for i, c in enumerate(p)}, NJ, s * f * S, 1)
            print(nm, 'boxes', sum(len(c[2]) for c in C), 'size', n, m, flush=True)
            b += f"""
theorem {nm} : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m {NJ} (2 ^ {k // 2} * {f} * 3 ^ 42) C [j{nm.capitalize()} {k} (sH {k}) (sG {k}) (atA1 mQ)] = true :=
  ⟨{n}, {m}, {wrapc(C)},
    by decide +kernel, by decide +kernel⟩
"""
        if k == 0:
            b += """
theorem div : heads0 (rB 0 (sG 0)) = true := by decide +kernel
"""
        cert(f'S{k}', f'Row {k} of `K_v` for `x ≤ 2`: the residuals and the join at `x = 2`.', b)


if __name__ == '__main__':
    main()
